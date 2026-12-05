"""E10/E11: offline MSC2020 hierarchy ingestion and conservatively scoped DGR ledger.

Classification metadata is not mathematical proof. Official MSC2020 source
material must be supplied as bytes. Never synthesize missing codes.
"""
from __future__ import annotations
import base64,csv,hashlib,io,json,re,sqlite3,urllib.parse
from .e10_e11_source import parse_source,cycle_for,next_experiment
from pathlib import Path
TASK='MATH_ENGINE_E10_E11_MSC_V1'
STORE='MATH_ENGINE_MSC2020_LEDGER_V1'
ROOT_RE=re.compile(r'^[0-9]{2}-XX$')
MID_RE=re.compile(r'^[0-9]{2}[A-Z]xx$')
LEAF_RE=re.compile(r'^[0-9]{2}(?:[A-Z][0-9]{2}|-[0-9]{2})$')
VALID_RE=re.compile(r'^(?:[0-9]{2}-XX|[0-9]{2}[A-Z]xx|[0-9]{2}(?:[A-Z][0-9]{2}|-[0-9]{2}))$')
EXPECTED={2:63,3:529,5:6022}
OFFICIAL='https://msc2020.org/MSC_2020.csv'
BROWSER='https://mathscinet.ams.org/msc/msc2020.html'
LICENSE='CC-BY-NC-SA'
class MSCError(ValueError):pass

def need(condition,reason):
    if not condition:raise MSCError(reason)

def kind(code):
    if ROOT_RE.fullmatch(code):return 2
    if MID_RE.fullmatch(code):return 3
    if LEAF_RE.fullmatch(code):return 5
    raise MSCError('MSC_INVALID_CODE')

def parent(code):
    k=kind(code)
    if k==2:return None
    if k==3 or code[2]=='-':return code[:2]+'-XX'
    return code[:3]+'xx'

def parse_csv(data):
    need(type(data) is str and 0<len(data.encode('utf-8'))<=2400000,'MSC_CSV_SIZE')
    lines=data.lstrip('\ufeff').splitlines()
    need(lines and len(lines)<16000,'MSC_CSV_ROWS')
    try:dialect=csv.Sniffer().sniff('\n'.join(lines[:30]),delimiters=',;\t|')
    except csv.Error:dialect=csv.excel
    items={}
    for cells in csv.reader(lines,dialect):
        if not cells or all(not str(x).strip() for x in cells):continue
        # Official CSV variants may have header and variable title columns.
        pos=next((i for i,c in enumerate(cells[:4]) if VALID_RE.fullmatch(c.strip())),None)
        if pos is None:
            # Header and empty/comment rows only; never silently discard a non-code data record.
            if any(re.match(r'^[0-9]{2}(?:-[A-Za-z0-9]{2}|[A-Za-z][A-Za-z0-9]{2})',c.strip()) for c in cells[:3]):raise MSCError('MSC_MALFORMED_CODE_RECORD')
            continue
        code=cells[pos].strip();description=' '.join(c.strip() for c in cells[pos+1:] if c.strip())
        need(bool(description) and len(description)<=1000,'MSC_MISSING_TITLE')
        need(code not in items,'MSC_DUPLICATE_CODE')
        items[code]=description
    counts={k:sum(kind(c)==k for c in items) for k in EXPECTED}
    need(counts==EXPECTED,'MSC_SOURCE_COUNT_MISMATCH '+str(counts))
    for code in items:
        p=parent(code)
        need(p is None or p in items,'MSC_MISSING_PARENT '+code+'>'+str(p))
    return items,counts

def validated_browser_page(url, entries):
    """Validate an externally inspected official *webpage*, not a downloaded taxonomy.

    Only codes actually present on the cited web page may be supplied. The
    surrounding assistant/researcher must attest transcription fidelity;
    the offline engine cannot authenticate that factual claim itself.
    """
    need(type(url) is str and len(url)<400,'MSC_BROWSER_URL')
    parsed=urllib.parse.urlsplit(url)
    need(parsed.scheme=='https' and parsed.hostname=='mathscinet.ams.org' and parsed.path in
         ('/msc/msc2020.html','/mathscinet/msc/msc2020.html'),'MSC_BROWSER_UNTRUSTED_DOMAIN')
    query=urllib.parse.parse_qs(parsed.query)
    need(len(query)<=2 and all(k in ('t','s','btn') for k in query),'MSC_BROWSER_PAGE_SELECTOR')
    if 't' in query:
        need(len(query['t'])==1 and 's' not in query,'MSC_BROWSER_PAGE_SELECTOR')
        anchor=query['t'][0]
    else:
        need('s' in query and len(query['s'])==1 and len(query)==1,'MSC_BROWSER_PAGE_SELECTOR')
        selected=query['s'][0]
        need(type(selected) is str and LEAF_RE.fullmatch(selected) and selected[2]!='-','MSC_BROWSER_PAGE_SELECTOR')
        anchor=selected[:3]+'xx'
    need(kind(anchor) in (2,3),'MSC_BROWSER_PAGE_DEPTH')
    need(type(entries) is list and 2<=len(entries)<=140,'MSC_BROWSER_RECORD_COUNT')
    out={}
    for row in entries:
        need(type(row) is dict and set(row)=={'code','title'},'MSC_BROWSER_RECORD_FIELDS')
        code,title=row['code'],row['title']
        need(type(code) is str and VALID_RE.fullmatch(code),'MSC_BROWSER_CODE')
        need(type(title) is str and title.strip()==title and 0<len(title)<=800,'MSC_BROWSER_TITLE')
        if kind(anchor)==2:
            need(code==anchor or (code.startswith(anchor[:2]) and
                 (kind(code)==3 or code[2]=='-')),'MSC_BROWSER_WRONG_ROOT')
        else:
            need(code==anchor or code==anchor[:2]+'-XX' or
                 (kind(code)==5 and code.startswith(anchor[:3])),'MSC_BROWSER_WRONG_BRANCH')
        need(code not in out,'MSC_BROWSER_DUPLICATE')
        out[code]=title
    need(anchor in out,'MSC_BROWSER_MISSING_ANCHOR')
    if kind(anchor)==3:need(anchor[:2]+'-XX' in out,'MSC_BROWSER_MISSING_ROOT')
    return anchor,out

class Catalog:
    def __init__(self,path):
        self.path=Path(path);self.path.parent.mkdir(parents=True,exist_ok=True)
        self.db=sqlite3.connect(self.path,timeout=5,isolation_level=None)
        self.db.execute('PRAGMA busy_timeout=5000')
        self.db.execute('CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY,value TEXT NOT NULL)')
        self.db.execute('CREATE TABLE IF NOT EXISTS codes(code TEXT PRIMARY KEY,level INTEGER NOT NULL,parent TEXT,title TEXT NOT NULL,source_sha256 TEXT NOT NULL,coverage TEXT NOT NULL,proof_authority TEXT,next_experiment TEXT NOT NULL,source_kind TEXT NOT NULL)')
        self.db.execute('CREATE TABLE IF NOT EXISTS revisions(id INTEGER PRIMARY KEY AUTOINCREMENT,sha256 TEXT UNIQUE NOT NULL,source_url TEXT NOT NULL,license TEXT NOT NULL,source_validation TEXT NOT NULL,source_data BLOB NOT NULL)')
        self.db.execute('CREATE TABLE IF NOT EXISTS browser_pages(url TEXT PRIMARY KEY,sha256 TEXT NOT NULL,anchor TEXT NOT NULL,entries_json TEXT NOT NULL)')
        # Full user-supplied release is distinct from the historical browser
        # page ledger and the old synthetic 63/529/6022 fixture store.
        self.db.execute('CREATE TABLE IF NOT EXISTS uploaded_release(sha256 TEXT PRIMARY KEY,source_url TEXT NOT NULL,encoding TEXT NOT NULL,raw BLOB NOT NULL,observed_counts TEXT NOT NULL,public_counts TEXT NOT NULL,review_state TEXT NOT NULL)')
        self.db.execute('CREATE TABLE IF NOT EXISTS uploaded_codes(code TEXT PRIMARY KEY,level INTEGER NOT NULL,parent TEXT,title TEXT NOT NULL,description TEXT NOT NULL,source_sha256 TEXT NOT NULL,coverage TEXT NOT NULL,proof_authority TEXT,root_cycle TEXT NOT NULL,frontier_cycle TEXT NOT NULL,next_experiment TEXT NOT NULL,source_kind TEXT NOT NULL)')
        self.db.execute('CREATE INDEX IF NOT EXISTS uploaded_codes_parent ON uploaded_codes(parent)')
        self.db.execute('CREATE INDEX IF NOT EXISTS uploaded_codes_cycle ON uploaded_codes(root_cycle)')
        self.db.execute('CREATE TABLE IF NOT EXISTS browser_codes(code TEXT PRIMARY KEY,level INTEGER NOT NULL,parent TEXT,title TEXT NOT NULL,source_url TEXT NOT NULL,page_sha256 TEXT NOT NULL,coverage TEXT NOT NULL,proof_authority TEXT)')
        s=self.db.execute('SELECT value FROM meta WHERE key="schema"').fetchone()
        if s:need(s[0]==STORE,'MSC_STORE_SCHEMA_TAMPER')
        else:self.db.execute('INSERT INTO meta VALUES(?,?)',('schema',STORE))
    def close(self):self.db.close()
    def __enter__(self):return self
    def __exit__(self,*exc):self.close()
    def current(self):
        official=self.db.execute('SELECT sha256,encoding,observed_counts,public_counts,review_state FROM uploaded_release').fetchone()
        if official:
            sha,encoding,obs,public,review=official
            counts={int(k):v for k,v in json.loads(obs).items()}
            published={int(k):v for k,v in json.loads(public).items()}
            actual={k:self.db.execute('SELECT COUNT(*) FROM uploaded_codes WHERE level=?',(k,)).fetchone()[0] for k in counts}
            browser_counts={k:self.db.execute('SELECT COUNT(*) FROM browser_codes WHERE level=?',(k,)).fetchone()[0] for k in EXPECTED}
            pages=self.db.execute('SELECT COUNT(*) FROM browser_pages').fetchone()[0]
            return {'schema':TASK,'disposition':'MSC2020_FULL_UPLOADED_RELEASE_INVENTORIED_CENSUS_DISCREPANCY' if counts!=published else 'MSC2020_FULL_UPLOADED_RELEASE_INVENTORIED',
                'counts':actual,'uploaded_source':True,'published_counts':published,'published_census_matches':counts==published,
                'browser_verified_counts':browser_counts,'browser_pages':pages,'expected':published,
                'complete_code_coverage':actual==counts,'release_records_complete':actual==counts,
                'source_record_count':sum(counts.values()),'source_sha256':sha,'source_encoding':encoding,
                'source_authenticity':'EXTERNALLY_SUPPLIED_OFFICIAL_URL_NOT_CRYPTOGRAPHICALLY_AUTHENTICATED',
                'mathematical_theorems_derived':0,'proof_coverage_promoted':0,
                'missing_prerequisite':None if counts==published else 'Published 63/529/6022 census does not equal attached source 63/534/6006; independent reconciliation with upstream publisher remains open.',
                'source_review_state':review}
        version=self.db.execute('SELECT sha256,source_validation FROM revisions ORDER BY id DESC LIMIT 1').fetchone()
        sizes={k:self.db.execute('SELECT COUNT(*) FROM codes WHERE level=?',(k,)).fetchone()[0] for k in EXPECTED}
        complete=version is not None and sizes==EXPECTED
        browser_counts={k:self.db.execute('SELECT COUNT(*) FROM browser_codes WHERE level=?',(k,)).fetchone()[0] for k in EXPECTED}
        pages=self.db.execute('SELECT COUNT(*) FROM browser_pages').fetchone()[0]
        return {'schema':TASK,'disposition':'MSC2020_METADATA_INGESTED_UNAUTHENTICATED' if complete else 'DUD_OFFICIAL_MSC2020_BROWSER_COVERAGE_INCOMPLETE' if pages else 'DUD_OFFICIAL_MSC2020_BROWSER_UNVISITED',
                'counts':sizes,'browser_verified_counts':browser_counts,'browser_pages':pages,'expected':EXPECTED,'complete_code_coverage':bool(complete),
                'source_sha256':version[0] if version else None,
                'source_authenticity':'EXTERNALLY_SUPPLIED_NOT_INDEPENDENTLY_AUTHENTICATED' if version else ('EXTERNALLY_TRANSCRIBED_BROWSER_PAGE_NOT_AUTHENTICATED_BY_ENGINE' if pages else 'MISSING'),
                'mathematical_theorems_derived':0,'proof_coverage_promoted':0,
                'missing_prerequisite':None if complete else 'Visit remaining official AMS MSC2020 browser pages, transcribe and verify missing entries; no downloaded database required'}
    def admit(self,source_text,*,source_label=OFFICIAL,expected_head_sha256=None,interrupt=False):
        need(type(source_label) is str and source_label==OFFICIAL,'MSC_UNTRUSTED_SOURCE_LABEL')
        items,counts=parse_csv(source_text)
        h=hashlib.sha256(source_text.encode()).hexdigest()
        self.db.execute('BEGIN IMMEDIATE')
        try:
            existing=self.db.execute('SELECT sha256 FROM revisions ORDER BY id DESC LIMIT 1').fetchone()
            if existing and existing[0]==h:
                self.db.execute('COMMIT');return {**self.current(),'disposition':'MSC2020_SOURCE_DEDUPLICATED'}
            need((existing[0] if existing else None)==expected_head_sha256,'MSC_CONCURRENT_SOURCE_VERSION_CONFLICT')
            self.db.execute('DELETE FROM codes')
            for code,title in sorted(items.items()):
                level=kind(code)
                group='PEDAGOGICAL_METADATA' if code.startswith(('01','97')) else 'UNASSESSED_MATHEMATICAL_CLASS'
                self.db.execute('INSERT INTO codes VALUES(?,?,?,?,?,?,?,?,?)',
                    (code,level,parent(code),title,h,'L0_CATALOG_ONLY',None,
                     'Externally decompose representative typed method for '+code+'; check with independent Math Engine certificates',group))
            self.db.execute('INSERT INTO revisions(sha256,source_url,license,source_validation,source_data) VALUES(?,?,?,?,?)',
                            (h,source_label,LICENSE,'CODE_COUNT_AND_PARENT_VALIDATED_NOT_AUTHENTICITY',source_text.encode('utf-8')))
            if interrupt:raise MSCError('MSC_INJECTED_TRANSACTION_ABORT')
            self.db.execute('COMMIT')
        except BaseException:
            self.db.execute('ROLLBACK');raise
        return self.current()
    def admit_uploaded_release(self,raw,*,expected_head_sha256=None,interrupt=False):
        parsed=parse_source(raw)
        sha=parsed['raw_sha256']
        self.db.execute('BEGIN IMMEDIATE')
        try:
            existing=self.db.execute('SELECT sha256 FROM uploaded_release').fetchone()
            if existing and existing[0]==sha:
                self.db.execute('COMMIT')
                return {**self.current(),'disposition':'MSC_UPLOADED_RELEASE_DEDUPLICATED'}
            need((existing[0] if existing else None)==expected_head_sha256,'MSC_UPLOADED_RELEASE_CONCURRENT_CONFLICT')
            self.db.execute('DELETE FROM uploaded_codes')
            self.db.execute('DELETE FROM uploaded_release')
            for code,(title,description) in sorted(parsed['records'].items()):
                k=kind(code)
                cycle,frontier=cycle_for(code)
                source_kind='PEDAGOGICAL_METADATA' if code.startswith('97') else 'HISTORICAL_METADATA' if code.startswith('01') else 'MATHEMATICAL_CLASS_UNASSESSED'
                self.db.execute('INSERT INTO uploaded_codes VALUES(?,?,?,?,?,?,?,?,?,?,?,?)',
                    (code,k,parent(code),title,description,sha,'L0_CATALOG_ONLY',None,cycle,frontier,next_experiment(code),source_kind))
            self.db.execute('INSERT INTO uploaded_release VALUES(?,?,?,?,?,?,?)',
                (sha,OFFICIAL,parsed['encoding'],raw,json.dumps(parsed['counts'],sort_keys=True),
                 json.dumps(parsed['published_counts'],sort_keys=True),'SOURCE_HASH_AND_FULL_HIERARCHY_AUDITED_COUNTS_DISCREPANCY_RETAINED' if not parsed['published_census_matches'] else 'SOURCE_HASH_AND_FULL_HIERARCHY_AUDITED'))
            if interrupt:raise MSCError('MSC_UPLOADED_RELEASE_INJECTED_ABORT')
            self.db.execute('COMMIT')
        except BaseException:
            self.db.execute('ROLLBACK');raise
        return self.current()
    def admit_browser_page(self,url,entries,*,expected_page_sha256=None,interrupt=False):
        anchor,items=validated_browser_page(url,entries)
        payload=json.dumps({'url':url,'entries':items},sort_keys=True,ensure_ascii=False,separators=(',',':'))
        sha=hashlib.sha256(payload.encode()).hexdigest()
        self.db.execute('BEGIN IMMEDIATE')
        try:
            existing=self.db.execute('SELECT sha256 FROM browser_pages WHERE url=?',(url,)).fetchone()
            if existing and existing[0]==sha:
                self.db.execute('COMMIT');return {**self.current(),'disposition':'MSC_BROWSER_PAGE_DEDUPLICATED'}
            need((existing[0] if existing else None)==expected_page_sha256,'MSC_BROWSER_REVISION_CONFLICT')
            if existing:raise MSCError('MSC_BROWSER_REVISION_REQUIRES_RECONCILIATION')
            for code,title in items.items():
                old=self.db.execute('SELECT title FROM browser_codes WHERE code=?',(code,)).fetchone()
                need(old is None or old[0]==title,'MSC_BROWSER_CROSS_PAGE_TITLE_CONFLICT '+code)
                if old is None:
                    self.db.execute('INSERT INTO browser_codes VALUES(?,?,?,?,?,?,?,?)',
                        (code,kind(code),parent(code),title,url,sha,'L0_SOURCE_TRANSCRIPTION',None))
            self.db.execute('INSERT INTO browser_pages VALUES(?,?,?,?)',(url,sha,anchor,payload))
            if interrupt:raise MSCError('MSC_BROWSER_INJECTED_TRANSACTION_ABORT')
            self.db.execute('COMMIT')
        except BaseException:
            self.db.execute('ROLLBACK');raise
        return self.current()
    def verify_browser(self):
        pages=list(self.db.execute('SELECT url,sha256,anchor,entries_json FROM browser_pages'))
        expected={}
        for url,sha,anchor,raw in pages:
            doc=json.loads(raw)
            a,items=validated_browser_page(doc['url'],[{'code':c,'title':title} for c,title in doc['entries'].items()])
            need(url==doc['url'] and a==anchor and hashlib.sha256(raw.encode()).hexdigest()==sha,'MSC_BROWSER_PAGE_TAMPER')
            for code,title in items.items():
                if code in expected:need(expected[code][0]==title,'MSC_BROWSER_SOURCE_CONFLICT')
                else:expected[code]=(title,url,sha)
        seen=set()
        for code,level,p,title,url,sha,coverage,authority in self.db.execute('SELECT * FROM browser_codes'):
            need(code in expected and level==kind(code) and p==parent(code) and title==expected[code][0] and
                 url==expected[code][1] and sha==expected[code][2] and coverage=='L0_SOURCE_TRANSCRIPTION' and
                 authority is None,'MSC_BROWSER_RECORD_TAMPER')
            seen.add(code)
        need(seen==set(expected),'MSC_BROWSER_RECORD_MISSING')
        return {'pages':len(pages),'codes':len(seen)}
    def verify(self):
        self.verify_browser()
        need(self.db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','MSC_SQLITE_CORRUPTION')
        state=self.current()
        if state.get('uploaded_source'):
            row=self.db.execute('SELECT sha256,source_url,encoding,raw,observed_counts,public_counts FROM uploaded_release').fetchone()
            need(row is not None and row[1]==OFFICIAL and hashlib.sha256(row[3]).hexdigest()==row[0], 'MSC_UPLOADED_RELEASE_TAMPER')
            p=parse_source(row[3]);need(p['raw_sha256']==row[0] and p['encoding']==row[2], 'MSC_UPLOADED_RELEASE_MISMATCH')
            need(json.loads(row[4])=={str(k):v for k,v in p['counts'].items()} and
                 json.loads(row[5])=={str(k):v for k,v in p['published_counts'].items()},'MSC_UPLOADED_COUNTS_TAMPER')
            rows=self.db.execute('SELECT code,level,parent,title,description,source_sha256,coverage,proof_authority,root_cycle,frontier_cycle,next_experiment,source_kind FROM uploaded_codes').fetchall()
            need(len(rows)==p['record_count'],'MSC_UPLOADED_RECORD_COUNT_TAMPER')
            for code,level,ancestor,title,description,source,coverage,authority,root,frontier,experiment,source_kind in rows:
                expected=p['records'].get(code)
                group='PEDAGOGICAL_METADATA' if code.startswith('97') else 'HISTORICAL_METADATA' if code.startswith('01') else 'MATHEMATICAL_CLASS_UNASSESSED'
                need(expected==(title,description) and level==kind(code) and ancestor==parent(code) and
                     source==row[0] and coverage=='L0_CATALOG_ONLY' and authority is None and
                     (root,frontier)==cycle_for(code) and experiment==next_experiment(code) and source_kind==group,
                     'MSC_UPLOADED_RECORD_TAMPER '+code)
            need({r[0] for r in rows}==set(p['records']),'MSC_UPLOADED_MISSING_OR_EXTRA_CODE')
        elif state['complete_code_coverage']:
            h=state['source_sha256']; allrows=list(self.db.execute('SELECT code,level,parent,title,source_sha256,coverage,proof_authority,next_experiment FROM codes'))
            source_row=self.db.execute('SELECT source_data,source_url,license FROM revisions ORDER BY id DESC LIMIT 1').fetchone()
            need(source_row is not None and source_row[1]==OFFICIAL and source_row[2]==LICENSE,'MSC_REVISION_SOURCE_TAMPER')
            raw=source_row[0]; need(hashlib.sha256(raw).hexdigest()==h,'MSC_RAW_SOURCE_HASH_TAMPER')
            expected,_=parse_csv(raw.decode('utf-8'))
            need(len(allrows)==sum(EXPECTED.values()),'MSC_ROW_COUNT_TAMPER')
            for code,level,p,title,source,coverage,authority,experiment in allrows:
                need(level==kind(code) and p==parent(code) and source==h and title==expected[code] and coverage=='L0_CATALOG_ONLY' and authority is None and bool(experiment),'MSC_CODE_TAMPER')
        return state
    def lookup(self,code):
        need(type(code) is str and VALID_RE.fullmatch(code),'MSC_LOOKUP_CODE')
        if self.db.execute('SELECT COUNT(*) FROM uploaded_release').fetchone()[0]:
            row=self.db.execute('SELECT code,level,parent,title,description,source_sha256,coverage,proof_authority,root_cycle,frontier_cycle,next_experiment,source_kind FROM uploaded_codes WHERE code=?',(code,)).fetchone()
            return {'schema':TASK,'disposition':'OFFICIAL_SOURCE_CLASSIFICATION_ONLY' if row else 'UNKNOWN_OFFICIAL_SOURCE_CODE',
                    'record':dict(zip(('code','level','parent','title','description','source_sha256','coverage','proof_authority','root_cycle','frontier_cycle','next_experiment','source_kind'),row)) if row else None,
                    'no_mathematical_conclusion':True}
        row=self.db.execute('SELECT code,level,parent,title,source_sha256,coverage,proof_authority,next_experiment,source_kind FROM codes WHERE code=?',(code,)).fetchone()
        if row is None:
            b=self.db.execute('SELECT code,level,parent,title,source_url,page_sha256,coverage,proof_authority FROM browser_codes WHERE code=?',(code,)).fetchone()
            if b:return {'schema':TASK,'disposition':'BROWSER_PAGE_SOURCE_TRANSCRIBED_NOT_MATHEMATICAL_PROOF',
                'record':dict(zip(('code','level','parent','title','source_url','page_sha256','coverage','proof_authority'),b)),
                'no_mathematical_conclusion':True}
        return {'schema':TASK,'disposition':'CLASS_METADATA_FOUND' if row else 'UNKNOWN_OR_SOURCE_PENDING',
                'record':dict(zip(('code','level','parent','title','source_sha256','coverage','proof_authority','next_experiment','source_kind'),row)) if row else None,
                'no_mathematical_conclusion':True}

def run(request,catalog):
    need(type(request) is dict and request.get('schema')==TASK,'MSC_REQUEST_SCHEMA')
    action=request.get('action')
    if action=='status':need(set(request)=={'schema','action'},'MSC_STATUS_FIELDS');return catalog.verify()
    if action=='lookup':need(set(request)=={'schema','action','code'},'MSC_LOOKUP_FIELDS');return catalog.lookup(request['code'])
    if action=='import_browser_page':
        need(set(request)=={'schema','action','url','entries','expected_page_sha256'},'MSC_BROWSER_IMPORT_FIELDS')
        return catalog.admit_browser_page(request['url'],request['entries'],expected_page_sha256=request['expected_page_sha256'])
    if action=='import_uploaded_release':
        need(set(request)=={'schema','action','source_base64','source_url','expected_head_sha256'},'MSC_UPLOAD_IMPORT_FIELDS')
        need(request['source_url']==OFFICIAL and type(request['source_base64']) is str and len(request['source_base64'])<4000000,'MSC_UPLOAD_INPUT')
        try:raw=base64.b64decode(request['source_base64'],validate=True)
        except (ValueError,base64.binascii.Error):raise MSCError('MSC_UPLOAD_BASE64_INVALID')
        return catalog.admit_uploaded_release(raw,expected_head_sha256=request['expected_head_sha256'])
    if action=='import_csv':
        need(set(request)=={'schema','action','source_text','source_url','expected_head_sha256'},'MSC_IMPORT_FIELDS')
        return catalog.admit(request['source_text'],source_label=request['source_url'],expected_head_sha256=request['expected_head_sha256'])
    raise MSCError('MSC_UNKNOWN_ACTION')
