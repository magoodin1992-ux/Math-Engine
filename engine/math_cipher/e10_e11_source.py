"""E10/V02 + E11/V03: exact, offline full-source MSC2020 metadata audit.

The attached official-file candidate is byte-preserved. Every source row is
accounted for; a mismatch with the MSC2020 announcement's published census is
reported, never fixed by manufactured codes or silent omissions. Classification
records and planned DGR cycles confer no mathematical proof authority.
"""
from __future__ import annotations
import csv, hashlib, io, re

UPLOAD_SHA256 = 'f7c889354c202551fe01f89bad2ae95ccadec4c57ac1f6f9de38bbd658d3c78c'
PUBLISHED = {2: 63, 3: 529, 5: 6022}
ATTACHED = {2: 63, 3: 534, 5: 6006}
LEVEL = re.compile(r'(?:[0-9]{2}-XX|[0-9]{2}[A-Z]xx|[0-9]{2}(?:[A-Z][0-9]{2}|-[0-9]{2}))\Z')

class SourceValidationError(ValueError): pass

def _kind(code):
    if code.endswith('-XX'):return 2
    if code.endswith('xx'):return 3
    return 5

def _parent(code):
    if _kind(code)==2:return None
    if _kind(code)==3 or code[2]=='-':return code[:2]+'-XX'
    return code[:3]+'xx'

def decode_source(raw):
    if not isinstance(raw,bytes) or not 10000 < len(raw) < 3_000_000:
        raise SourceValidationError('MSC_INVALID_SOURCE_BYTES')
    try:
        return raw.decode('utf-8-sig'),'utf-8-sig'
    except UnicodeDecodeError:
        # This source uses legacy Western punctuation and diacritics.
        text=raw.decode('cp1252')
        if text.encode('cp1252')!=raw:raise SourceValidationError('MSC_ENCODING_NOT_REVERSIBLE')
        return text,'cp1252'

def parse_source(raw, *, allow_unpinned_published=False):
    text,encoding=decode_source(raw)
    reader=csv.DictReader(io.StringIO(text,newline=''),delimiter='\t')
    if reader.fieldnames!=['code','text','description']:
        raise SourceValidationError('MSC_HEADER_MUST_BE_CODE_TEXT_DESCRIPTION')
    items={}
    for row in reader:
        if None in row or set(row)!={'code','text','description'}:
            raise SourceValidationError('MSC_MALFORMED_ROW')
        code,title,description=row['code'],row['text'],row['description']
        if not isinstance(code,str) or not LEVEL.fullmatch(code):
            raise SourceValidationError('MSC_INVALID_CODE '+repr(code))
        if code in items:raise SourceValidationError('MSC_DUPLICATE_CODE '+code)
        if not title or not description or len(title)>1500 or len(description)>3000:
            raise SourceValidationError('MSC_INVALID_TITLE_OR_DESCRIPTION '+code)
        items[code]=(title,description)
    counts={k:sum(_kind(code)==k for code in items) for k in PUBLISHED}
    sha=hashlib.sha256(raw).hexdigest()
    if counts[2]!=63:raise SourceValidationError('MSC_MAJOR_CLASS_COUNT '+str(counts))
    for code in items:
        parent=_parent(code)
        if parent is not None and parent not in items:
            raise SourceValidationError('MSC_MISSING_PARENT '+code+' -> '+parent)
    if counts!=PUBLISHED:
        # The uploaded release has 6603 records, not the published 6614.
        # Treat that exact byte snapshot as complete *as supplied*, and keep
        # the public census discrepancy OPEN. Do not generalize this exception.
        if counts!=ATTACHED or sha!=UPLOAD_SHA256:
            raise SourceValidationError('MSC_UNPINNED_NONCONFORMING_RELEASE '+str(counts))
    elif not allow_unpinned_published and sha!=UPLOAD_SHA256:
        # Future official revisions need explicit promotion by a worker;
        # counts alone are insufficient to authenticate an arbitrary file.
        raise SourceValidationError('MSC_NEW_SOURCE_REVISION_REQUIRES_REVIEW')
    if len(items)!=sum(counts.values()):raise SourceValidationError('MSC_SOURCE_INVENTORY_INCONSISTENT')
    return {'records':items,'counts':counts,'raw_sha256':sha,'encoding':encoding,
            'published_counts':PUBLISHED,'published_census_matches':counts==PUBLISHED,
            'release_records_complete':True,'record_count':len(items),
            'source_authenticity':'USER_SUPPLIED_OFFICIAL_URL_NOT_CRYPTOGRAPHICALLY_AUTHENTICATED'}

def cycle_for(code):
    root='M'+code[:2]
    if _kind(code)==2:return root,root+'.ROOT-001'
    return root,root+'.'+code+'-001'

def next_experiment(code):
    root,cycle=cycle_for(code)
    if code.startswith('97'):
        return 'DGR '+cycle+': externally formalize proof-linked instructional claim or diagnostic; check theorem separately; keep pedagogy nonauthoritative.'
    if code.startswith('01'):
        return 'DGR '+cycle+': externally formalize historically attributed theorem and independently verify assumptions/provenance.'
    return 'DGR '+cycle+': externally supply a new typed representative method; seek independently replayable Math Engine certificate or record DUD.'
