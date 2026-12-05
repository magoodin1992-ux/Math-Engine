"""Transactional Math Engine-owned refinement admission inside its ONE N/R/H store.

No standalone engine or extra learning DB. Explicit initialize/admit calls use
SQLite BEGIN IMMEDIATE and compare-and-swap on the prior state digest. The
candidate cannot change the fixed native certificate checker or retroactively
rewrite the pre-state authorization or goal. Historical receipts are replayed
on audit and cold restart. Source documents are not adopted as axioms.
"""
from __future__ import annotations
import json
import sqlite3
from .refinement import (sha,canon,require,name,validate_state,replay,affine,rational,
                         RefinementError,CERT)

TASK='MATH_ENGINE_REFINEMENT_LEDGER_TASK_V1'
MAX_ENTRIES=128

def exists(db):
    return db.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='refinement_sessions'").fetchone() is not None

def migrate(db):
    db.execute('''CREATE TABLE IF NOT EXISTS refinement_sessions (
       session_id TEXT PRIMARY KEY,
       genesis_json TEXT NOT NULL, genesis_hash TEXT NOT NULL,
       current_json TEXT NOT NULL, current_hash TEXT NOT NULL)''')
    db.execute('''CREATE TABLE IF NOT EXISTS refinement_history (
       seq INTEGER PRIMARY KEY AUTOINCREMENT,
       session_id TEXT NOT NULL REFERENCES refinement_sessions(session_id),
       before_hash TEXT NOT NULL, after_hash TEXT NOT NULL,
       proof_json TEXT NOT NULL, previous_hash TEXT NOT NULL,
       entry_hash TEXT NOT NULL)''')

def audit(db,verify_native):
    if not exists(db):
        return {'sessions':0,'admitted_paths':0,'journal_head':'0'*64,'store':'NOT_YET_INITIALIZED'}
    require(db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','REF_STORE_INTEGRITY')
    sessions=list(db.execute('SELECT session_id,genesis_json,genesis_hash,current_json,current_hash FROM refinement_sessions ORDER BY session_id'))
    require(len(sessions)<=MAX_ENTRIES,'REF_LEDGER_SESSION_LIMIT')
    all_history=list(db.execute('SELECT seq,session_id,before_hash,after_hash,proof_json,previous_hash,entry_hash FROM refinement_history ORDER BY seq'))
    require(len(all_history)<=MAX_ENTRIES,'REF_LEDGER_PATH_LIMIT')
    roots={}
    for sid,genesis,gh,current,ch in sessions:
        s=json.loads(genesis)
        validate_state(s,verify_native)
        require(gh==sha(s),'REF_GENESIS_HASH')
        roots[sid]=[s,gh]
        require(ch==sha(json.loads(current)),'REF_STORED_STATE_HASH')
    prev='0'*64
    for index,(seq,sid,before,after,proof_json,old,entry_hash) in enumerate(all_history,1):
        require(seq==index and sid in roots and prev==old,'REF_LEDGER_SEQUENCE_OR_PREV')
        require(before==roots[sid][1],'REF_LEDGER_ANCESTRY')
        cert=json.loads(proof_json)
        receipt=replay(cert,verify_native)
        require(receipt['disposition']=='CERTIFIED_REFINEMENT_REPLAYED','REF_LEDGER_PROOF_INVALID')
        require(cert['report']['selected'] is not None,'REF_LEDGER_NO_ACCEPTED_PATH')
        require(cert['report']['base_state_sha256']==before,'REF_LEDGER_CERT_BASE')
        require(cert['task']['state']==roots[sid][0],'REF_LEDGER_SOURCE_STATE')
        endpoint=cert['report']['selected']['endpoint']
        require(sha(endpoint)==after and cert['report']['selected']['endpoint_hash']==after,
                'REF_LEDGER_ENDPOINT_MISMATCH')
        expected=sha({'seq':seq,'session_id':sid,'before':before,'after':after,
                      'certificate_sha256':cert['sha256'],'prev':prev})
        require(expected==entry_hash,'REF_LEDGER_EVENT_HASH')
        roots[sid]=[endpoint,after];prev=entry_hash
    for sid,genesis,gh,current,ch in sessions:
        require(roots[sid]==[json.loads(current),ch],'REF_LEDGER_CURRENT_STATE_MISMATCH')
    return {'sessions':len(sessions),'admitted_paths':len(all_history),'journal_head':prev,
            'store':'NATIVE_MATH_ENGINE_KNOWLEDGE_DB'}

def operate(task,db,verify_native,*,allow_writes=True):
    try:
        require(type(task) is dict and task.get('schema')==TASK,'REF_LEDGER_TASK_SCHEMA')
        action=task.get('action')
        if action=='audit':
            require(set(task)=={'schema','action'},'REF_LEDGER_AUDIT_SHAPE')
            return {'disposition':'CERTIFIED_REFINEMENT_LEDGER_AUDIT','receipt':audit(db,verify_native)}
        if action in ('inspect','execute'):
            require(set(task)==({'schema','action','session_id'} if action=='inspect'
                                else {'schema','action','session_id','algorithm','input'}),
                    'REF_LEDGER_READ_SHAPE')
            sid=name(task['session_id'])
            audit(db,verify_native)
            require(exists(db),'REF_LEDGER_SESSION_NOT_FOUND')
            row=db.execute('SELECT current_json,current_hash FROM refinement_sessions WHERE session_id=?',(sid,)).fetchone()
            require(row is not None,'REF_LEDGER_SESSION_NOT_FOUND')
            if action=='execute':
                state=json.loads(row[0]);alg_id=name(task['algorithm'])
                require(alg_id in state['algorithms'],'REF_EXECUTION_UNKNOWN_ALGORITHM')
                x=rational(task['input']);a,b=affine(state['algorithms'][alg_id]);y=a*x+b
                require(y.numerator.bit_length()<=1024 and y.denominator.bit_length()<=1024,
                        'REF_EXECUTION_RESULT_BUDGET')
                licenses=sorted(k for k,v in state['guarantees'].items() if v['algorithm']==alg_id)
                return {'disposition':'CERTIFIED_AFFINE_EXECUTION','state_hash':row[1],
                        'algorithm':alg_id,'input':task['input'],
                        'output':[y.numerator,y.denominator],
                        'guarantees_rechecked':licenses,
                        'proof':'EXACT_Q_AFFINE_SUBSTITUTION_FOR_ALL_RATIONAL_INPUTS'}
            return {'disposition':'CERTIFIED_REFINEMENT_STATE_READ','state':json.loads(row[0]),'state_hash':row[1]}
        require(allow_writes,'REF_LEDGER_WRITE_DISALLOWED')
        if action=='initialize':
            require(set(task)=={'schema','action','session_id','state'},'REF_LEDGER_INIT_SHAPE')
            sid=name(task['session_id']);state=task['state']
            validate_state(state,verify_native)
            h=sha(state)
            audit(db,verify_native)
            migrate(db)
            db.execute('BEGIN IMMEDIATE')
            try:
                require(db.execute('SELECT 1 FROM refinement_sessions WHERE session_id=?',(sid,)).fetchone() is None,
                        'REF_LEDGER_SESSION_EXISTS')
                require(db.execute('SELECT COUNT(*) FROM refinement_sessions').fetchone()[0]<MAX_ENTRIES,
                        'REF_LEDGER_SESSION_LIMIT')
                db.execute('INSERT INTO refinement_sessions VALUES (?,?,?,?,?)',(sid,canon(state),h,canon(state),h))
                db.execute('COMMIT')
            except BaseException:
                db.execute('ROLLBACK');raise
            return {'disposition':'CERTIFIED_REFINEMENT_SESSION_INITIALIZED','session_id':sid,'state_hash':h}
        if action=='admit':
            require(set(task)=={'schema','action','session_id','certificate'},'REF_LEDGER_ADMIT_SHAPE')
            sid=name(task['session_id']);certificate=task['certificate']
            require(type(certificate) is dict and certificate.get('schema')==CERT,'REF_LEDGER_PROOF_SCHEMA')
            check=replay(certificate,verify_native)
            require(check.get('disposition')=='CERTIFIED_REFINEMENT_REPLAYED','REF_LEDGER_PROOF_REPLAY_FAILED')
            report=certificate['report'];selected=report['selected']
            require(selected is not None,'REF_LEDGER_HOLD_CANNOT_ADMIT')
            require(exists(db),'REF_LEDGER_NOT_INITIALIZED')
            audit(db,verify_native)
            db.execute('BEGIN IMMEDIATE')
            try:
                row=db.execute('SELECT current_json,current_hash FROM refinement_sessions WHERE session_id=?',(sid,)).fetchone()
                require(row is not None,'REF_LEDGER_SESSION_NOT_FOUND')
                require(sha(json.loads(row[0]))==row[1],'REF_LEDGER_CURRENT_TAMPER')
                require(row[1]==report['base_state_sha256'] and json.loads(row[0])==certificate['task']['state'],
                        'REF_LEDGER_STALE_BASE_REJECTED')
                after=selected['endpoint_hash']
                require(after==sha(selected['endpoint']),'REF_LEDGER_BAD_ENDPOINT')
                last=db.execute('SELECT COUNT(*),MAX(seq) FROM refinement_history').fetchone()
                require(last[0]<MAX_ENTRIES,'REF_LEDGER_PATH_LIMIT')
                prevrow=db.execute('SELECT entry_hash FROM refinement_history ORDER BY seq DESC LIMIT 1').fetchone()
                prev=prevrow[0] if prevrow else '0'*64
                seq=last[0]+1
                entry_hash=sha({'seq':seq,'session_id':sid,'before':row[1], 'after':after,
                                'certificate_sha256':certificate['sha256'],'prev':prev})
                db.execute('INSERT INTO refinement_history VALUES (?,?,?,?,?,?,?)',
                           (seq,sid,row[1],after,canon(certificate),prev,entry_hash))
                db.execute('UPDATE refinement_sessions SET current_json=?,current_hash=? WHERE session_id=?',
                           (canon(selected['endpoint']),after,sid))
                db.execute('COMMIT')
            except BaseException:
                db.execute('ROLLBACK');raise
            return {'disposition':'CERTIFIED_REFINEMENT_PATH_ADMITTED','session_id':sid,
                    'new_state_hash':after,'journal_entry_hash':entry_hash,
                    'new_revision':selected['endpoint']['revision']}
        raise RefinementError('REF_LEDGER_ACTION_UNSUPPORTED')
    except (RefinementError,OverflowError,ValueError,TypeError,KeyError,
            sqlite3.DatabaseError,RecursionError) as e:
        return {'disposition':'FAIL_CLOSED','reason':str(e),'no_mathematical_conclusion':True}
