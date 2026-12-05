"""Pinned compact parent-kernel resource loader.

Exact original checker bytes and original admitted FOL rules only. Archive and
source-candidate history is retained separately, never silently promoted.
"""
from __future__ import annotations
import hashlib
import json
import pathlib
import shutil
import sqlite3
import tempfile


def open_compact(parent):
    from .parent_runtime import ParentPinError, filehash, _load_module
    store = parent.parents
    manifest = json.loads((store/'COMPACT_PARENT_PINS.json').read_text())
    if manifest.get('schema')!='MATH_ENGINE_COMPACT_PARENT_PIN_V1':
        raise ParentPinError('COMPACT_MANIFEST_SCHEMA')
    raw_pins = parent.pins_path.read_bytes()
    pins = json.loads(raw_pins)['sources']
    if manifest.get('source_pins_sha256')!=hashlib.sha256(raw_pins).hexdigest():
        raise ParentPinError('COMPACT_SOURCE_PINS_CHANGED')
    if manifest.get('parent_archives')!={k:pins[k]['archive_sha256'] for k in ('calculation','logic')}:
        raise ParentPinError('COMPACT_ORIGINAL_PARENT_AUTHORITY_CHANGED')
    source_hashes={
        'logic_cipher_fol.py':'b89414e759e4b753b21b0e09c808d71b0dfed2adad199e11851f6785198fd20f',
        'composition_replay.py':'b4483fbf94466eea6376fee72efdd3ee383f6ff4dfc9559ecd20d3bd2a640e12',
        'independent_stage03.py':'2bc63521a5c482d8f67a49185a55020a35459184a177799ae89041cbb4791dac',
        'LOGIC_FOL_RUNTIME.sqlite':None,
    }
    details=manifest.get('files')
    if type(details) is not dict or set(details)!=set(source_hashes):
        raise ParentPinError('COMPACT_FILE_INVENTORY')
    for name,pin in source_hashes.items():
        path=store/name
        if not path.is_file() or not path.resolve().is_relative_to(store.resolve()):
            raise ParentPinError('COMPACT_RESOURCE_MISSING:'+name)
        observed=filehash(path)
        if details[name].get('sha256')!=observed or details[name].get('size_bytes')!=path.stat().st_size:
            raise ParentPinError('COMPACT_RESOURCE_HASH_MISMATCH:'+name)
        if pin is not None and observed!=pin:
            raise ParentPinError('COMPACT_CHECKER_SOURCE_CHANGED:'+name)
    database=(store/'LOGIC_FOL_RUNTIME.sqlite').resolve()
    con=sqlite3.connect(database.as_uri()+'?mode=ro',uri=True)
    try:
        if con.execute('PRAGMA integrity_check').fetchone()[0]!='ok':
            raise ParentPinError('COMPACT_FOL_DATABASE_INTEGRITY')
        if con.execute('PRAGMA foreign_key_check').fetchall():
            raise ParentPinError('COMPACT_FOL_DATABASE_FOREIGN_KEYS')
        tables={r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        if tables!={'metadata','fol_h_rules'}:
            raise ParentPinError('COMPACT_FOL_DATABASE_TABLES')
        for table,key,count,digest in (
            ('metadata','key',49,'6e092520da845e7c0aea14c63117b955db769554d2f577dacec41b4bfaa39f89'),
            ('fol_h_rules','code',21,'95666f41cc2f0eabde9581d250f175591c135512c9ed0b41a2428722c97ce0c4'),
        ):
            rows=con.execute('SELECT * FROM '+table+' ORDER BY '+key).fetchall()
            h=hashlib.sha256(json.dumps(rows,ensure_ascii=False,separators=(',',':')).encode()).hexdigest()
            if len(rows)!=count or h!=digest:
                raise ParentPinError('COMPACT_ADMITTED_FOL_ROWS_CHANGED:'+table)
    finally:
        con.close()
    parent.tmp=tempfile.TemporaryDirectory(prefix='math_engine_compact_pinned_')
    root=pathlib.Path(parent.tmp.name)
    try:
        logic=root/'logic';logic.mkdir()
        shutil.copyfile(store/'logic_cipher_fol.py',logic/'logic_cipher_fol.py')
        shutil.copyfile(database,logic/'LOGIC_CIPHER_WORKING.sqlite')
        ce=root/'math_engine_ce';ce.mkdir()
        (ce/'__init__.py').write_text('# Unmodified pinned calculation checker sources.\n')
        for name in ('composition_replay.py','independent_stage03.py'):
            shutil.copyfile(store/name,ce/name)
        parent.logic=_load_module('math_engine_g2_logic_'+str(id(parent)),logic/'logic_cipher_fol.py')
        pkg='math_engine_ce';parent._modules=[pkg,pkg+'.composition_replay',pkg+'.independent_stage03']
        pkgmod=_load_module(pkg,ce/'__init__.py');pkgmod.__path__=[str(ce)]
        parent.calc=_load_module(pkg+'.composition_replay',ce/'composition_replay.py')
        parent.logic_kernel=parent.logic.FOLKernel(logic/'LOGIC_CIPHER_WORKING.sqlite')
        return parent
    except Exception:
        parent.__exit__(None,None,None)
        raise
