"""Read-only, source-pinned loader for parent native proof kernels.

Never imports a repackaged/rewritten checker as a trusted authority. Parent archives
are exact checked against the previous G1 evidence; small code and the LC checker
DB are extracted to a disposable runtime solely for execution.
"""
from __future__ import annotations
from contextlib import AbstractContextManager
import hashlib,importlib.util,json,pathlib,sys,tempfile,zipfile,shutil

class ParentPinError(ValueError):pass

def filehash(p):
    with open(p,'rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()

def _extract_member(z, name, destination):
    destination.parent.mkdir(parents=True,exist_ok=True)
    with z.open(name) as src,open(destination,'wb') as dst:shutil.copyfileobj(src,dst, 1024*1024)

def _load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,str(path))
    mod=importlib.util.module_from_spec(spec)
    sys.modules[name]=mod
    spec.loader.exec_module(mod)
    return mod

class ParentKernels(AbstractContextManager):
    """Parent source code remains byte-identical; runtime changes only tempdir."""
    def __init__(self, parents_dir, pins_path=None):
        self.parents=pathlib.Path(parents_dir)
        self.pins_path=pathlib.Path(pins_path) if pins_path else pathlib.Path(__file__).resolve().parents[1]/'SOURCE_PINS.json'
        self.tmp=None;self.logic=None;self.calc=None;self._modules=[]

    def __enter__(self):
        if (self.parents/'COMPACT_PARENT_PINS.json').is_file():
            from .compact_parent_runtime import open_compact
            return open_compact(self)
        pins=json.loads(self.pins_path.read_text())['sources']
        self.tmp=tempfile.TemporaryDirectory(prefix='math_engine_g2_native_')
        root=pathlib.Path(self.tmp.name)
        try:
            for name,item in pins.items():
                path=self.parents/item['archive_filename']
                if not path.is_file() or filehash(path)!=item['archive_sha256']:
                    raise ParentPinError('PARENT_ARCHIVE_PIN_MISMATCH:'+name)
                with zipfile.ZipFile(path) as z:
                    if z.testzip() is not None:raise ParentPinError('PARENT_ARCHIVE_CRC:'+name)
                    for member,expected in ((item['production_db_member'],item['production_db_sha256']),
                                            (item['f_receipt_member'],item['f_receipt_sha256'])):
                        with z.open(member) as f:
                            h=hashlib.sha256()
                            for chunk in iter(lambda:f.read(2**20),b''):h.update(chunk)
                        if h.hexdigest()!=expected:raise ParentPinError('PARENT_MEMBER_MISMATCH:'+name)
                    if name=='logic':
                        target=root/'logic'/'logic_cipher_fol.py';_extract_member(z,'logic_cipher_fol.py',target)
                        _extract_member(z,item['production_db_member'],root/'logic'/'LOGIC_CIPHER_WORKING.sqlite')
                        if filehash(target)!='b89414e759e4b753b21b0e09c808d71b0dfed2adad199e11851f6785198fd20f':
                            raise ParentPinError('FOL_CHECKER_SOURCE_CHANGED')
                    elif name=='calculation':
                        base='GOKU_FULL_SYSTEM_22.16.0/mathematical_one_cipher/ucec/'
                        target=root/'math_engine_ce';target.mkdir(parents=True,exist_ok=True)
                        (target/'__init__.py').write_text('# Import namespace; no engine code patched.\n')
                        for n in ('composition_replay.py','independent_stage03.py'):
                            _extract_member(z,base+n,target/n)
                        if filehash(target/'composition_replay.py')!='b4483fbf94466eea6376fee72efdd3ee383f6ff4dfc9559ecd20d3bd2a640e12':
                            raise ParentPinError('CE_CHECKER_SOURCE_CHANGED')
                        if filehash(target/'independent_stage03.py')!='2bc63521a5c482d8f67a49185a55020a35459184a177799ae89041cbb4791dac':
                            raise ParentPinError('CE_STAGE03_CHECKER_SOURCE_CHANGED')
            self.logic=_load_module('math_engine_g2_logic_'+str(id(self)),root/'logic'/'logic_cipher_fol.py')
            pkg='math_engine_ce';self._modules=[pkg,pkg+'.composition_replay',pkg+'.independent_stage03']
            pkgmod=_load_module(pkg,root/'math_engine_ce'/'__init__.py');pkgmod.__path__=[str(root/'math_engine_ce')]
            self.calc=_load_module(pkg+'.composition_replay',root/'math_engine_ce'/'composition_replay.py')
            self.logic_kernel=self.logic.FOLKernel(root/'logic'/'LOGIC_CIPHER_WORKING.sqlite')
            return self
        except Exception:
            self.__exit__(None,None,None)
            raise

    def __exit__(self,ex_type,ex,tb):
        for k in self._modules:sys.modules.pop(k,None)
        if self.logic is not None:sys.modules.pop(self.logic.__name__,None)
        if self.tmp is not None:self.tmp.cleanup()
        return False
