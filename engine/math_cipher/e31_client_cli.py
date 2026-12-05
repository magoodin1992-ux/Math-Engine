"""Language-neutral offline JSON client: python -m math_cipher.e31_client_cli export|replay.

Exchange bytes via stdin/stdout only, never HTTP. The replay entrypoint uses
E31 independent mathematical checker, not the constructing solver.
"""
from __future__ import annotations
import json,sys
from .e31_portable import export,import_artifact
from .native_brain import MathEngine

def main():
 try:
  if len(sys.argv)!=2 or sys.argv[1] not in ('export','replay'):raise ValueError('E31_CLI_ACTION')
  data=json.load(sys.stdin)
  if sys.argv[1]=='replay':out=import_artifact(data)
  else:
   import tempfile
   from pathlib import Path
   with tempfile.TemporaryDirectory() as d:
    with MathEngine(state_path=Path(d)/'e31_client.sqlite',create_state=True) as engine:
     out=export(data,engine)
  print(json.dumps(out,sort_keys=True,separators=(',',':'),ensure_ascii=False))
 except (ValueError,KeyError,TypeError) as e:
  print(json.dumps({'disposition':'E31_CLIENT_REJECTED','reason':str(e)[:160]}),file=sys.stderr);return 2
 return 0
if __name__=='__main__':sys.exit(main())
