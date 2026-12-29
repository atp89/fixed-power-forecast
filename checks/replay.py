"""Reproduce the exact results in an isolated working copy."""
from pathlib import Path
import tempfile,shutil,subprocess,sys,json
if not __debug__:raise SystemExit("Assertions must be enabled")
base=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
 d=Path(d)
 shutil.copy(base/'signproof.json', d)
 for stem in ['shell_exact','positive','verify_low_degree','quadratic']:
  subprocess.run([sys.executable,str(base/(stem+'.py'))],cwd=d,check=True)
  if stem=='quadratic':continue
  name=('rational_checks' if stem=='verify_low_degree' else stem)+'.json'
  if json.loads((base/name).read_text())!=json.loads((d/name).read_text()):
   raise ValueError(f'Exact result mismatch in {name}')
  print('Verified',name,flush=True)
