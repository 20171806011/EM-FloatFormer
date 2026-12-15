"""Compare the independent and original producers with their expected bytes."""
import hashlib
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Use assertions")
def compare(command, record):
    data = subprocess.run([sys.executable, '-I', '-B', *command], cwd=root,
                          stdout=subprocess.PIPE, check=True).stdout
    if data != (root/'expected'/record).read_bytes():
        raise RuntimeError('Mismatch: '+record)
    print('PASS',record,hashlib.sha256(data).hexdigest(),flush=True)

compare(['audit.py'],'audit.txt')
entry = "import sys,runpy; sys.path.insert(0,'original'); runpy.run_path(sys.argv[1],run_name='__main__')"
for name in ('iq_nonlinear','iq_linear','iq_small','iq_frontier'):
    compare(['-c',entry,'original/'+name+'.py'],name+'.json')
