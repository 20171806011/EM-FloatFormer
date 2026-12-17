"""Offline checks, Lean 4.36.0 release x86_64 Linux. No packages."""
from pathlib import Path
from hashlib import sha256
import os, re, shutil, subprocess, tempfile

ROOT = Path(__file__).resolve().parent
MODULES = dict(Repair=9, Geometric=8, Inventory=9, Net=14, Route=4,
               Hoffman=8, Layers=3, Calendar=11, Synthesis=11)
TOOL_SHA = dict(lean='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
                leanchecker='2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(b):
    return sha256(b).hexdigest()


def replay(path):
    env = {'PATH': os.environ['PATH'], 'LEAN_PATH': '.', 'LEAN_NUM_THREADS': '2',
           'LC_ALL': 'C.UTF-8'}
    compile_lean = ['lean', '-j2', '--trust=0', '-DwarningAsError=true']

    def invoke(*command):
        p = subprocess.run(command, text=True, cwd=path, capture_output=True, env=env)
        print(*command, 'exit', p.returncode, flush=True)
        if p.returncode:
            raise ValueError(p.stdout+p.stderr)
        return p.stdout.strip()

    print(invoke('lean', '--version'))
    bodies, named, imports = [], [], []
    for name, count in MODULES.items():
        fn = name+'.lean'
        data = (ROOT/fn).read_bytes()
        src = data.decode()
        assert not re.search(r'\b(sorry|axiom|admit|native_decide|implemented_by|unsafe)\b', src)
        decls = re.findall(r'^theorem (\w+)', src, re.M)
        assert len(decls) == count
        first, body = src.split('\n',1)
        assert first == 'import Std' or first in imports
        assert not re.search(r'^import ', body, re.M)
        bodies.append(body)
        named.extend('Interface.'+d for d in decls)
        imports.append('import '+name)
        (path/fn).write_bytes(data)
        print(fn, digest(data))
        assert not invoke(*compile_lean, '-o', name+'.olean', fn)
    print('named declarations',len(named))
    assert len(set(named)) == len(named)
    probe = imports + ['#print axioms '+x for x in named]
    (path/'Audit.lean').write_text('\n'.join(probe)+'\n', encoding='utf8')
    rows = invoke(*compile_lean,'Audit.lean').splitlines()
    assert len(rows)==len(named)
    for x,row in zip(named,rows):
        print(row)
        if row==f"'{x}' does not depend on any axioms":
            continue
        m=re.fullmatch("'"+re.escape(x)+r"' depends on axioms: \[([^\]]+)\]",row)
        assert m and set(m[1].split(', ')) <= ALLOWED
    for name in MODULES:
        invoke('leanchecker','-v',name)
    all_src = 'import Std\n'+'\n'.join(bodies)
    print('Combined.lean',digest(all_src.encode()))
    (path/'Combined.lean').write_text(all_src,encoding='utf8')
    assert not invoke(*compile_lean,'-o','Combined.olean','Combined.lean')
    invoke('leanchecker','-v','Combined')
    invoke('leanchecker','--fresh','-v','Combined')
    print('PASS')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions enabled')
    for cmd,h in TOOL_SHA.items():
        fp = shutil.which(cmd)
        if fp is None or digest(Path(fp).read_bytes())!=h:
            raise RuntimeError('put the pinned Linux toolchain on PATH')
        print(cmd,h)
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp))
