"""Offline verification with stock Lean 4.36.0 for Linux x86-64."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = dict(CoreCube=13, Witness=12, Width=12, Packing=10,
               Policy=8, Spectrum=13, Sections=9)
TOOLS = dict(lean='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
             leanchecker='2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798')
OK = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    if not __debug__:
        raise RuntimeError('run without optimization')
    for name, h in TOOLS.items():
        binpath = shutil.which(name)
        if binpath is None or sha(Path(binpath).read_bytes()) != h:
            raise RuntimeError(f'put pinned Lean bin directory first on PATH: {name}')
        print(name, h)
    with tempfile.TemporaryDirectory() as dst:
        env = dict(PATH=os.environ['PATH'], LEAN_PATH='.', LEAN_NUM_THREADS='2',
                   LC_ALL='C.UTF-8')
        def run(*args):
            r = subprocess.run(args, capture_output=True, cwd=dst, env=env, text=True)
            print(' '.join(args), 'exit', r.returncode, flush=True)
            if r.returncode != 0:
                raise RuntimeError(r.stdout + r.stderr)
            return r.stdout.strip()

        print(run('lean', '--version'))
        lean = ['lean', '-j2', '--trust=0', '-DwarningAsError=true']
        imports = []
        names = []
        for mod, count in MODULES.items():
            fn = mod + '.lean'
            data = (ROOT / fn).read_bytes()
            if re.search(rb'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b', data):
                raise RuntimeError(f'unexpected source token in {fn}')
            print(fn, sha(data))
            decls = re.findall(r'^theorem (\w+)', data.decode(), re.MULTILINE)
            assert len(decls) == count
            names.extend('Late.' + d for d in decls)
            imports.append('import ' + mod)
            (Path(dst) / fn).write_bytes(data)
            assert not run(*lean, '-o', mod + '.olean', fn)
        assert len(names) == len(set(names))
        print('named theorems', len(names))
        script = imports + ['#print axioms ' + d for d in names]
        (Path(dst) / 'Audit.lean').write_text('\n'.join(script) + '\n', encoding='utf-8')
        out = run(*lean, 'Audit.lean').splitlines()
        assert len(out) == len(names)
        for name, row in zip(names, out):
            print(row)
            if row == f"'{name}' does not depend on any axioms":
                continue
            hit = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", row)
            assert hit and set(hit.group(1).split(', ')) <= OK
        for mod in MODULES:
            run('leanchecker', '-v', mod)
        # One fresh kernel process for the entire body. Merge the exact input
        # texts in dependency order, stripping only their first import line.
        bodies = []
        for mod in MODULES:
            src = (Path(dst)/(mod+'.lean')).read_text(encoding='utf8')
            first, body = src.split('\n', 1)
            assert first == 'import Std' or first in imports
            assert not re.search('^import ', body, re.MULTILINE)
            bodies.append(body)
        merged = 'import Std\n' + '\n'.join(bodies)
        print('Combined.lean', sha(merged.encode()))
        (Path(dst) / 'Combined.lean').write_text(merged, encoding='utf8')
        assert not run(*lean, '-o', 'Combined.olean', 'Combined.lean')
        run('leanchecker', '-v', 'Combined')
        run('leanchecker', '--fresh', '-v', 'Combined')
    print('PASS')


if __name__ == '__main__':
    main()
