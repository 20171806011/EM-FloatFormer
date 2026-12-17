"""Run the Lean kernel and inspect every named theorem; no network access."""
from pathlib import Path
import hashlib, os, re, shutil, subprocess, tempfile

MODULES = ('Cube', 'Loss', 'Access', 'Policy', 'Global', 'Pairing', 'Gate', 'Transition')
COUNTS = (26, 15, 21, 28, 14, 6, 10, 5)
ROOT = Path(__file__).resolve().parent
PINS = {
    'lean': 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
    'leanchecker': '2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798',
}
def digest(buf):
    return hashlib.sha256(buf).hexdigest()

def main():
    if not __debug__:
        raise RuntimeError('Do not disable Python assertions')
    for cmd, sha in PINS.items():
        fn = shutil.which(cmd)
        if not fn or digest(Path(fn).read_bytes()) != sha:
            raise RuntimeError('Place the official Lean 4.36.0 Linux x86_64 binaries on PATH: '+cmd)
        print(cmd, sha)

    with tempfile.TemporaryDirectory(prefix="cut-audit-") as d:
        dst = Path(d)
        env = {'PATH':os.environ['PATH'], 'LEAN_PATH':'.', 'LEAN_NUM_THREADS':'2', 'LC_ALL':'C.UTF-8'}
        def run(*args):
            cp = subprocess.run(args, cwd=dst, capture_output=True, text=True, env=env)
            print(' '.join(args), 'exit', cp.returncode, flush=True)
            if cp.returncode:
                raise RuntimeError(cp.stdout + cp.stderr)
            return cp.stdout.strip()

        print(run('lean','--version'))
        checked = ('lean','-j2','--trust=0','-DwarningAsError=true')
        names, bodies = [], []
        dependency = 'Std'
        for mod, n in zip(MODULES, COUNTS, strict=True):
            path = mod + '.lean'
            code = (ROOT / path).read_text()
            first, body = code.split('\n', 1)
            assert first == 'import '+dependency and not re.search(r'^import ', body, re.M)
            assert not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|partial)\b', body)
            found = re.findall(r'^theorem ([.\w]+)', body, re.M)
            assert len(found) == n
            names.extend('Cut.' + f for f in found)
            bodies.append(body)
            dependency = mod
            (dst / path).write_text(code)
            print(path, digest(code.encode()))
            assert not run(*checked, '-o',mod+'.olean',path)
        assert len(names)==len(set(names))==125
        print('Theorem count',len(names))
        (dst / 'Check.lean').write_text('import Transition\n'+''.join('#print axioms '+n+'\n' for n in names))
        rows = run(*checked, 'Check.lean').splitlines()
        for name, line in zip(names,rows,strict=True):
            print(line)
            if line == "'"+name+"' does not depend on any axioms":
                continue
            prefix = "'"+name+"' depends on axioms: ["
            assert line.startswith(prefix) and line.endswith(']')
            assert set(line[len(prefix):-1].split(', ')) <= {'Classical.choice', 'Quot.sound', 'propext'}
        for mod in MODULES:
            run('leanchecker','-v',mod)
        merged = 'import Std\n' + '\n'.join(bodies)
        (dst / 'Merged.lean').write_text(merged)
        print('Merged.lean',digest(merged.encode()))
        assert not run(*checked, '-o','Merged.olean','Merged.lean')
        run('leanchecker','-v','Merged')
        run('leanchecker','--fresh','-v','Merged')
        print('PASS')

if __name__ == '__main__':
    main()
