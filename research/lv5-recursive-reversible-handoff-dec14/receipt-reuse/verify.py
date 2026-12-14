"""Clean, offline, trust-zero Lean replay, including both checker modes."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
HASH = {
    'lean': 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
    'leanchecker': '2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798',
}
MOD = {'Exchange': 37, 'Ladder': 10, 'Burst': 16, 'Cycle': 21, 'Hidden': 4}


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    for name, expected in HASH.items():
        fn = shutil.which(name)
        if not fn or sha256(Path(fn).read_bytes()).hexdigest() != expected:
            raise RuntimeError('Place official Lean 4.36.0 Linux x86_64 bin first on PATH')
        print(name, expected)
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        env = dict(PATH=os.environ['PATH'], LEAN_PATH='.', LEAN_NUM_THREADS='2', LC_ALL='C.UTF-8')

        def run(*args):
            r = subprocess.run(args, cwd=w, env=env, text=True, capture_output=True)
            print(*args, 'exit', r.returncode, flush=True)
            if r.returncode:
                raise RuntimeError((r.stdout + r.stderr)[:3500])
            return r.stdout.rstrip()

        print(run('lean', '--version'))
        opts = ('lean', '-j2', '--trust=0', '-DwarningAsError=true')
        thms = []
        imports = []
        for mod, n in MOD.items():
            src = (ROOT / (mod + '.lean')).read_bytes()
            print(mod + '.lean', sha256(src).hexdigest())
            if re.search(rb'\b(axiom|sorry|admit|unsafe|native_decide|implemented_by)\b', src):
                raise RuntimeError('unsafe/unexpected source')
            found = ['Receipt.' + s for s in re.findall(r'^theorem (\w+)', src.decode(), re.M)]
            assert len(found) == n
            thms += found
            imports.append('import ' + mod)
            (w / (mod + '.lean')).write_bytes(src)
            assert not run(*opts, '-o', mod + '.olean', mod + '.lean')
        assert len(set(thms)) == len(thms)
        print('named theorems', len(thms))
        (w / 'Audit.lean').write_text('\n'.join(imports + ['#print axioms ' + s for s in thms]) + '\n',
                                     encoding='utf-8')
        rows = run(*opts, 'Audit.lean').splitlines()
        assert len(rows) == len(thms)
        for row, name in zip(rows, thms):
            print(row)
            if row == "'" + name + "' does not depend on any axioms":
                continue
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", row)
            assert match and set(match.group(1).split(', ')) <= {'propext', 'Quot.sound', 'Classical.choice'}
        for flags in ((), ('--fresh',)):
            for mod in MOD:
                run('leanchecker', *flags, '-v', mod)
    print('PASS')


if __name__ == '__main__':
    main()
