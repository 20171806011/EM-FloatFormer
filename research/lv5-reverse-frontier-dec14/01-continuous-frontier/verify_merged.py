"""Replay from an empty private temporary directory. No network, no installs."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = Path(__file__).resolve().parent
MODS = 'Frontier Likelihood Geometry Entropy Hellinger Causal Window Resonance Blocks Robust Tree'.split()
TRUSTED = {'propext', 'Classical.choice', 'Quot.sound'}
lock = json.loads((HERE/'toolchain-lock.json').read_text())

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def replay():
    actual = {p.stem for p in (HERE/'src').glob('*.lean')}
    if set(MODS) != actual:
        raise ValueError('Source list differs from replay list')
    lib = Path(os.environ['MATHLIB_ROOT']).resolve(strict=True)
    for n,h in lock['mathlib']['metadata_sha256'].items():
        if digest(lib/n) != h:
            raise ValueError('Dependency version mismatch: ' + n)
    for n,h in lock['lean']['binary_sha256'].items():
        if digest(Path(shutil.which(n)).resolve()) != h:
            raise ValueError('Use matching official binary: ' + n)
    deps = [lib/'.lake/packages'/p/'.lake/build/lib/lean'
            for p in lock['mathlib']['built_packages_in_search_order']]
    deps.append(lib/'.lake/build/lib/lean')
    record, names = [], []
    with tempfile.TemporaryDirectory(prefix='continuous-query-single-') as t:
        root = Path(t)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[root]+deps)), LEAN_NUM_THREADS='2')

        def call(*args):
            line = '+ ' + ' '.join(args)
            print(line, flush=True, file=sys.stderr)
            res = subprocess.run(args, cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if res.returncode:
                raise RuntimeError(line+'\n'+res.stdout)
            record.extend([line, res.stdout.rstrip(), 'exit 0'])
            return res.stdout.rstrip()

        if call('lean','--version') != lock['lean']['version_output']:
            raise ValueError('Lean version differs')
        imports, bodies = [], []
        for m in MODS:
            file = HERE/'src'/(m+'.lean')
            record.append('sha256 '+m+'.lean '+digest(file))
            raw = file.read_text()
            txt = re.sub(r'/-.*?-/', '', raw, flags=re.S)
            if re.search(r'\b(sorry|admit|axiom|opaque|unsafe|native_decide|extern)\b',txt):
                raise ValueError('Excluded proof construct in '+m)
            ns = []
            for line in txt.splitlines():
                if line.startswith('namespace '):
                    ns.append(line.split()[1])
                if line.startswith('end '):
                    if ns.pop() != line.split()[1]:
                        raise ValueError('Unbalanced namespace: '+m)
                if line.startswith('theorem '):
                    names.append('.'.join(ns+[line.split()[1]]))
            if ns or len(set(names)) != len(names):
                raise ValueError('Namespace or declaration issue')
            # Concatenate the exact original bodies in dependency order.
            # Replace imports of these local modules with their bodies,
            # deduplicate external imports, and preserve file-local scopes.
            rest=[]
            for line in raw.splitlines():
                if line.startswith('import '):
                    name=line.removeprefix('import ').strip()
                    if name not in MODS and name not in imports:
                        imports.append(name)
                elif line != 'noncomputable section':
                    rest.append(line)
            bodies.append(f'section AuditSource{m}\n' + '\n'.join(rest) + f'\nend AuditSource{m}\n')
        merged=''.join(f'import {m}\n' for m in imports)+'\nnoncomputable section\n'+'\n'.join(bodies)
        (root/'Replay.lean').write_text(merged + ''.join('#print axioms '+name+'\n' for name in names))
        record.append('sha256 generated Replay.lean '+digest(root/'Replay.lean'))
        out = call('lean','-j2','--trust=0','-DwarningAsError=true','-o','Replay.olean','Replay.lean')
        if len(out.splitlines()) != len(names):
            raise RuntimeError('Unexpected report length:\n'+out)
        used = set()
        for name,line in zip(names,out.splitlines()):
            pre = "'"+name+"' "
            if not line.startswith(pre):
                raise RuntimeError(line)
            rest = line[len(pre):]
            if rest == 'does not depend on any axioms':
                continue
            m = re.fullmatch(r'depends on axioms: \[([^\]]+)\]',rest)
            if not m:
                raise RuntimeError(line)
            used.update(m.group(1).split(', '))
        if not used <= TRUSTED:
            raise ValueError(repr(used))
        call('leanchecker','-v','Replay')
        call('leanchecker','--fresh','-v','Replay')
        record.append('PASS: %d source modules replayed in one isolated module; %d named theorems; %d successful commands; %s.' % (
            len(MODS),len(names),sum(line=='exit 0' for line in record),', '.join(sorted(used))))
        return '\n'.join(record)+'\n'


if __name__ == '__main__':
    if sys.argv[1:] != ['--print']:
        expected, name = (HERE/'evidence/prereg.sha256').read_text().split()
        if name != 'PREREG.md' or digest(HERE/name) != expected:
            raise ValueError('Preregistration differs from frozen digest')
    for prog, result in ([] if sys.argv[1:] == ['--print'] else [('audit','rational')]):
        out = subprocess.check_output([sys.executable,'-B',str(HERE/(prog+'.py'))])
        if out != (HERE/'evidence'/(result+'.txt')).read_bytes():
            raise ValueError('Arithmetic result differs: '+prog)
        print(prog+' byte match', file=sys.stderr)
    txt = replay()
    if sys.argv[1:] == ['--print']:
        sys.stdout.write(txt)
    elif sys.argv[1:]:
        raise ValueError('No args or --print')
    elif txt != (HERE/'evidence/merged.txt').read_text():
        raise RuntimeError('Kernel transcript differs')
    else:
        print(txt.splitlines()[-1])



