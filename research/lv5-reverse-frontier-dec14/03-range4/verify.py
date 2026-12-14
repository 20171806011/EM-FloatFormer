"""Replay from an empty private temporary directory. No network, no installs."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = Path(__file__).resolve().parent
MODS = 'Oracle Cert Order Lower Envelope Witness Risk Timing Gaps Labels Machine Joint Consequences'.split()
TRUSTED = {'propext', 'Classical.choice', 'Quot.sound'}
lock = json.loads((HERE/'toolchain-lock.json').read_text())

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def checked_cpu():
    if not __debug__:
        raise RuntimeError('Run Python without -O')
    for check in ['PREREG','EXTENSION']:
        for line in (HERE/(check+'.sha256')).read_text().splitlines():
            d,f=line.split()
            if digest(HERE/f)!=d:
                raise RuntimeError('Scope lock changed: '+f)
    for prog,dest in [('forward','evidence/grid.json'),('reverse','evidence/reverse.json'),
                      ('audit','evidence/controls.txt'),('witness','src/Witness.lean')]:
        out = subprocess.check_output([sys.executable,'-B',str(HERE/(prog+'.py'))],cwd=HERE)
        if out != (HERE/dest).read_bytes():
            raise ValueError('Result differs: '+prog)
        print(prog+' byte match', file=sys.stderr)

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
    with tempfile.TemporaryDirectory(prefix='range-4-') as t:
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
        for m in MODS:
            file = HERE/'src'/(m+'.lean')
            shutil.copyfile(file,root/file.name)
            record.append('sha256 '+m+'.lean '+digest(file))
            text = re.sub(r'/-.*?-/', '', file.read_text(), flags=re.S)
            if re.search(r'\b(sorry|admit|axiom|opaque|unsafe|native_decide|extern)\b',text):
                raise ValueError('Excluded proof construct in '+m)
            ns = []
            for line in text.splitlines():
                if line.startswith('namespace '):
                    ns.append(line.split()[1])
                if line.startswith('end '):
                    if ns.pop() != line.split()[1]:
                        raise ValueError('Unbalanced namespace: '+m)
                if line.startswith('theorem '):
                    names.append('.'.join(ns+[line.split()[1]]))
            if ns or len(set(names)) != len(names):
                raise ValueError('Namespace or declaration issue')
            call('lean','-j2','--trust=0','-DwarningAsError=true','-o',m+'.olean',file.name)
            call('leanchecker','-v',m)
        (root/'Replay.lean').write_text(''.join('import '+m+'\n' for m in MODS) +
                                         ''.join('#print axioms '+name+'\n' for name in names))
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
        record.append('PASS: %d proof modules; %d named theorems; %d successful commands; %s.' % (
            len(MODS),len(names),sum(line=='exit 0' for line in record),', '.join(sorted(used))))
        return '\n'.join(record)+'\n'


if __name__ == '__main__':
    checked_cpu()
    if sys.argv[1:]==['--cpu']:
        print('PASS: protocol digests, forward controller grid, reverse polynomials, controls, Lean witnesses')
        sys.exit(0)
    txt = replay()
    if sys.argv[1:] == ['--print']:
        sys.stdout.write(txt)
    elif sys.argv[1:]:
        raise ValueError('No args, --cpu or --print')
    elif txt != (HERE/'evidence/kernel.txt').read_text():
        raise RuntimeError('Kernel transcript differs')
    else:
        print(txt.splitlines()[-1])


