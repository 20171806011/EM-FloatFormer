"""Recheck the exact transcripts with a clean output directory."""
from pathlib import Path
import hashlib, json, re, os, subprocess as sp, tempfile

MODULES = ['Base', 'Slots', 'Program', 'Decode', 'Install', 'Threshold', 'Weighted', 'Counts', 'Incidence', 'Expansion', 'PrefixCuts', 'Full', 'Zero', 'All', 'Scan', 'Device', 'Price', 'Fixtures', 'Growth', 'Separation']
EXPECTED = 87
PIN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'


HALL = 'Mathlib.Combinatorics.Hall.Finite'
HALL_HASH = '6d04d6f81cfc4fb1e7c8ecc4889eca396f7b534f90dbc52f6ca6a68c6e7fc341'


def verify_hall(tmp, env):
    # Do not overwrite a shared dependency tree. Overlay only the missing
    # path and point all siblings back at the local installation.
    rel = Path(*HALL.split('.'))
    candidates = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(':')]
    for binary in candidates:
        if len(binary.parents) < 4:
            continue
        root = binary.parents[3]
        src = root/rel.with_suffix('.lean')
        if src.is_file() and (binary/'Mathlib').is_dir():
            break
    else:
        raise RuntimeError('Mathlib source tree and its .lake/build/lib/lean needed')
    assert hashlib.sha256(src.read_bytes()).hexdigest() == HALL_HASH
    stage = Path(tmp)
    for component in rel.parent.parts:
        stage /= component
        stage.mkdir()
    for parent,skip in [('Mathlib','Combinatorics'),('Mathlib/Combinatorics','Hall')]:
        if not (binary/parent).is_dir():
            continue
        for src_item in (binary/parent).iterdir():
            if src_item.name != skip:
                (Path(tmp)/parent/src_item.name).symlink_to(src_item,
                                                target_is_directory=src_item.is_dir())
    out = Path(tmp)/rel.with_suffix('.olean')
    log = checked(['lean','--trust=0','-DwarningAsError=true',
                   '-o',str(out),str(rel.with_suffix('.lean'))],env,root)
    log += checked(['leanchecker',HALL],env,tmp)
    name = "Finset.all_card_le_biUnion_card_iff_existsInjective'"
    (Path(tmp)/'HallStatus.lean').write_text(
        f'import {HALL}\n#print axioms {name}\n')
    status = checked(['lean','--trust=0','-DwarningAsError=true',
                      'HallStatus.lean'],env,tmp)
    assert status == (f"'{name}' depends on axioms: "
                      "[propext, Classical.choice, Quot.sound]\n").encode()
    return log+f'{HALL}: SHA-256 {HALL_HASH}, leanchecker returned 0\n'.encode()+status


def checked(command, env=None, wd=None):
    out = sp.run(command, cwd=wd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
    if out.returncode:
        raise RuntimeError(out.stdout.decode())
    return out.stdout


def replay(first=False):
    if not __debug__:
        raise RuntimeError('Python assertions disabled')
    def record(path, data):
        if first:
            Path(path).write_bytes(data)
        else:
            assert Path(path).read_bytes() == data, path + ' differs'
    assert all(os.path.isabs(p) for p in os.environ['LEAN_PATH'].split(':'))
    assert {p.stem for p in Path('.').glob('*.lean')} == set(MODULES)
    assert hashlib.sha256(Path('PREDICTION.md').read_bytes()).hexdigest() == (
        'cd2a63ac73a82dce287893625050c58dfd2cdca0662943e51d1c4d042318e78d')
    physical = checked(['python3','-B','physical.py'])
    assert physical == Path('HOLDOUT.json').read_bytes()
    data = json.loads(physical)
    assert [z['minimum'] for z in data['crossing']] == [6,7,None,5]
    assert [(x['M'],x['feasible']) for x in data['matches']] == [
        (5,False),(6,True),(124,False),(125,True)]
    assert [x['shadow_sizes'][-1][0] for x in data['matches'][::2]] == [1,4]
    record('EXACT.json',checked(['python3','-B','checks.py']))
    ver = checked(['lean','--version'])
    assert PIN in ver.decode() and b'4.36.0' in ver
    names = set()
    report = b''
    log = ver
    with tempfile.TemporaryDirectory(prefix='partial-sweep-') as tmp:
        env = dict(os.environ, LEAN_PATH=tmp+':'+os.environ['LEAN_PATH'])
        log += verify_hall(tmp,env)
        print('Verified Mathlib finite Hall theorem',flush=True)
        for mod in MODULES:
            source = Path(mod+'.lean').read_text()
            assert not re.search(r'\b(?:sorry|admit|unsafe|sorryAx|native_decide|implemented_by|axiom)\b',source)
            req = re.findall(r'^theorem (\w+)\b',source,re.M)
            assert req == re.findall(r'^#print axioms (\w+)$',source,re.M)
            transcript = checked(['lean','--trust=0','-DwarningAsError=true',
                                  '-o',tmp+'/'+mod+'.olean',mod+'.lean'],env)
            lines = transcript.decode().splitlines()
            assert len(lines)==len(req)
            for line, theorem in zip(lines,req):
                m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
                assert m and m[1].split('.')[-1]==theorem and m[1] not in names,line
                if m[2]:
                    assert set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
                names.add(m[1])
            report += transcript
            log += checked(['leanchecker',mod],env,tmp)
            log += f'{mod}: {len(req)} axiom reports, leanchecker returned 0\n'.encode()
            print(f'{mod}: verified {len(req)} theorems',flush=True)
    assert len(names)==EXPECTED
    record('LEAN.txt',report)
    record('CHECKER.txt',log)

if __name__=='__main__':
    replay()
