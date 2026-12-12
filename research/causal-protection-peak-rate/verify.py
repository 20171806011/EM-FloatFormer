"""Recheck the exact transcripts with a clean output directory."""
from pathlib import Path
import re, os, subprocess as sp, tempfile

MODULES = ['Motion', 'World', 'Service', 'Interval', 'Protect', 'Delay', 'Deal', 'Width', 'Two', 'Batch', 'Fixed', 'Radii', 'Coordinates', 'Relax', 'Blend', 'Latch', 'Tracking', 'Pursuit', 'Golden', 'Masks', 'Collision', 'LocalPaths', 'Separation', 'Installation', 'FractionalFloor', 'Capacity', 'Relay', 'Milestones', 'PowerOrder', 'AfterReceipt', 'ProtectedSlots', 'ActiveCut', 'Peak', 'Allowances', 'SafeOrders', 'SingleFlash', 'TimedBlend', 'HalfFlash', 'RichOrders', 'BinaryEnd', 'Fan', 'FanWidths', 'TapeRows', 'TapeBuild', 'FixedRates', 'PowerBands', 'FirstOrder', 'Chronology', 'LastLetter', 'TightFan', 'PeakArithmetic', 'PeakOrders', 'BandEdges', 'TwoDepths', 'Oscillation', 'CrossingCharge', 'WholeFan', 'ChargeWidth', 'PairTags', 'PairTiming', 'PairWitness', 'RateGap', 'PairPrice']
EXPECTED = 375
PIN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'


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
    record('EXACT.json',checked(['python3','-B','checks.py']))
    ver = checked(['lean','--version'])
    assert PIN in ver.decode() and b'4.36.0' in ver
    names = set()
    report = b''
    log = ver
    with tempfile.TemporaryDirectory(prefix='frontier-') as tmp:
        env = dict(os.environ, LEAN_PATH=tmp+':'+os.environ['LEAN_PATH'])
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
