"""Compile all new proofs, replay their kernels and check the two independent solvers."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
UPSTREAM = HERE.parent / 'm8_lineage_lifetime'
BASE = ('Sharp', 'Solver', 'PivotColumns', 'Audit', 'Sampling', 'TruthDesign', 'AdaptiveAudit')
NEW = ('Backbone', 'SideFee', 'GraphEnvelope', 'GraphOrder', 'GraphOrderLower',
       'GraphOrderWitness', 'GraphExamples', 'StairIndices', 'Stair', 'TightMargin',
       'NonTight', 'UniversalEnvelope', 'Extremum', 'ParFamily', 'StarBridge', 'StarLower',
       'StarUpper', 'StarPolicyBridge', 'Interaction', 'InteractionFee', 'InteractionOrder')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def command(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding='utf-8')
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout


def audit(source, output):
    if re.search(r'\b(?:sorry|admit|native_decide|implemented_by|sorryAx|axiom)\b', source):
        raise ValueError('Unexpected proof construct')
    declared = re.findall(r'^(?:private )?theorem\s+(\w+)', source, re.M)
    printed = re.findall(r'^#print axioms ([\w.]+)$', source, re.M)
    if Counter(declared) != Counter(name.split('.')[-1] for name in printed):
        raise ValueError('Missing or repeated theorem axiom report')
    seen = []
    for line in output.splitlines():
        entry = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        if not entry:
            raise ValueError(f'Unexpected Lean output: {line}')
        seen.append(entry[1].split('.')[-1])
        if entry[2] and not set(entry[2].split(', ')) <= ALLOWED:
            raise ValueError(f'Unexpected axiom: {line}')
    if seen != [name.split('.')[-1] for name in printed]:
        raise ValueError('Incomplete proof transcript')
    return len(declared)


def compare_log(name, value, record):
    path = HERE / name
    if record:
        path.write_text(value, encoding='utf-8')
    elif path.read_text(encoding='utf-8') != value:
        raise ValueError(f'Output differs from {name}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--leanchecker', help='defaults to leanchecker next to lean')
    parser.add_argument('--record', action='store_true', help='update the two transcripts')
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        parser.error('Lean 4.36.0 is required')
    checker = args.leanchecker or str(Path(lean).with_name('leanchecker' + Path(lean).suffix))
    if not shutil.which(checker):
        parser.error('Set --leanchecker to the toolchain replay executable')
    version = command([lean, '--version'], HERE, os.environ).strip()
    if not version.startswith('Lean (version 4.36.0,') or '611c117b' not in version:
        parser.error(f'Expected the official Lean 4.36.0 build, got {version}')
    if {p.stem for p in HERE.glob('*.lean')} != set(NEW):
        raise ValueError('Build manifest differs from the new Lean sources')
    sections = []
    count = 0
    with tempfile.TemporaryDirectory(prefix='m8-k2-build-') as build:
        # Ignore preexisting local .oleans. All non-Std dependencies come from the checkout.
        env = dict(os.environ, LEAN_PATH=build, LEAN_NUM_THREADS='2',
                   PATH=str(Path(lean).resolve().parent) + os.pathsep + os.environ['PATH'])
        for mod in (*BASE, *NEW):
            cwd = UPSTREAM if mod in BASE else HERE
            print(f'Compile and replay {mod}', flush=True)
            flags = ['-j', '2', '-DwarningAsError=true', '-o', f'{build}/{mod}.olean', mod+'.lean']
            transcript = command([lean, *flags], cwd, env)
            replay = command([checker, '-v', mod], cwd, env)
            if replay.strip() != f'replaying {mod}':
                raise ValueError(f'Unexpected replay output: {replay!r}')
            if mod in NEW:
                count += audit((cwd / (mod+'.lean')).read_text(encoding='utf-8'), transcript)
            executable = f'$ lean -j 2 -DwarningAsError=true -o "$build/{mod}.olean" {mod}.lean\n'
            directory = '../m8_lineage_lifetime' if mod in BASE else '.'
            sections.append(f'# cwd {directory}\n' + executable + transcript
                            + f'$ leanchecker -v {mod}\n' + replay)
    compare_log('LEAN_CHECK.txt', '\n'.join(sections), args.record)
    checks = []
    for script in ('game_checks.py', 'order_solver.py'):
        checks.append(f'$ python3 -I -B {script}\n' +
                      command([sys.executable, '-I', '-B', script], HERE, os.environ))
    compare_log('CHECKS.txt', '\n'.join(checks), args.record)
    print(version)
    print(f'{len(NEW)} new modules; {count} new theorem declarations and axiom reports; '
          f'{len(BASE)} upstream dependency modules. All compiled and replayed.')
    print('\n'.join(checks), end='')


if __name__ == '__main__':
    main()
