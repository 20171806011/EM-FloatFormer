"""Check local integrity, Python syntax and relative Markdown links without network access."""
from pathlib import Path
from hashlib import sha256
import ast
import re
import csv
import json
import lzma

ROOT = Path(__file__).resolve().parent

def fail(message):
    raise SystemExit(message)

def check_recovery(seen):
    """Check the preserved ZIP entries and the three additional companion files."""
    rows = (ROOT / 'records' / 'recovery.tsv').read_text(encoding='utf-8').splitlines()
    checked = set()
    counts = {'exact': 0, 'technical-extract': 0, 'companion': 0}
    for row in csv.DictReader(rows, delimiter='\t'):
        rel, status = row['path'], row['status']
        if rel in checked or rel not in seen or status not in counts:
            fail('Invalid recovery entry ' + rel)
        checked.add(rel)
        counts[status] += 1
        if status == 'technical-extract':
            if rel != 'repro/original/EMF_R304_Codex.md':
                fail('Unexpected excerpt ' + rel)
            continue
        data = (ROOT / rel).read_bytes()
        if len(data) != int(row['original_bytes']) or sha256(data).hexdigest() != row['original_sha256']:
            fail('Source mismatch ' + rel)
    if counts != {'exact': 206, 'technical-extract': 1, 'companion': 3}:
        fail('Incomplete recovery table')
    print('PASS recovery sources', counts)



def check_frontier(seen):
    needed = {'FRONTIER.md', 'repro/frontier.py', 'repro/negative_controls.py',
              'records/frontier.txt',
              'repro/s79/legality.py', 'repro/s79/legality.txt',
              'repro/s79/chains.py', 'repro/s79/chains.txt',
              'repro/s89-90/density.py', 'repro/s89-90/run.txt',
              'repro/s79/bounds.txt.xz', 'repro/s79/shards.json'}
    if not needed <= seen:
        fail('Missing frontier files')
    payload = lzma.decompress((ROOT / 'repro/s79/bounds.txt.xz').read_bytes())
    if len(payload) != 4022675 or sha256(payload).hexdigest() != (
            '0cf8587609bb052ae2256595bafcc0d94982458153f96cbd99c13f40afe1dbb5'):
        fail('Incorrect bound transcript')
    lines = payload.splitlines(keepends=True)
    keys = [line.split(b' ')[0] for line in lines]
    if len(lines) != 17782 or keys != sorted(set(keys)):
        fail('Incorrect key count or order')
    expected = json.loads((ROOT / 'repro/s79/shards.json').read_bytes())
    if len(expected) != 8:
        fail('Incorrect shard count')
    for i, entry in enumerate(expected):
        block = lines[i::8]
        if len(block) != entry['cases'] or sha256(b''.join(block)).hexdigest() != entry['sha256']:
            fail('Bound table mismatch for shard ' + str(i))
    print('PASS transcript', len(lines), 'rows and', len(expected), 'shard digests')


def check():
    manifest = ROOT / 'SHA256SUMS'
    seen = set()
    links = sources = archives = 0
    witness_rows = set()
    entries = manifest.read_text(encoding='utf-8').splitlines()
    for line in entries:
        digest, sep, rel = line.partition('  ')
        path = ROOT / rel
        if (not sep or not re.fullmatch('[0-9a-f]{64}', digest) or rel in seen
                or Path(rel).is_absolute() or '..' in Path(rel).parts
                or not path.is_file() or ROOT not in path.resolve().parents):
            fail('Invalid or missing path ' + rel)
        seen.add(rel)
        data = path.read_bytes()
        if sha256(data).hexdigest() != digest:
            fail('SHA-256 mismatch ' + rel)
        if rel.endswith('.py'):
            tree = ast.parse(data, filename=rel)
            compile(tree, rel, 'exec')
            sources += 1
        elif rel.endswith('.md'):
            for dest in re.findall(r'\[[^\]\n]*\]\(([^\)\n]+)\)', data.decode('utf-8')):
                if dest.startswith(('https://', 'http://', '#')):
                    continue
                target = (path.parent / dest.partition('#')[0]).resolve()
                if not target.exists() or (target != ROOT and ROOT not in target.parents):
                    fail('Broken link in ' + rel + ' -> ' + dest)
                links += 1
        elif rel.endswith('.json.xz'):
            obj = lzma.decompress(data)
            json.loads(obj)
            row = sha256(obj).hexdigest() + '  ' + rel[:-3]
            witness_rows.add(row)
            archives += 1
    expected = (ROOT / 'records' / 'witnesses.sha256').read_text(encoding='utf-8').splitlines()
    if len(expected) != 39 or len(witness_rows) != 39 or witness_rows != set(expected):
        fail('Missing or altered JSON witness')
    check_recovery(seen)
    check_frontier(seen)
    wanted = {'supplements/%02d.md' % i for i in range(1,93)}
    if not wanted.issubset(seen):
        fail('Missing supplement entries')
    print('PASS', len(seen), 'files,', sources, 'Python sources,', links,
          'relative links,', archives, 'compressed JSON files')
    print('This is an integrity check. See REPRODUCE.md for the mathematical verifiers.')

if __name__ == '__main__':
    check()
