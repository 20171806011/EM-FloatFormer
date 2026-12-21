"""Check local integrity, Python syntax and relative Markdown links without network access."""
from pathlib import Path
from hashlib import sha256
import ast
import re
import sys
import json
import lzma

ROOT = Path(__file__).resolve().parent

def fail(message):
    raise SystemExit(message)

def check():
    manifest = ROOT / 'SHA256SUMS'
    seen = set()
    links = sources = archives = 0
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
            if row not in (ROOT / 'records' / 'witnesses.sha256').read_text(encoding='utf-8').splitlines():
                fail('Unexpected decompressed certificate ' + rel)
            archives += 1
    wanted = {'supplements/%02d.md' % i for i in range(1,62)}
    if not wanted.issubset(seen):
        fail('Missing supplement entries')
    print('PASS', len(seen), 'files,', sources, 'Python sources,', links,
          'relative links,', archives, 'compressed JSON files')
    print('This is an integrity check. See REPRODUCE.md for the mathematical verifiers.')

if __name__ == '__main__':
    check()
