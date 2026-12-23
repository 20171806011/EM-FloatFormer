from pathlib import Path
import hashlib
import seven
pieces = seven.checkpoints(Path('seven-new.log'), 256)
assert sorted(pieces) == list(range(256))
raw = ''.join(line + '\n' for j in range(256) for line in pieces[j])
assert hashlib.sha256(raw.encode()).hexdigest() == '6515ff7dcec7ebecda20cc6c36f5ee340c11028ed81b43cfa3ff5bafab5c09ce'
