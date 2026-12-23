"""Negative controls for the R304 certificate, using temporary in-memory copies."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import lzma
import sys
from unittest.mock import patch

import frontier as f

if not __debug__:
    raise RuntimeError('enable assertions')


def rejects(kind, action, message=None):
    try:
        action()
    except kind as exc:
        if message is not None:
            assert message in str(exc), (message, str(exc))
    else:
        raise AssertionError('invalid input accepted')


def file_checks():
    original = Path.read_bytes
    for name, digest in (
        ('master.json', f.MASTER),
        ('shards.json', f.SHARDS),
        ('bounds.txt.xz', f.TABLE),
        ('proof-04.json.xz', f.RAW[4]),
    ):
        target = f.BASE/name
        data = original(target)
        if name.endswith('.xz'):
            raw = lzma.decompress(data)
            altered = lzma.compress(raw[:-1]+bytes([raw[-1]^1]), preset=1)
        else:
            altered = data + b' '

        def read(path):
            return altered if path == target else original(path)

        with patch.object(Path, 'read_bytes', read):
            with patch.object(sys, 'argv', ['frontier.py', '--peak']):
                rejects(AssertionError, f.main, digest)
        print('PASS rejected', name)

    for flags, message in ((['--case', 'absent'], 'unknown case'),
                           (['--peak', '-j', '0'], 'worker count must be positive')):
        with patch.object(sys, 'argv', ['frontier.py', *flags]):
            rejects(SystemExit, f.main, message)
        print('PASS rejected', *flags)


def arithmetic_checks():
    # The tests below pass in-memory data to the arithmetic kernels directly.
    cfg, jobs, ref, _ = f.sources()
    f.compare.setup(cfg)
    names = sorted(jobs)
    shard = names.index(f.TIGHT) % len(f.RAW)
    assert shard == 4
    job, = f.load_jobs(shard, names, jobs, {f.TIGHT})
    base = f.compare.one(job)
    assert f.fmt(base) == ref[f.TIGHT] and max(base[1:3]) < 0

    for what, pair in (('negative multiplier', [49, -1]),
                       ('out-of-range row', [10**9, 1303])):
        changed = deepcopy(job)
        changed[4][1][0] = pair
        rejects(AssertionError, lambda: f.compare.first.check_local(changed))
        rejects(AssertionError, lambda: f.compare.second.replay(changed))
        print('PASS rejected by both kernels', what)

    # Drop a valid row. All remaining multipliers are legal. Test whether
    # they still yield a negative bound without looking up an expected row.
    changed = deepcopy(job)
    weights = changed[4][1]
    removed = max(weights, key=lambda p: p[1])
    weights.remove(removed)
    assert removed == [1214, 3292404241]
    print('operation', f.compare.second.catalog(job)[removed[0]])
    relaxed = f.compare.one(changed)
    assert min(relaxed[1:3]) > 0 and relaxed[5] == base[5]-1
    print('PASS omitted row', removed[0], 'multiplier', Fraction(removed[1], f.verify.S))
    print('upper bounds after omission', relaxed[1], relaxed[2])
    assert f.compare.one(job) == base
    print('PASS restored original negative bounds')


if __name__ == '__main__':
    file_checks()
    arithmetic_checks()
    print('PASS negative controls')
