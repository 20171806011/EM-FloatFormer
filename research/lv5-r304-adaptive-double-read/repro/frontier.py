"""Single entry point for R304 Supplements 79 through 90.

Use Python 3.10+ without -O. Default: recompute all arithmetic and
supporting checks. --peak, --case and --shard are explicitly partial.
No network, writes, or optimization packages are needed.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import io
import json
import lzma
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('enable assertions')

ROOT = Path(__file__).resolve().parent
BASE = ROOT/'s79'
sys.path[:0] = [str(BASE), str(ROOT/'s80')]
import compare
import parts
import stability
import verify


MASTER = '17525a8b54625fb618721ef6ade7c9a8837daca45dfa1c993c1f3435172b517d'
TABLE = '0cf8587609bb052ae2256595bafcc0d94982458153f96cbd99c13f40afe1dbb5'
SHARDS = 'e5e854e563a80e7275943a8a6a2a0fbf3252e714aa02c3771bbb519dd6d37251'
TIGHT = '2.8.3.3.0.0/1/0:1#0@8~TT'
SENSITIVE = '2.2.3.2.1.0/1/0:1#0@8~BT'
RAW = [
    '988b37f4152d05f4c2c2ddf50c87bdad480c7ecc20cdb584fa15f11f2ff9e074',
    '7b7e916e865feeafd07d627381807b7e460f3da772a94b9bd7d3f4b37534c2ee',
    '6b9d5fc6f9323bb24d2c7c8682cd2210ccab5c56d52e6727affd1ca28f72f1de',
    '6715f00424d2d0d85f68c1ec89cb00b74d3067527881bdd723a55d52bb02fda8',
    '320f154a3e1c56d2544159e3c052aea124829478f0859ba306244f01d5e49a8f',
    '8c9bc2c223a12c4313629d0c373b8b9f3f91bc80aadb9f23e1d59e60eec67a7b',
    '83b9f2c5ddeb51cb5009d8ff042318ec937899bf2d455796150c9d71d4689c01',
    '23820ceb68a9283f29be501cf4d9a56712cd8c15733f8658594a461c16141749',
]


def checked(data, digest):
    assert sha256(data).hexdigest() == digest, digest
    return data


def sources():
    cfg = json.loads(checked((BASE/'master.json').read_bytes(), MASTER))
    expected = json.loads(checked((BASE/'shards.json').read_bytes(), SHARDS))
    assert len(cfg['master']) == 2179 and all(type(x) == int for x in cfg['master'])
    tasks = list(verify.jobs(set(cfg['groups']), set(cfg['layout'])))
    jobs = {t[1]:t for t in tasks}
    assert len(tasks) == len(jobs) == 17782
    raw = checked(lzma.decompress((BASE/'bounds.txt.xz').read_bytes()), TABLE)
    keys = sorted(jobs)
    # The transcript is solely a comparison target. It is never used
    # to define a job, select a multiplier or compute a bound.
    ref = raw.decode('ascii').splitlines()
    assert [line.split(' ',1)[0] for line in ref] == keys
    assert len(expected) == len(RAW) == 8
    return cfg, jobs, dict(zip(keys,ref)), expected


def fmt(row):
    return ' '.join(map(str,row))


def pressure(row, cfg):
    _, p, s, _, _, _, mass = row
    e = stability.XI**28-1
    return max(p,s)+e*mass/(verify.S+cfg['master'][1702])


def auxiliary():
    import contextlib
    def script(rel):
        path = ROOT/rel
        env = {'__file__':str(path), '__name__':'__main__'}
        exec(compile(path.read_bytes(),str(path),'exec'), env)

    for name in ('s79/support.py','s79/visibility.py','s79/chains.py',
                 's79/legality.py',
                 's80/structure',
                 's78/verify.py','s81/verify.py','s82/check.py','s83/finite.py',
                 's84/precision.py','s85/selectors.py','s86/reuse.py','s87/cap.py',
                 's88/switches.py','s89-90/density.py'):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            if name == 's80/structure':
                stability.structure()  # includes s79/lemmas.py
            else:
                script(name)
        lines = buf.getvalue().strip().splitlines()
        assert lines and lines[-1].startswith('PASS'), name
        print(name, lines[-1], flush=True)


def load_jobs(i, keys, jobs, chosen):
    raw = lzma.decompress((BASE/('proof-%02d.json.xz'%i)).read_bytes())
    witness = json.loads(checked(raw, RAW[i]))
    assert sorted(witness) == keys[i::8]
    for name in keys[i::8]:
        if chosen and name not in chosen:
            continue
        task = list(jobs[name])
        task[4] = witness[name]
        yield task


def check(shards, chosen, workers):
    import contextlib
    cfg, jobs, ref, expected = sources()
    keys = sorted(jobs)
    if chosen:
        unknown = chosen.difference(keys)
        if unknown:
            raise SystemExit('unknown case '+', '.join(sorted(unknown)))
        shards = sorted({keys.index(name)%8 for name in chosen})
    if workers < 1:
        raise SystemExit('worker count must be positive')
    rows = []
    with contextlib.ExitStack() as stack:
        if workers == 1:
            compare.setup(cfg)
            def run(items):
                return map(compare.one, items)
        else:
            from multiprocessing import Pool
            pool = stack.enter_context(Pool(workers, initializer=compare.setup, initargs=(cfg,)))
            def run(items):
                return pool.imap(compare.one, items, chunksize=8)
        for i in shards:
            local = []
            tasks = list(load_jobs(i, keys, jobs, chosen))
            for task, row in zip(tasks, run(tasks), strict=True):
                name, p, s, n, _, count, mass = row
                assert task[1] == name and fmt(row) == ref[name], name
                assert n > 0 and max(p,s) < -Q(1,10**8)
                assert mass == sum(b for _,b in task[4][1]) >= 0
                assert pressure(row,cfg) < 1-stability.XI, name
                local.append(row)
                if chosen:
                    print('shard',i,'case',fmt(row))
                    print('stable upper in units of 1e-14',-((-pressure(row,cfg)*10**14)//1))
                elif len(local)%500 == 0:
                    print('shard',i,'checked',len(local),file=sys.stderr,flush=True)
            assert len(local) == len(tasks) > 0
            if not chosen:
                item = parts.summary(local)
                assert item == expected[i],i
                print('PASS shard',i,len(local),item['sha256'],flush=True)
            rows.extend(local)
            del local, tasks
    if chosen:
        assert {t[0] for t in rows} == chosen
        print('PARTIAL selected cases',len(rows),'of',len(keys))
        return
    if set(shards) != set(range(8)):
        print('PARTIAL selected shards',len(rows),'of',len(keys))
        return
    assert len(rows) == len(set(r[0] for r in rows)) == len(keys)
    actual = ''.join(fmt(r)+'\n' for r in sorted(rows)).encode('ascii')
    checked(actual,TABLE)
    best = max(rows, key=lambda r:max(r[1],r[2]))
    assert best[0] == TIGHT and max(best[1:3]) < -Q(654725,10**12)
    worst = max(rows,key=lambda r:pressure(r,cfg))
    assert pressure(worst,cfg) <= -Q(65470794,10**14)
    print('PASS arithmetic, both methods, all',len(rows),'keys')
    print('recomputed table',len(actual),TABLE)
    print('maximum',fmt(best))
    print('stable maximum in units of 1e-14',worst[0],-((-pressure(worst,cfg)*10**14)//1))
    print('states, probabilities, multipliers',*[sum(r[i] for r in rows) for i in (3,4,5)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--peak',action='store_true',help='two diagnostic cases only')
    mode.add_argument('--case',action='append',help='one key, repeat as needed')
    mode.add_argument('--shard',type=int,choices=range(8),action='append',
                      help='one shard, repeat as needed')
    mode.add_argument('--support',action='store_true',help='auxiliary checks only')
    parser.add_argument('-j','--jobs',type=int,default=1,help='worker processes')
    args = parser.parse_args()
    shards = sorted(set(args.shard or range(8)))
    selected = {TIGHT,SENSITIVE} if args.peak else set(args.case or [])
    if args.support:
        auxiliary()
        print('PARTIAL auxiliary checks only')
        return
    full = not selected and len(shards) == 8
    if full:
        auxiliary()
    check(shards,selected,args.jobs)
    if full:
        print('PASS complete numerical checks, Supplements 79-90')


if __name__ == '__main__':
    main()
