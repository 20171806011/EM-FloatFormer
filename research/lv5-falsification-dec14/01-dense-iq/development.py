#!/usr/bin/env python3
"""Frozen development only. No captured data, no old or new holdout reads."""
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import resource
import subprocess
import sys
import time

HARD = 2999984128
resource.setrlimit(resource.RLIMIT_AS, (HARD, HARD))
assert resource.getrlimit(resource.RLIMIT_AS) == (HARD, HARD)
ENV = dict(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1',
           MALLOC_ARENA_MAX='2', LC_ALL='C', PATH='/usr/bin:/bin')
os.environ.update(ENV)
import numpy as np

BASE = Path(__file__).resolve().parent
LOCK = b"LOCKED:7ac36bd43e15d534072647fdd92a0627e30ef36c33062a1930b8329e1a03f4ce\n"
N, P, D = 8192, 769, 128
def sha(data):
    return hashlib.sha256(data).hexdigest()

files = json.loads((BASE/'detector_lock.json').read_bytes())
for name, digest in files.items():
    if sha((BASE/name).read_bytes()) != digest:
        raise RuntimeError('source drift: '+name)

counts = {}
def add(key, n=1):
    counts[key] = counts.get(key, 0) + n


def worker(mode, code):
    p = subprocess.Popen([sys.executable, '-I', '-B', str(BASE/'sealed.py'), mode,
                          str(BASE/code), files[code]], cwd='/', env=ENV,
                         close_fds=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE)
    if p.stderr.readline() != LOCK:
        p.kill()
        p.wait()
        raise RuntimeError('isolation not established')
    add('worker_lock_bytes', len(LOCK))
    add('workers_'+mode)
    return p


def compile_one(mode, raw):
    p = worker(mode, 'synthetic_project.py')
    out, err = p.communicate(raw, timeout=25)
    if err or p.returncode != 0 or len(out) != {'main':593920, 'reference':1310720}[mode]:
        raise RuntimeError('compiler failed: '+mode+' '+str(p.returncode))
    add(mode+'_compiler_input_bytes', len(raw))
    add(mode+'_compiler_output_bytes', len(out))
    return out


def query(packet, refs, order, code):
    results = {}
    banks = {}
    child = worker('reader', code)
    try:
        child.stdin.write(packet)
        child.stdin.flush()
        add('reader_packet_bytes', len(packet))
        if child.stdout.readline() != b"READY\n":
            raise RuntimeError('not ready')
        add('ready_bytes', 6)
        for label in order:
            # A separate compiler gets only this reference *after* READY.
            bank = compile_one('reference', refs[label])
            banks[label] = sha(bank)
            child.stdin.write(bank)
            child.stdin.flush()
            line = child.stdout.readline()
            add('reader_bank_bytes', len(bank))
            add('reader_json_bytes', len(line))
            if code == 'dense_reader.py':
                add('dense_query_count')
            results[label] = (line, json.loads(line))
        child.stdin.close()
        if child.stdout.read() or child.wait(timeout=25) or child.stderr.read():
            raise RuntimeError('unexpected output or error')
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()
    if banks['A'] != banks['G']:
        raise RuntimeError('gauge bank drift')
    return results, banks


def raw_scores(x, ref):
    # All integer sums. Exact rational rank (including ties) and gates.
    i, q = (x.real*32).astype(np.int64), (x.imag*32).astype(np.int64)
    b = (ref/ref[0]).real.astype(np.int64)
    cs = np.r_[np.int64(0), np.cumsum(i*i+q*q)]
    e = cs[P:]-cs[:-P]
    ii = np.correlate(i, b, mode='valid')
    qq = np.correlate(q, b, mode='valid')
    pairs = [(Fraction(int(ii[t])**2 + int(qq[t])**2, int(e[t])*P), int(t))
             for t in np.flatnonzero((e > 0) & (4*e >= e.max()))]
    pairs.sort(reverse=True)
    peak, win = pairs[0]
    runner = pairs[1][0] if len(pairs) > 1 else Fraction(0)
    add('raw_lag_inspections', len(e))
    return peak, peak-runner, win, len(pairs)


def make(seed, lo, hi):
    rng = np.random.Generator(np.random.PCG64(seed))
    bits = lambda n: 2*rng.integers(0, 2, size=n)-1
    a, b, c = (bits(D) for _ in range(3))
    refs0 = {'A':a, 'G':2j*a, 'B':b, 'C':c}
    refs = {k:np.resize(v, P).astype('<c8') for k,v in refs0.items()}
    worst = max(abs(int(f@np.roll(g,h))) for f in (a,b,c) for g in (a,b,c)
                for h in range(D) if f is not g or h)
    noise_i, noise_q = bits(N), bits(N)
    pages = []
    for first, second in (('A','B'), ('B','A')):
        truth = {first:lo, second:hi}
        truth['G'] = truth['A']
        x = (noise_i+1j*noise_q)/32
        for k in (first, second):
            j = slice(truth[k], truth[k]+P)
            x[j] = refs[k]*(1.+noise_i[j]/32) + 1j*noise_q[j]/32
        pages.append((x.astype('<c8'),truth))
    p, q = (z[0] for z in pages)
    assert np.array_equal(p.real**2+p.imag**2, q.real**2+q.imag**2)
    return refs, pages, worst


def main():
    rows, twin_checks, origins = [], [], []
    t0, c0 = time.monotonic(), time.process_time()
    # Includes legal shift zero, start-of-page, end-of-page, and fractional edges.
    for case in [(2126101,0,5056), (2126102,705,7423), (2126103,1571,5042)]:
        refs, pages, worst = make(*case)
        wires = {k:v.tobytes() for k,v in refs.items()}
        primary = []
        for x, truth in pages:
            raw = {k:raw_scores(x,v) for k,v in refs.items()}
            origins.append(sha(x.tobytes()))
            raw_ok = worst <= 64 and raw['C'][0] < Fraction(3,4) and all(
                raw[k][0] >= Fraction(3,4) and raw[k][1] >= Fraction(1,8) and
                raw[k][2] == truth[k] for k in 'AGB')
            if not raw_ok:
                raise RuntimeError('raw visibility blocked; do not tune or retry seeds')
            packet = compile_one('main', x.tobytes())
            chunks = [packet[r*5120:(r+1)*5120] for r in range(64)]
            row = dict(raw_positive_peak_min=min(float(raw[k][0]) for k in 'AGB'),
                       raw_gap_min=min(float(raw[k][1]) for k in 'AGB'),
                       raw_eligible_min=min(v[3] for v in raw.values()),
                       raw_eligible_max=max(v[3] for v in raw.values()),
                       raw_negative_peak=float(raw['C'][0]), raw_ok=bool(raw_ok),
                       worst_cyclic_dot=worst,
                       max_repeated_rows=max(chunks.count(c) for c in chunks))
            bank_digests = []
            for tag, code in [('legacy','content_decoder.py'),('dense','dense_reader.py')]:
                forward, banks = query(packet, wires, 'AGBC', code)
                reverse, banks2 = query(packet, wires, 'CBGA', code)
                bank_digests.extend([banks,banks2])
                ok = all(forward[k][0] == reverse[k][0] for k in forward)
                ans = {k:z[1] for k,z in forward.items()}
                positive = [ans[k] for k in 'AGB' if ans[k]['status']=='ANSWERED']
                err, measured, cover = [], [], []
                for k in 'AGB':
                    r = ans[k]
                    if r['status'] == 'ANSWERED':
                        s = truth[k]
                        err.append([r['sample'][0]-s,r['sample'][1]-s-P])
                        cover.append(r['grid']==[128*(s//128),128*((s+P+127)//128)])
                        if 'measured_stop' in r:
                            measured.append(r['measured_stop']-s-P)
                row[tag] = dict(answered_positive=len(positive), abstain_C=ans['C']['status']=='UNKNOWN',
                                reason_C=ans['C'].get('reason'),
                                reasons_positive=sorted(r.get('reason','OK') for k,r in ans.items() if k!='C'),
                                gauge_equal=forward['A'][0]==forward['G'][0], order_equal=ok,
                                signed_errors=sorted(err), both_exact=err.count([0,0]),
                                within64=sum(max(map(abs,p))<=64 for p in err),
                                grid_cover=sum(cover), exploratory_stop_errors=sorted(measured))
                if positive:
                    row[tag].update(score_max=max(a['score'] for a in positive),
                                    min_event_gap=min(a['event_gap'] for a in positive),
                                    min_shift_gap=min(a['shift_gap'] for a in positive))
                if tag == 'dense':
                    primary.append(ans)
                    row['match'] = (err.count([0,0])==3 and sum(cover)==3 and ok and
                                    ans['C']['status']=='UNKNOWN' and forward['A'][0]==forward['G'][0])
            if not all(d==bank_digests[0] for d in bank_digests):
                raise RuntimeError('compiler bank mismatch')
            rows.append(row)
        twin_checks.append(all(primary[0][k].get('sample')!=primary[1][k].get('sample')
                               and primary[0][k].get('sample')==primary[1][j].get('sample')
                               for k,j in [('A','B'),('B','A')]))
    children=resource.getrusage(resource.RUSAGE_CHILDREN)
    report = dict(status='PASS_DEVELOPMENT_PROXY' if all(twin_checks) and all(r['match'] for r in rows)
                  else 'FAIL_DEVELOPMENT_PROXY', real_G2_used=False, actual_receiver_used=False,
                  dev_origins=sorted(set(origins)), page_rows=rows, twin_swap=twin_checks, wall_s=time.monotonic()-t0,
                  parent_compute_s=time.process_time()-c0, children_cpu_s=children.ru_utime+children.ru_stime,
                  max_finished_child_rss_linux_KiB=children.ru_maxrss,
                  parent_rss_linux_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  per_process_address_hard_B=HARD, resources=counts, numpy=np.__version__,
                  python=sys.version.split()[0], lock_sha256=sha((BASE/'detector_lock.json').read_bytes()))
    print(json.dumps(report,sort_keys=True,indent=2))
    return 0 if report['status'].startswith('PASS') else 1


if __name__ == '__main__':
    raise SystemExit(main())
