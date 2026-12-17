#!/usr/bin/env python3
"""External-host A/B event adapter and cumulative energy receipt checker."""
import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
import gc
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import time

PIN = "42535e6823a3a6412213801c7b4fc1c9726b4ea5"
FILES = {
    "benchmark.py": "8fe93d48a6d7156d695918891a92a3eb46b6b4f9d35a7ba5625b6957f097ea01",
    "source/contracts.py": "53170d118675e76313f3cb51d0953567257058221f2f45c82e046b5fcb10465b",
}
WIRE = "274652fb6623be911937ed5f466c28bd0145d8d3657d49f3bbbc0f3e66c5f933"
PROBES = "517d12a1712c36f6d1164d4aa775198c13fb3f5bd0c0dcabd5ef1de3b275ff86"
A, B = "native34", "compact34"
UNIT = {"J": F(1), "mJ": F(1, 1000), "uJ": F(1, 1000000), "Wh": F(3600)}
LIMITS = ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS")
LOCK, EVENTS, COUNTER = ("emff.q19."+x+".v1" for x in ("meter-lock", "meter-events", "cumulative-counter"))


def need(test, reason):
    if not test:
        raise ValueError(reason)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def digest(obj):
    return sha(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode())


def exact(x):
    need(type(x) in (str, int), "expected exact decimal string or integer")
    return F(x)


def nonnegint(x):
    return type(x) is int and x >= 0


def schedule(k):
    return [("prepare", None), ("idle", None)] + [
        (arm, i) for i in range(k) for arm in ((A, B) if i % 2 == 0 else (B, A))
    ] + [("idle", None), ("prepare", None)]


def check_lock(p):
    need(p["schema"] == LOCK and p["upstream_commit"] == PIN, "lock/source pin")
    need(p["q"] in (1, 2, 4, 8, 32) and type(p["q"]) is int, "unsupported query prefix")
    keys = ("pairs", "repeats", "slot_ns", "guard_ns", "start_late_ns", "max_gap_ns")
    need(all(nonnegint(p[k]) for k in keys), "lock integer values")
    need(p["pairs"] >= 2 and p["pairs"] % 2 == 0 and p["repeats"] >= 1, "paired order or workload count")
    g = p["max_gap_ns"]
    need(g > 0 and p["slot_ns"] >= 4*g and p["guard_ns"] >= 2*g, "short slot or guard")
    need(p["start_late_ns"] <= g, "clock-lateness allowance too large")
    need(p["counter_unit"] in UNIT, "counter unit")
    need(p["scope"] in ("cpu_package", "system_wall"), "meter scope")
    need(bool(p["meter_id"]) and bool(p["trial_id"]) and bool(p["clock_id"]), "identity missing")
    need(exact(p["max_power_w"]) > 0 and exact(p["counter_error"]) >= 0, "counter bounds")


def check_files(root):
    need(all(sha((root/f).read_bytes()) == h for f,h in FILES.items()), "pinned benchmark or native hash mismatch")


def clock_id():
    # Boot and time namespace both matter; wall-clock UTC is not used.
    return "LINUX_CLOCK_MONOTONIC/" + Path("/proc/sys/kernel/random/boot_id").read_text().strip() + "/" + os.readlink("/proc/self/ns/time")


def run(p, root):
    """Use only on the external host. Does not touch or sample a meter."""
    check_lock(p)
    need(p["clock_id"] == clock_id(), "run host clock/boot mismatch")
    need(len(os.sched_getaffinity(0)) == 1 and all(os.getenv(k) == "1" for k in LIMITS),
         "pin one logical CPU and the four software thread limits before importing NumPy")
    check_files(root)
    loader = importlib.util.spec_from_file_location("emff_pinned_bench", root/"benchmark.py")
    bench = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(bench)
    need(Path(bench.native.__file__).resolve() == (root/"source/contracts.py").resolve(), "wrong imported operator")
    np = bench.np
    raw, queries = bench.fixture()
    inputs = lambda r,q: (sha(b"".join(r)), sha(np.array(q, dtype="<c16").tobytes()))
    need(bench.N == 64 and inputs(raw,queries) == (WIRE,PROBES), "fixture/probe digest")
    q = queries[:p["q"]]
    kernels = {A: bench.native.apply_diagonal_operator, B: bench.compact}
    # Selected immutable tasks are verified outside all meter windows.
    for packet in raw:
        for probe in q:
            old, new = (kernels[x](packet,probe) for x in (A,B))
            need(tuple(old) == tuple(new) == bench.KEYS and
                 all(bench.exact(old[k],new[k]) for k in bench.KEYS), "cross-arm oracle disagreement")
    del old,new
    expected = bench.workload(kernels[A], raw, q)
    need(bench.workload(kernels[B],raw,q) == expected, "warm output mismatch")
    now = lambda: time.clock_gettime_ns(time.CLOCK_MONOTONIC)
    def delay(t):
        while (remaining := t-now())>0:
            time.sleep(remaining/1e9)
    first = now()+p["guard_ns"]+p["max_gap_ns"]
    events = []
    gc_was_on = gc.isenabled()
    gc.disable()
    try:
        for j,(arm,pair) in enumerate(schedule(p["pairs"])):
            start = first+j*(p["slot_ns"]+p["guard_ns"])
            stop = start+p["slot_ns"]
            delay(start)
            begin = now()
            need(start <= begin <= start+p["start_late_ns"], "missed locked slot start")
            if arm in kernels:
                got = [bench.workload(kernels[arm], raw, q) for _ in range(p["repeats"])]
                end, answers = now(), p["repeats"]*64*p["q"]
            elif arm == "prepare":
                fixture_copy = bench.fixture()
                end, answers = now(), 0
            else:
                end, answers = begin, 0
            need(end <= stop, "locked slot overflow (whole schedule rejected)")
            delay(stop)
            # No in-window checksum validation or disk IO for either arm.
            if arm in kernels:
                need(got == [expected]*p["repeats"], "post-slot checksum mismatch")
                del got
            elif arm == "prepare":
                need(inputs(*fixture_copy) == (WIRE,PROBES), "preparation digest drift")
                del fixture_copy
            events.append(dict(index=j, arm=arm, pair=pair, slot_start_ns=start, slot_end_ns=stop,
                               work_start_ns=begin, work_end_ns=end, answers=answers,
                               completed_ok=True))
            need(now() <= stop+p["guard_ns"], "post-slot checks consumed the isolation guard")
    finally:
        if gc_was_on:
            gc.enable()
    return dict(schema=EVENTS, kind="external_events", lock_sha256=digest(p), clock_id=p["clock_id"],
                fixture_wire_sha256=WIRE, fixture_probes_sha256=PROBES,
                threads={k:os.getenv(k) for k in LIMITS}, affinity=sorted(os.sched_getaffinity(0)),
                python=sys.version, numpy=np.__version__, events=events)


def ingest(p, ledger, meter):
    check_lock(p)
    need(ledger["schema"] == EVENTS and meter["schema"] == COUNTER, "unsupported receipt schema")
    need(ledger["lock_sha256"] == meter["lock_sha256"] == digest(p), "wrong or altered lock digest")
    need(ledger["clock_id"] == meter["clock_id"] == p["clock_id"], "different clock or boot")
    need(ledger["kind"] in ("simulation", "external_events"), "unknown event origin")
    synthetic = ledger["kind"] == "simulation"
    need(meter["kind"] == ("simulation" if synthetic else "external_counter"), "synthetic/physical mismatch")
    need(ledger["fixture_wire_sha256"] == WIRE and ledger["fixture_probes_sha256"] == PROBES, "wrong fixture")
    need(meter["meter_id"] == p["meter_id"] and meter["scope"] == p["scope"], "meter identity/scope mismatch")
    need(meter["unit"] == p["counter_unit"] and meter["unit"] in UNIT, "wrong cumulative energy unit")
    need(meter["unwrapped_no_reset"] is True, "unproven counter reset/wrap status")
    unit = UNIT[meter["unit"]]
    eta, limit = exact(p["counter_error"])*unit, exact(p["max_power_w"])
    gap = p["max_gap_ns"]
    early,late,val = [],[],[]
    for i,row in enumerate(meter["samples"]):
        l,h = row["lo_ns"],row["hi_ns"]
        v = exact(row["value"])*unit
        need(row["sequence"] == i and type(row["sequence"]) is int, "counter sample omitted or reordered")
        need(nonnegint(l) and nonnegint(h) and l <= h and h-l <= gap and v >= 0, "bad sample interval")
        if early:
            need(l>late[-1] and h-early[-1]<=gap, "counter gap too large or clock brackets overlap")
            need(v>=val[-1], "counter decrease: wrap/reset or corruption")
            need(v-val[-1]<=limit*F(h-early[-1],10**9)+2*eta, "counter jump exceeds locked power bound")
        early.append(l); late.append(h); val.append(v)
    need(len(val)>=2, "missing cumulative samples")

    def brackets(t):
        a=bisect_right(late,t)-1
        b=bisect_left(early,t)
        need(a>=0 and b<len(val) and t-early[a]<=gap and late[b]-t<=gap, "missing close boundary bracket")
        return a,b

    def interval(t,u):
        t0,t1=brackets(t)
        u0,u1=brackets(u)
        l = max(F(0),val[u0]-val[t1]-2*eta)
        h = min(val[u1]-val[t0]+2*eta,limit*F(u-t,10**9))
        need(l<=h, "counter inconsistent with boundary and power/error bounds")
        return l,h

    answer_count=p["repeats"]*64*p["q"]
    bound_rows, by_pair, stop = [], {}, None
    sch=schedule(p["pairs"])
    events=ledger["events"]
    need(len(events)==len(sch), "missing or extra slot")
    for j,(event,(arm,pair)) in enumerate(zip(events,sch)):
        s,e,l,h=(event[x] for x in ("slot_start_ns","slot_end_ns","work_start_ns","work_end_ns"))
        need((event["index"],event["arm"],event["pair"])==(j,arm,pair) and event["completed_ok"] is True,
             "slot or completion mismatch")
        need(all(map(nonnegint,(s,e,l,h))) and s<=l<=s+p["start_late_ns"] and l<=h<=e
             and e-s==p["slot_ns"], "invalid measured/locked slot boundaries")
        need((h==l) if arm=="idle" else (h>l), "missing active operation interval")
        need(stop is None or s==stop+p["guard_ns"], "wrong slot separation or order")
        need(nonnegint(event["answers"]) and event["answers"]==(answer_count if arm in (A,B) else 0),
             "unequal/missing work")
        both={"slot":interval(s,e)}
        if arm!="idle":
            both["active"]=interval(l,h)
        if arm in (A,B):
            by_pair.setdefault(pair,{})[arm]=both
        bound_rows.append(dict(index=j, arm=arm, joules={k:list(map(str,v)) for k,v in both.items()}))
        stop=e
    paired=[]
    for i,d in sorted(by_pair.items()):
        result={}
        for k in ("slot","active"):
            n,c=d[A][k],d[B][k]
            result[k]=list(map(str,(c[0]-n[1],c[1]-n[0])))
        paired.append(dict(pair=i, compact_minus_native_joules=result, equal_answers=answer_count))
    return dict(status="SIMULATION_ONLY" if synthetic else "EXTERNAL_RECEIPT_REQUIRES_ATTESTATION",
                scope=p["scope"], block_energy_intervals=bound_rows, paired_bounds=paired,
                idle_subtracted=False, population_inference=False)


def main():
    args=argparse.ArgumentParser(description=__doc__)
    sub=args.add_subparsers(dest="cmd",required=True)
    sub.add_parser("clock-id")
    f=sub.add_parser("pin-check")
    f.add_argument("source",type=Path)
    q=sub.add_parser("run-external")
    q.add_argument("lock",type=Path)
    q.add_argument("source",type=Path)
    m=sub.add_parser("ingest")
    for k in ("lock","events","counter"):
        m.add_argument(k,type=Path)
    p=sub.add_parser("plan")
    for k in ("q","pairs","repeats","slot_ns","guard_ns","start_late_ns","max_gap_ns"):
        p.add_argument("--"+k.replace("_","-"),required=True,type=int)
    for k in ("counter_unit","scope","max_power_w","counter_error","trial_id","clock_id","meter_id"):
        p.add_argument("--"+k.replace("_","-"),required=True)
    a=args.parse_args()
    read=lambda p:json.loads(p.read_text())
    try:
        if a.cmd=="clock-id": print(clock_id());return
        if a.cmd=="pin-check": check_files(a.source);print("pinned source hashes match");return
        if a.cmd=="plan":
            out={k:v for k,v in vars(a).items() if k!="cmd"}
            out.update(schema=LOCK,upstream_commit=PIN)
            check_lock(out)
        elif a.cmd=="run-external":
            out=run(read(a.lock),a.source)
        else:
            out=ingest(read(a.lock),read(a.events),read(a.counter))
        print(json.dumps(out,sort_keys=True,indent=2))
    except (ValueError,KeyError,OSError,ZeroDivisionError,TypeError) as e:
        print("REJECTED: "+str(e),file=sys.stderr)
        return 2


if __name__=="__main__":
    sys.exit(main())
