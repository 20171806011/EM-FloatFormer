"""Exact artificial clocks/counters only; never calls the external runner."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path

import meter_ready as m

S = 10**9


def build(unit="J", clock_radius_ns=0, uncertainty_j=F(0)):
    lock=dict(schema=m.LOCK,upstream_commit=m.PIN,q=8,pairs=2,repeats=2,
              slot_ns=4*S,guard_ns=2*S,start_late_ns=S,max_gap_ns=S,
              counter_unit=unit,scope="cpu_package",trial_id="ARTIFICIAL-ONLY",
              clock_id="simulated-monotonic",meter_id="SIMULATED-COUNTER",
              max_power_w="15",counter_error=str(uncertainty_j/m.UNIT[unit]))
    extra = {m.A:3,m.B:2,"prepare":1,"idle":0}
    lengths = {m.A:2*S,m.B:3*S//2,"prepare":S,"idle":0}
    es=[]
    for i,(arm,pair) in enumerate(m.schedule(lock["pairs"])):
        l=(2+6*i)*S
        active=l+S//4
        es.append(dict(index=i,arm=arm,pair=pair,slot_start_ns=l,slot_end_ns=l+4*S,
                       work_start_ns=active,work_end_ns=active+lengths[arm],
                       answers=(1024 if arm in (m.A,m.B) else 0),completed_ok=True))
    def truth(t):
        return F(t,S)+sum(F(extra[x["arm"]]*max(0,min(t,x["work_end_ns"])-x["work_start_ns"]),S)
                         for x in es)
    times=range(S,es[-1]["slot_end_ns"]+S+1,S//4)
    samples=[dict(sequence=i,lo_ns=t-clock_radius_ns,hi_ns=t+clock_radius_ns,
                  value=str(truth(t)/m.UNIT[unit])) for i,t in enumerate(times)]
    stamp=m.digest(lock)
    ev=dict(schema=m.EVENTS,kind="simulation",clock_id=lock["clock_id"],lock_sha256=stamp,
            fixture_wire_sha256=m.WIRE,fixture_probes_sha256=m.PROBES,events=es)
    ct=dict(schema=m.COUNTER,kind="simulation",clock_id=lock["clock_id"],lock_sha256=stamp,
            scope=lock["scope"],meter_id=lock["meter_id"],unit=unit,unwrapped_no_reset=True,samples=samples)
    return lock,ev,ct


def reset_seq(rows):
    for n,s in enumerate(rows): s["sequence"]=n
    return rows


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--emit",type=Path,help="optional directory of three plainly synthetic sample receipts")
    a=ap.parse_args()
    v=build()
    out=m.ingest(*v)
    assert out["status"]=="SIMULATION_ONLY"
    expected = {m.A:("10","8"), m.B:("7","9/2"), "prepare":("5","2"), "idle":("4",None)}
    for r in out["block_energy_intervals"]:
        slot,active=expected[r["arm"]]
        assert r["joules"]["slot"]==[slot,slot]
        assert r["joules"].get("active") == (None if active is None else [active,active])
    for r in out["paired_bounds"]:
        assert r["equal_answers"]==1024
        assert r["compact_minus_native_joules"]=={"active":["-7/2","-7/2"],"slot":["-3","-3"]}
    for u in m.UNIT:
        assert m.ingest(*build(u))==out
    loose=m.ingest(*build("uJ",1_000_000,F(1,500)))
    assert all(F(b["joules"][k][0])<=F(e[0])<=F(b["joules"][k][1])
               for b,r in zip(loose["block_energy_intervals"],out["block_energy_intervals"])
               for k,e in r["joules"].items())
    assert loose["paired_bounds"]!=out["paired_bounds"]

    def refuse(expected,edit):
        p,l,c=deepcopy(v)
        edit(p,l,c)
        try:
            m.ingest(p,l,c)
        except ValueError as e:
            assert expected in str(e), (expected,e)
            return str(e)
        raise AssertionError("invalid synthetic receipt accepted")
    re=[]
    re.append(refuse("unit",lambda p,l,c:c.update(unit="W")))
    re.append(refuse("clock",lambda p,l,c:c.update(clock_id="UTC-or-different-boot")))
    re.append(refuse("identity",lambda p,l,c:c.update(scope="system_wall")))
    re.append(refuse("wrap status",lambda p,l,c:c.update(unwrapped_no_reset=False)))
    re.append(refuse("omitted",lambda p,l,c:c["samples"].pop(10)))
    re.append(refuse("gap too large",lambda p,l,c: c.update(samples=reset_seq(c["samples"][:10]+c["samples"][15:]))))
    re.append(refuse("boundary bracket",lambda p,l,c:c.update(samples=reset_seq(c["samples"][5:]))))
    re.append(refuse("overlap",lambda p,l,c:c["samples"][4].update(lo_ns=c["samples"][3]["hi_ns"])))
    re.append(refuse("decrease",lambda p,l,c:c["samples"][10].update(value="0")))
    re.append(refuse("power bound",lambda p,l,c:c["samples"][10].update(value="3000000")))
    re.append(refuse("wrong fixture",lambda p,l,c:l.update(fixture_wire_sha256="wrong")))
    re.append(refuse("unequal",lambda p,l,c:l["events"][2].update(answers=1023)))
    re.append(refuse("missing or extra slot",lambda p,l,c:l["events"].pop(0)))
    re.append(refuse("slot or completion",lambda p,l,c:l["events"][2].update(arm=m.B)))
    re.append(refuse("slot boundaries",lambda p,l,c:l["events"][2].update(
        work_end_ns=l["events"][2]["slot_end_ns"]+1)))
    re.append(refuse("altered lock",lambda p,l,c:p.update(repeats=3)))
    re.append(refuse("physical mismatch",lambda p,l,c:c.update(kind="external_counter")))
    if a.emit:
        a.emit.mkdir(parents=True,exist_ok=True)
        for name,data in zip(("lock","events","counter"),v):
            (a.emit/(name+".simulation.json")).write_text(json.dumps(data,sort_keys=True,indent=2)+"\n")
    print("SIMULATION ONLY: synthetic counters with artificial piecewise rates; no host energy experiment.")
    print("All four cumulative units give identical exact Joule intervals and equal A/B answer counts.")
    print("Fixed slots: idle and preparation separate; paired AB/BA and distinct active markers.")
    print("Uncertain sample times and cumulative errors widen intervals, still enclose exact fixture truth.")
    print(f"Rejected {len(re)} malformed or misbound synthetic receipts: "+"; ".join(re)+".")
    print("No hardware access, workload timing, or host power measurement was performed.")


if __name__=="__main__":
    main()
