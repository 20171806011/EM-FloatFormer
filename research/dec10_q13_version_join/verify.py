#!/usr/bin/env python3
"""Exact joins over typed physical reference fragments, no extra packages."""
from functools import lru_cache
from itertools import combinations, permutations, product
import json

BASE=(0,0,0)
OUT_FIELDS=("left", "right", "relative", "untouched")


def truth(history):
    # Independent unbounded definition: collect all authentic evidence first.
    left, right = {}, {}
    for r in history:
        if r is None:
            continue
        epoch, side, bit = r
        bank=(left,right)[side]
        assert epoch not in bank or bank[epoch] == bit
        bank[epoch]=bit
    complete=left.keys() & right.keys()
    if not complete:
        return BASE
    m=max(complete)
    return (m,left[m],right[m])


def facts(snapshot,u=1):
    _, a, b=snapshot
    return a,b,a^b,u


def diff(old,new):
    return tuple((key,b) for key,a,b in zip(OUT_FIELDS,facts(old),facts(new)) if a!=b)


def replayable_push(snapshot, waiting, receipt):
    if receipt is None:
        return snapshot,waiting
    e,s,b=receipt
    if e <= snapshot[0]:
        return snapshot,waiting
    prior=waiting.get(e)
    if prior is None:
        waiting[e]=(s,b)
        return snapshot, waiting
    side,bit=prior
    if side==s:
        assert bit==b
        return snapshot,waiting
    return (e,bit,b) if s else (e,b,bit),{k:v for k,v in waiting.items() if k>e}


def single_push(snapshot, waiting, receipt):
    if receipt is None:
        return snapshot,waiting
    e,s,b=receipt
    if e <= snapshot[0]:
        return snapshot,waiting
    prior=waiting.get(e)
    if prior is None:
        waiting[e]=b
        return snapshot,waiting
    # The legal one-shot contract rules out two packets of the same side.
    return (e,prior,b) if s else (e,b,prior),{k:v for k,v in waiting.items() if k>e}


def legal_after(h,r,once):
    e,s,b=r
    prev=[v for v in h if v is not None and v[:2]==(e,s)]
    return not prev or (not once and prev[0][2]==b)


def run(h,once):
    got, waiting=BASE,{}
    prev=[]
    changed=0
    for r in h:
        before=got
        if r is not None:
            assert legal_after(prev,r,once)
        got,waiting=(single_push if once else replayable_push)(got,waiting,r)
        expected=truth(prev+[r])
        assert expected == got
        delta=diff(before,got)
        old=dict(zip(OUT_FIELDS,facts(before)))
        old.update(delta)
        assert old==dict(zip(OUT_FIELDS,facts(expected)))
        assert all(k!="untouched" for k,_ in delta)
        changed += len(delta)
        prev.append(r)
    return got, tuple(sorted(waiting.items())), changed


def all_legal(w,once):
    # Data varies only across source truth assignments, not between two valid
    # copies of a receipt for the same side and epoch.
    for ar in product((0,1),repeat=2*w):
        full=tuple((e,s,ar[2*(e-1)+s]) for e in range(1,w+1) for s in (0,1))
        yield from permutations(full)
        if not once and w<=2:
            # All insertion positions of one duplicate, including an old
            # receipt delivered again after a newer version has committed.
            for perm in permutations(full):
                for r in full:
                    i=perm.index(r)
                    for k in range(i+1, len(perm)+1):
                        yield perm[:k]+(r,)+perm[k:]


def state_prefixes(w,once):
    slot_menu=(None,(0,0),(0,1)) if once else (None,(0,0),(0,1),(1,0),(1,1))
    for m in range(w+1):
        for values in (((0,0),) if m==0 else tuple(product((0,1),repeat=2))):
            for slots in product(slot_menu,repeat=w-m):
                prefix=() if not m else ((m,0,values[0]),(m,1,values[1]))
                prefix+=tuple((i,s[0],s[1]) for i,s in enumerate(slots,start=m+1) if s is not None)
                # Align all public times before applying a common future test.
                yield prefix+(None,)*(w+2-len(prefix)),(m,values[0],values[1])


def all_pair_separation(w,once):
    reps=tuple(h for h,_ in state_prefixes(w,once))
    emitted={}
    menu=tuple(product(range(1,w+1),(0,1),(0,1)))
    for h in reps:
        emitted[h]=(truth(h), {r:truth(h+(r,)) for r in menu if legal_after(h,r,once)})
    good=delayed=0
    for a,b in combinations(reps,2):
        p,ar=emitted[a]
        q,br=emitted[b]
        if p!=q:
            good+=1
        elif any(ar[z]!=br[z] for z in ar.keys() & br.keys()):
            delayed+=1
        else:
            raise AssertionError((w,once,a,b))
    return {"already_different_reports":good,"common_legal_receipt_separates":delayed}


def missing_mask(history,version):
    m,_,_=truth(history)
    if version<=m:
        return ()
    arrived={r[1] for r in history if r is not None and r[0]==version}
    return tuple(s for s in (0,1) if s not in arrived)


def check_missing_query(w):
    # Even under at-most-once transport all *oriented* profiles are reachable.
    # An audit reveals a different orientation; value-only differences still
    # have a common legal new packet, with no duplicate needed on either side.
    reps=tuple(h for h,_ in state_prefixes(w,False))
    rows=[]
    menu=tuple(product(range(1,w+1),(0,1),(0,1)))
    for h in reps:
        cur=truth(h)
        masks=tuple(missing_mask(h,i) for i in range(1,w+1))
        replies={r:truth(h+(r,)) for r in menu if legal_after(h,r,True)}
        rows.append((cur,masks,replies))
    past=missing=next_packet=0
    for (cur,a,v),(cur2,b,t) in combinations(rows,2):
        if cur!=cur2:
            past+=1
        elif a!=b:
            missing+=1
        elif any(v[r]!=t[r] for r in v.keys() & t.keys()):
            next_packet+=1
        else:
            raise AssertionError((cur,a,b))
    assert past+missing+next_packet==len(rows)*(len(rows)-1)//2
    return {"reachable_states":len(rows),"current_snapshot_query_separates":past,
            "missing_side_query_separates":missing,"new_legal_packet_separates":next_packet}


def named_counterexamples():
    h=((1,0,0),(2,0,1),(1,1,0))
    got,_,_=run(h,True)
    assert got==(1,0,0)
    newest_left=max((c for c in h if c[1]==0),key=lambda c:c[0])
    newest_right=max((c for c in h if c[1]==1),key=lambda c:c[0])
    assert newest_left[0] != newest_right[0]
    naive_parity=newest_left[2]^newest_right[2]
    assert naive_parity!=facts(got)[2]
    a=((1,0,0),(1,1,0),(2,0,1),(2,1,0))
    b=((2,0,0),(2,1,0),(1,0,1),(1,1,0))
    assert tuple(z[1:] for z in a)==tuple(z[1:] for z in b)
    assert truth(a)==(2,1,0) and truth(b)==(2,0,0)
    assert diff((1,0,0),(2,1,1))==(("left",1),("right",1))
    assert diff((1,0,0),(2,0,0))==()
    return {"latest_per_side_would_report_parity":naive_parity,
            "most_recent_complete_correct":list(got),
            "no_stamp_identical_payload_stream":[tuple(z[1:]) for z in a],
            "true_final_a":list(truth(a)),"true_final_b":list(truth(b)),
            "both_parent_bits_flip_but_xor_not_written":list(diff((1,0,0),(2,1,1)))}


def main():
    all_results={}
    for once in (False,True):
        out={}
        mode="no_retransmission" if once else "consistent_duplicates"
        q=3 if once else 5
        for w in range(1,5):
            profiles=set()
            for h,current in state_prefixes(w,once):
                v,p,_=run(h,once)
                assert v==current
                profiles.add((v,p))
            expected=(3**(w+1)-2) if once else (2*5**w-1)
            assert len(profiles)==expected
            assert expected==q**w+4*sum(q**(w-m) for m in range(1,w+1))
            o={"reachable_abstract_states":len(profiles),
               "fixed_width_min_bits":(expected-1).bit_length()}
            if w<=3:
                o.update(all_pair_separation(w,once))
                count=steps=0
                for h in all_legal(w,once):
                    run(h,once)
                    count+=1
                    steps+=len(h)
                o["delivery_schedules"]=count
                o["checked_prefix_transitions"]=steps
            out[str(w)]=o
        all_results[mode]=out
    all_results["one_shot_when_missing_side_is_also_queried"] = {
        str(w):check_missing_query(w) for w in (1,2,3)}
    all_results["negative_and_selective_controls"]=named_counterexamples()
    print(json.dumps(all_results,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
