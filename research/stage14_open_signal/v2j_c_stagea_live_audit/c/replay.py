"""Strict replay of an untrusted local C journal. Not a launch or hardware verdict.
Reject old E3 journals: missing observations must not be silently inferred.
"""
from hashlib import sha256
import json
import os
from stat import S_ISREG

from b.oracle import verify_native
from .contract import (SCHEMA, ORIGIN, G2, PAGES, MODES, need, plan_check, canonical, same, digest,
                       check_refs, check_parity, check_twins, check_gradient)


def _files(p):
    n=f"{p:02}"
    return [f"begin_{n}",f"p{n}_parity",f"p{n}_paired",f"p{n}_before_W",f"p{n}_after_W",f"page_{n}"]


def _identity(st):
    return (st.st_dev,st.st_ino,st.st_size,st.st_nlink,st.st_mtime_ns,st.st_ctime_ns)


def _read(path):
    # Intended for an independently sealed private directory; never rely on a
    # check-then-open path, including for the journal directory itself.
    flags=os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW|os.O_CLOEXEC
    fd=os.open(path,flags)
    try:
        first=_identity(os.fstat(fd))
        res=_read_dir(fd)
        need(first==_identity(os.fstat(fd))==_identity(os.stat(path,follow_symlinks=False)),
             "directory changed")
        return res
    finally:
        os.close(fd)


def _read_dir(fd):
    allowed={"platform","native_mapping","frozen","c_binding","optional_omitted","observed_not_settled"}
    for p in PAGES:
        allowed.update(_files(p))
    names=set(os.listdir(fd))
    need("events.ndjson" in names and names <= {"events.ndjson"} | {k+".json" for k in allowed},
         "incomplete/unknown journal")
    def raw(name):
        need(name in names,"unlisted receipt")
        flags=os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC|os.O_NONBLOCK
        with os.fdopen(os.open(name,flags,dir_fd=fd),"rb") as f:
            st=os.fstat(f.fileno())
            need(S_ISREG(st.st_mode) and st.st_nlink==1 and 0<st.st_size<=64*1024**2,
                 "nonisolated file")
            data=f.read(st.st_size+1)
            current=os.stat(name,dir_fd=fd,follow_symlinks=False)
            need(len(data)==st.st_size and _identity(st)==_identity(os.fstat(f.fileno()))
                 ==_identity(current),"receipt changed")
            return data
    def parse(data):
        obj=json.loads(data)
        need(type(obj) is dict and canonical(obj)+b"\n"==data,"noncanonical or duplicate JSON")
        return obj
    previous="0"*64
    parts={}
    events=[]
    for idx,line in enumerate(raw("events.ndjson").splitlines(keepends=True)):
        e=parse(line)
        need(same(e["seq"],idx) and e["previous"]==previous,"event chain")
        previous=sha256(line).hexdigest()
        if e["kind"]=="durable":
            k=e["file"]
            need(k in names and k.endswith(".json") and k[:-5] not in parts,"duplicate or unknown snapshot")
            data=raw(k)
            need(sha256(data).hexdigest()==e["sha256"],"snapshot hash")
            parts[k[:-5]]=parse(data)
        events.append(e)
    need(names=={"events.ndjson"}|{k+".json" for k in parts},"untracked file")
    return events,parts,previous


def _memory(row,total):
    need(set(row)=={"allocated","reserved","free","total"} and all(type(n) is int for n in row.values())
         and 0<=row["allocated"]<=row["reserved"]<=row["total"]==total and
         0<=row["free"]<=total,"memory observation")


def _meter(events,total):
    """Retain exact before/after/save ordering; nesting alone is insufficient."""
    tape=[]
    stack=[]
    maxima={"allocated":0,"reserved":0}
    rows=[]
    for e in events:
        kind=e["kind"]
        if kind=="durable":
            tape.append(("save",e["file"][:-5]))
            continue
        need(kind in ("before","after"),"unsupported event type")
        path,op=e["path"],e["op" if kind=="before" else "operation"]
        tape.append((kind,path,op))
        if kind=="before":
            _memory(e["memory"],total)
            stack.append([path,op,e["memory"],0,dict(allocated=0,reserved=0)])
            continue
        need(stack,"missing operation start")
        x,y,first,children,peaks=stack.pop()
        _memory(e["end_memory"],total)
        dur,actual=e["elapsed_ns"],e["gpu_peak_bytes"]
        need((x,y)==(path,op) and same(e["start_memory"],first) and type(dur) is int and
             dur>0 and dur>=children and set(actual)==set(maxima) and
             all(type(n) is int for n in actual.values()) and
             0<=actual["allocated"]<=actual["reserved"]<=total,"operation balance/time/peak")
        for k in maxima:
            need(actual[k]>=max(peaks[k],first[k],e["end_memory"][k]),"peak omitted child/edge")
            maxima[k]=max(maxima[k],actual[k])
            if stack:
                stack[-1][4][k]=max(stack[-1][4][k],actual[k])
        if stack:
            stack[-1][3]+=dur
        rows.append({k:v for k,v in e.items() if k not in ("seq","kind","previous")})
    need(not stack,"unfinished interval")
    return tape,rows,maxima


def _coverage(plan,summary,optional):
    plan_check(plan)
    obs=summary["pages_observed"]
    need(type(obs) is list and 1<=len(obs)<=len(plan) and same(obs,plan[:len(obs)]) and
         same(summary["pages_requested"],plan) and same(summary["pages_omitted"],plan[len(obs):]),
         "page plan or prefix")
    if len(obs)<len(plan):
        need(summary["outcome"]=="BUDGET_STOP" and
             same(optional,dict(next_page=plan[len(obs)],reason="RESERVATION_INSUFFICIENT")),
             "partial run not separately recorded")
    else:
        need(summary["outcome"]=="REQUESTED_SEQUENCE_OBSERVED" and optional is None,
             "completed run with omissions")
    return obs


def _schedule(observed,parts,partial):
    """Pinned host order plus p-specific B observations; parity follows reservation only."""
    out=[]
    def save(k):
        out.append(("save",k))
    def begin(path,op):
        out.append(("before",path,op))
    def end(path,op):
        out.append(("after",path,op))
    def pair(path,op):
        begin(path,op)
        end(path,op)
    save("platform")
    for op in ("verify_inputs","load","consume_and_freeze"):
        pair("native",op)
    save("native_mapping")
    for p in observed:
        n=f"p{p:02}"
        start,parity,paired,before,after,page=_files(p)
        save(start)
        if p==1:
            pair("series","bind_and_freeze")
            save("frozen")
            save("c_binding")
        begin(n,"page")
        pair(n,"freeze_before")
        begin(n,"parity")
        for mode in G2:
            for op in ("G2","binding"):
                pair(f"parity.{p}.{mode}",op)
        end(n,"parity")
        save(parity)
        begin(n,"paired_including_bypass")
        pair("B.hardware","observe")
        encoded=False
        for op in parts[paired]["operations"]:
            if not encoded and not op["path"].startswith("bypass."):
                pair(n,"encode_signal")
                encoded=True
            pair(op["path"],op["operation"])
        need(encoded,"missing paired main path")
        end(n,"paired_including_bypass")
        save(paired)
        begin(n,"controls")
        for mode in MODES:
            for k in (0,2 if mode=="metadata_only" else 1):
                path=f"p{p}.{mode}.{k}"
                for op in ("encode_control","embed.control","text.0"):
                    pair(path,op)
                if mode!="full":
                    pair(path,"text.1")
        end(n,"controls")
        pair(n,"freeze_before_W")
        save(before)
        pair(f"p{p}.W","uncached_forward")
        pair(f"p{p}.W","backward_once")
        save(after)
        pair(n,"freeze_after_W")
        end(n,"page")
        save(page)
    if partial:
        save("optional_omitted")
    save("observed_not_settled")
    return out


def _page(parts,p,plan,prior,calls,rows,expected_card,text_sha):
    begin,parity,paired,before,after,page=(parts[k] for k in _files(p))
    need(same(begin,dict(pages=p,prior=prior)) and all(same(r["pages"],p) for r in
         (parity,paired,before,after,page)), "page or predecessor mismatch")
    frozen=parts["frozen"]
    need("b_trace" in paired,"missing original B transcript")
    check_parity(parity,p)
    refs=parts["c_binding"]["references"]
    b=verify_native(paired=paired,platform=parts["platform"],native_mapping=parts["native_mapping"],
                    frozen=frozen,before_w=before,text_sha256=text_sha,page=p,plan=plan,
                    expected_card=expected_card)
    need(same(before["references"],refs) and same(page["references_after"],refs) and
         before["parity_sha256"]==digest(parity) and before["paired_sha256"]==digest(paired)
         and before["W_attempted"] is False and after["freeze_after"]=="PENDING"
         and page["prefix_sha256"]==paired["prefix_sha256"]==before["prefix_sha256"]
         and all(same(page[k],before["freeze"]) for k in ("freeze_before","freeze_after")),
         "frozen G2/host/W linkage")
    need(page["engineering_pass"] is True and page["fixture"] is False and
         page["stage_C"]=="NOT_EVALUATED" and same(page["slots"],116*p) and
         page["exact_O"] is page["N_screen"] is page["free_agreement"] is True and
         page["native_numeric_screen_would_progress"] is True and page["N_byte_equal"] is b["N_byte_equal"]
         and same(page["root_prefills"],11) and same(page["root_logical_cache_bytes"],b["root_logical_cache_bytes"])
         and page["first_free_difference"]==b["N_first_free_difference"],"B page link")
    for label,n in (("counts_after_paired",1+int(p==1)),("counts_after_controls",3+int(p==1))):
        need(same(before[label],dict(full=n,power_only=0,metadata_only=0,ref_W=0,live_W=n)),
             "reference/live encoder or W calls")
    need(same(page["signal_encodes"],1) and same(page["valid_zero_encodes"],int(p==1))
         and same(page["control_full_encodes"],2) and page["bypass_tested_this_page"] is (p==1)
         and same(page["calls_before"],calls) and same(page["calls_after"],calls+4+int(p==1))
         and same(page["optimizer_attempts"],0), "page counters")
    check_twins(before["controls"],p)
    g=after["gradient"]
    check_gradient(g,p)
    need(same(page["controls"],before["controls"]) and same(page["gradient"],g),"copied observations")
    def recorded(record,path,op):
        matched=[r for r in rows if r["path"]==path and r["operation"]==op]
        need(same(matched,[record]),"interval not journal-bound")
    for key,op in (("forward","uncached_forward"),("backward","backward_once")):
        recorded(g[key],f"p{p}.W",op)
    for field in ("page","encode_signal","paired","controls","freeze_before","freeze_after"):
        recorded(page["measurements"][field],f"p{p:02}",
                 "paired_including_bypass" if field=="paired" else field)
    return b,page["calls_after"],dict(pages=p,reported_W_grad_l2=g["grad_l2"],
             reported_W_nonzero=g["grad_nonzero"],control_forwards=14,missing_B=b["missing"])


def verify(folder,*,plan=(1,),expected_card=None):
    """Offline, no credentials. The caller owns the external plan and asset chain."""
    plan_check(plan)
    events,parts,last=_read(folder)
    summary=parts["observed_not_settled"]
    obs=_coverage(plan,summary,parts.get("optional_omitted"))
    partial=len(obs)<len(plan)
    tape,rows,maxima=_meter(events,parts["platform"]["total"])
    need(tape==_schedule(obs,parts,partial),"missing, repeated, out-of-plan or reordered observation")
    need(same(summary["optimizer_steps"],0) and same(summary["open_boundaries"],[]) and
         summary["stage_C"]=="NOT_EVALUATED" and summary["selected_arm"] is None and summary["phase3a"] is False
         and same(summary["operations"],len(rows)) and same(summary["gpu_peak_bytes"],maxima),
         "summary claim or aggregate")
    binding=parts["c_binding"]
    need(binding["schema"]==SCHEMA and parts["frozen"]["origin"]==ORIGIN and
         same(binding["pages_requested"],plan),"source binding or wrong plan")
    check_refs(binding["references"],parts["frozen"]["W_sha256"])
    results=[]
    text_sha=None
    calls=0
    for i,p in enumerate(obs):
        b,calls,detail=_page(parts,p,plan,obs[:i],calls,rows,expected_card,text_sha)
        if i==0:
            text_sha=b["text_sha256"]
        results.append(detail)
    return dict(scope="UNTRUSTED_RECEIPT_ONLY",launch=False,real_4b_verified=False,
                stage_C="NOT_EVALUATED",observed_plan_complete=not partial,
                pages_requested=list(plan),pages_observed=obs,pages_omitted=list(plan[len(obs):]),
                outcome=summary["outcome"],journal_tip_sha256=last,reported_peaks=maxima,pages=results,
                requires=["independent E4 trust, asset identity and kernel proof",
                          "verified hardware, billing stop, release and ledger"])

