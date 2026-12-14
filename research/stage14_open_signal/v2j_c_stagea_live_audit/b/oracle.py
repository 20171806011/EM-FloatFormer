"""Independent read-only Stage A/B receipt checker. No torch, model, or launch API.

The replay is of recorded observations, not GPU arithmetic. A matching JSON tree
does not authenticate a producer, grant permission, or attest an actual run.
"""
from hashlib import sha256
import json
import math
import re
import struct

BASE = "a2b8275261bcd1a21ff82aaa61138845f6618e8a"
SOURCES = {"cache_probe.py": "2b1e8998e638b282c0707b00401df9c5256b60700d72f112f94be31e1e318434",
           "evidence.py": "3ef21ae8563f6b1f8d445868bde93873846c27bc24f25185d19daa1fd39bcd32"}
REV = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
TOKENS_SHA = "af7841ba08f670e9b5298413eb79699162c91905e7a6515330c944eecee9393d"
LEDGER_SHA = "b1e7032024af25f0f353c6fca7fae378ff36994472b3432f6b7a3e3f9f994b54"
TRANSFORMERS_SHA = "49bd692e1af4fe3c8e8824b6561ffa37c222d7bf31973e7a9cc4307b9980442b"
VERSIONS = {"fla-core":"0.6.1", "flash-linear-attention":"0.6.1", "huggingface-hub":"2.7.0",
            "numpy":"2.3.5", "safetensors":"0.8.0", "tokenizers":"0.23.3",
            "torch":"2.14.1+cu130", "transformers":"5.24.0"}
PAGES = (1,4,8,16)
NATIVE = {"T":[4274,279,8028,13], "A":[22365,19899,557,15766,30],
          "B":[3710,557,279,8410,9956,1881,279,1330,63486,30]}
TEST = {"T":[1,2,3,4], "A":list(range(5,10)), "B":list(range(10,20))}
FORCED = [799,1330]
TRACE = "stagea-b/1"
ORIGIN = "prebound_local_C25__metadata_alias_v2"
LEGACY = "prebound_local_C25__no_external_transfer"
HEX = re.compile("[0-9a-f]{64}")
NO_AUTH = dict(real_4b_verified=False, launch=False, stage_C="NOT_EVALUATED")


def must(ok, label):
    if not ok:
        raise ValueError(label)


def integer(x, low=0, high=None):
    return type(x) is int and low <= x and (high is None or x <= high)


def finite(x):
    return type(x) in (float,int) and math.isfinite(x)


def h(x):
    return type(x) is str and HEX.fullmatch(x) is not None


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",",":"), allow_nan=False).encode()


def digest(x):
    return sha256(canon(x)).hexdigest()


def ints(xs):
    must(all(integer(x) for x in xs), "token/clock type")
    return sha256(struct.pack("<" + "q"*len(xs), *xs)).hexdigest()


def read_json(raw):
    def unique(pairs):
        data = dict(pairs)
        must(len(data) == len(pairs), "duplicate key")
        return data
    obj = json.loads(raw, object_pairs_hook=unique)
    canon(obj)  # reject infinities, including overflows such as 1e999
    return obj


def _layout(end, tiny):
    shapes = {}
    for i in range(4 if tiny else 32):
        if i%4 == 3:
            for role in ("keys","values"):
                shapes[f"{i}.{role}"] = [1,2,end,16] if tiny else [1,4,end,256]
        else:
            shapes[f"{i}.conv"] = [1,64,4] if tiny else [1,8192,4]
            shapes[f"{i}.recurrent"] = [1,4,8,8] if tiny else [1,32,128,128]
    return shapes


def _clock(row,start,end,xhash,tiny,*,cached=True):
    must(integer(start) and integer(end, start+1,4096) and integer(row["start"]) and
         integer(row["cursor"]) and (row["start"],row["cursor"]) == (start,end), "cursor")
    must(row["mask_sha256"] == ints([1]*end) and
         row["position_sha256"] == ints(range(start,end)), "absolute position/dense mask")
    must(h(row["input_sha256"]) and (xhash is None or row["input_sha256"] == xhash)
         and h(row["logits_sha256"]) and integer(row["token"],0,2047 if tiny else 248319),
         "input/logits/selected token")
    keys = {"start","cursor","input_sha256","logits_sha256","token","mask_sha256","position_sha256"}
    if not cached:
        must(set(row) == keys, "no-cache returned state")
        return 0
    must(set(row) == keys | {"slots","cache_sha256"}, "unknown frame key")
    slots = row["slots"]
    shapes = _layout(end,tiny)
    must(type(slots) is dict and slots.keys() == shapes.keys() and
         row["cache_sha256"] == digest(slots), "cache scope/commitment")
    total = 0
    for name,shape in shapes.items():
        s = slots[name]
        rec = name.endswith(".recurrent")
        item = 4 if rec else 2
        role = "own_kv_length" if name.endswith((".keys",".values")) else "global_only"
        nbytes = math.prod(shape)*item
        must(set(s) == {"shape","dtype","stride","sha256","logical_bytes","storage_bytes","cursor_source"}
             and canon(s["shape"]) == canon(shape) and h(s["sha256"]) and
             s["dtype"] == ("torch.float32" if rec else "torch.bfloat16") and
             s["cursor_source"] == role and integer(s["logical_bytes"]) and
             s["logical_bytes"] == nbytes and integer(s["storage_bytes"],nbytes),
             "slot ABI: "+name)
        stride = s["stride"]
        must(type(stride) is list and len(stride) == len(shape) and all(integer(v) for v in stride),
             "stride type: "+name)
        # Pinned layout permits padded/permuted strides but never a shared live cell.
        reach = 1
        for step,dim in sorted(zip(stride,shape)):
            if dim > 1:
                must(step >= reach, "overlapping stride: "+name)
                reach += step*(dim-1)
        must(reach*item <= s["storage_bytes"],"infeasible storage: "+name)
        total += nbytes
    must(total == (4608+128*end if tiny else 51904512+32768*end),"logical byte formula")
    return total


def clock(row,start,end,xhash=None):
    """E2 dynamic-cache frame, native shapes only. Returns logical bytes, never VRAM."""
    return _clock(row,start,end,xhash,False)


def _metric(m, nbytes, split_sha, *, split_token=None, ref_sha=None, ref_token=None, tiny=False):
    logits = split_token is not None
    first, rms, peak = m["first_byte"],m["ref_rms"],m["max_abs"]
    exact, rel, cos = m["exact"],m["relative_l2"],m["cosine"]
    must(exact is (first is None) and (first is None or integer(first,0,nbytes-1)), "byte offset")
    must(finite(rms) and rms >= 0 and finite(peak) and peak >= 0 and (not exact or peak == 0),
         "nonfinite or contradictory peak")
    ratio = m["peak_over_ref_rms"]
    must((ratio is None if not rms else finite(ratio) and ratio == peak/rms) and
         (rel is None if not rms else finite(rel) and rel >= 0) and
         (cos is None or (finite(cos) and -1 <= cos <= 1 and rms != 0)), "metric domain")
    must(not (exact and rms) or (rel == 0 and cos is not None), "exact vector inconsistency")
    limit = (1/32,.999,.5) if logits else (1/16,.998,1.)
    screen = peak <= 2**-16 if rms < 2**-16 else (
        rel <= limit[0] and cos is not None and cos >= limit[1] and ratio <= limit[2])
    if logits:
        tok = m["reference_token"]
        must(m["split_sha256"] == split_sha and h(m["reference_sha256"]) and
             integer(m["split_token"]) and m["split_token"] == split_token and
             integer(tok,0,2047 if tiny else 248319) and (ref_token is None or tok == ref_token)
             and (ref_sha is None or m["reference_sha256"] == ref_sha), "logits binding")
        ref_sha = m["reference_sha256"]
        gap = m["margin"]
        must(finite(gap) and gap >= 0 and m["same_argmax"] is (tok == split_token) and
             m["strict_margin"] is (gap > 2*peak) and m["reference_tied"] is (gap == 0)
             and type(m["split_tied"]) is bool, "argmax / margin")
        must(not exact or (m["same_argmax"] and m["reference_tied"] is m["split_tied"]),
             "equal logits with different choice")
        must(not m["strict_margin"] or (m["same_argmax"] and not m["split_tied"]),
             "contradictory strict margin")
        screen = screen and m["same_argmax"]
    if ref_sha is not None:
        must(h(ref_sha) and h(split_sha) and exact is (ref_sha == split_sha), "state or logit byte binding")
    must(m["diagnostic_pass"] is screen, "changed frozen numerical screen")
    return screen


def _trace_point(x, cursor, split, binding, suffix, prefix, tiny):
    must(integer(x["cursor"]) and x["cursor"] == cursor and
         x["states"].keys() == split["slots"].keys(), "aligned N step")
    whole, uncached = None,None
    if binding is not None:
        must(set(binding) == {"whole","uncached","suffix_ids_sha256","prefix_sha256",
                              "suffix_embedding_sha256","independent_embedding_sha256"} and
             binding["suffix_ids_sha256"] == ints(suffix) and binding["prefix_sha256"] == prefix and
             h(binding["suffix_embedding_sha256"]) and
             binding["suffix_embedding_sha256"] == binding["independent_embedding_sha256"],
             "whole input binding")
        whole, uncached = binding["whole"], binding["uncached"]
        _clock(whole,0,cursor,None,tiny)
        _clock(uncached,0,cursor,whole["input_sha256"],tiny,cached=False)
    for role,row in (("whole",whole),("uncached",uncached)):
        _metric(x[role],4096 if tiny else 496640,split["logits_sha256"],split_token=split["token"],
                ref_sha=None if row is None else row["logits_sha256"],
                ref_token=None if row is None else row["token"],tiny=tiny)
    must(x["whole"]["split_tied"] is x["uncached"]["split_tied"], "incompatible split tie")
    for role,slot in split["slots"].items():
        _metric(x["states"][role],slot["logical_bytes"],slot["sha256"],
                ref_sha=None if whole is None else whole["slots"][role]["sha256"])


class _Schedule:
    """Independently reconstruct every forward, clone and nested inactive-frame obligation."""
    def __init__(self,a,p,extension,tiny):
        self.ops,self.calls = [],[]
        self.a,self.p,self.trace,self.tiny = a,p,extension,tiny
        self.hold = []
        self.boundaries = self.rechecks = 0

    def add(self,path,op,start=0,end=0):
        self.ops.append((path,op,start,end))

    def guard(self):
        self.boundaries += 1
        self.rechecks += len(self.hold)

    def enter(self,*rows):
        self.guard()
        self.hold.extend(rows)

    def leave(self,n=1):
        self.guard()
        del self.hold[-n:]

    def call(self,path,op,before,after,direct=False,retain=True,owner=None):
        self.guard()
        clone = op == "clone"
        start,end = (after["cursor"] if clone else after["start"]),after["cursor"]
        target = (len(self.ops) if before is None or clone else owner) if retain else None
        must((owner is None) == (before is None), "missing or stale source owner")
        if self.trace:
            self.calls.append(dict(i=len(self.ops), direct=None if clone else direct, retain=retain,
                                   before=None if before is None else digest(before),
                                   after=digest(after), held=[digest(r) for r,_ in self.hold],
                                   parent_owner=owner, result_owner=target,
                                   held_owners=[i for _,i in self.hold]))
        self.add(path,op,start,end)
        self.guard()
        return target

    def text(self,path,rows,direct=False):
        owner = None
        for i,row in enumerate(rows):
            owner = self.call(path,f"text.{i}",rows[i-1] if i else None,row,direct,owner=owner)

    def compare(self,path,tag,split,owner):
        end = split["cursor"]
        if self.trace:
            self.add(path,"bind."+tag)
        self.enter((split,owner))
        for kind in ("whole","uncached"):
            self.add(path,"embed."+tag)
            row = self.trace["numeric"][path+"."+tag][kind] if self.trace else {"start":0,"cursor":end}
            current = self.call(path,kind+"."+tag,None,row,True,kind == "whole")
            if kind == "whole":
                self.enter((row,current))
            else:
                self.leave()
        self.leave()

    def branch(self,tag,q,owner=None):
        path = tag+"."+q
        rows = self.a["references"][q]
        root = self.a["root"]
        direct = tag == "R"
        if owner is None:
            owner = self.call(path,"prefill",None,root,direct)
            if tag == "S":
                original = owner
                owner = self.call(path,"clone",root,root,owner=original)
                self.enter((root,original))
        self.call(path,"question."+q,root,rows[0],direct,owner=owner)
        if tag == "N":
            self.compare(path,"question",rows[0],owner)
        greedy = self.call(path,"clone",rows[0],rows[0],owner=owner)
        self.enter((rows[0],greedy))
        for j in range(2):
            self.call(path,f"forced.{j}",rows[j],rows[j+1],direct,owner=owner)
            if tag == "N":
                self.compare(path,f"fixed.{j}",rows[j+1],owner)
        self.leave()
        self.enter((rows[2],owner))
        for j in range(2):
            self.call(path,f"free.{j}",rows[0 if not j else 3],rows[3+j],direct,owner=greedy)
            if tag == "N" and j+1 < len(self.a["numerical"][q]["free"]):
                self.compare(path,f"free.{j}",rows[3+j],greedy)
        self.leave()
        if tag == "S":
            self.leave()
        return (rows[2],owner),(rows[4],greedy)

    def validate(self):
        a,root = self.a,self.a["root"]
        if self.p == 1:
            b = a["bypass"]
            self.text("bypass.text",b["text"],True)
            for k in ("no_iq","all_dark"):
                self.add("bypass."+k,"frontend")
                self.text("bypass."+k,b["text"])
            self.add("bypass.valid_zero","frontend")
            if self.trace:
                self.add("bypass.masked_zero","frontend")
                self.text("bypass.masked_zero",b["text"])
                z,t = self.trace["zero_host"]
                zero = self.call("bypass.valid_zero_host","prefill.zero",None,z,True)
                self.call("bypass.valid_zero_host","text.zero",z,t,True,owner=zero)
        for q in "AB":
            self.branch("R",q)
            self.branch("Rprime",q)
        for q in "AB":
            self.branch("S",q)
        for order in ("AB","BA","ATB"):
            source = self.call(order,"prefill",None,root)
            left = self.call(order,"clone",root,root,owner=source)
            self.enter((root,left))
            right = self.call(order,"clone",root,root,owner=source)
            self.leave()
            self.enter((root,source))
            self.enter((root,right))
            done = self.branch(order,order[0],left)
            self.leave()
            self.enter(*done,(root,right))
            if order == "ATB":
                atb = self.trace["atb"] if self.trace else [{"start":0,"cursor":4},{"start":4,"cursor":5}]
                self.text("ATB.T",atb)
            self.leave(3)
            self.enter(*done)
            self.branch(order,order[-1],right)
            self.leave(2)
            self.leave()
        for q in "AB":
            self.branch("N",q)
        self.guard()
        ops = a["operations"]
        must(all(integer(o["start"]) and integer(o["end"]) and
                 finite(o["seconds"]) and o["seconds"] > 0 for o in ops) and
             [(o["path"],o["operation"],o["start"],o["end"]) for o in ops] == self.ops,
             "operation path/order/clock")
        must(not self.hold and integer(a["boundaries"]) and a["boundaries"] == self.boundaries
             and integer(a["protected_rechecks"]) and a["protected_rechecks"] == self.rechecks,
             "omitted boundary/recheck")
        if self.trace:
            must(canon(self.trace["calls"]) == canon(self.calls), "host/clone/inactive frame transcript")
        return dict(operations=len(ops),clones=sum(op=="clone" for _,op,_,_ in self.ops),
                    host_forwards=sum(op not in ("clone","frontend") and not op.startswith(("bind.","embed."))
                                      for _,op,_,_ in self.ops),
                    boundaries=self.boundaries,protected_rechecks=self.rechecks)


def _text(rows, n, prompts, tiny):
    must(type(rows) is list and len(rows) == n,"text horizon")
    for j,row in enumerate(rows):
        source = prompts["T"] if not j else [rows[j-1]["token"]]
        _clock(row,3+j if j else 0,4+j,ints(source),tiny)


def _bypass(a,p,t,tiny,prompts,prior):
    b = a["bypass"]
    text = a["same_partition_sha256"]["ATB.T"]
    must(h(text),"missing ATB text")
    if p == 1:
        _text(b["text"],4,prompts,tiny)
        must(b["text_sha256"] == digest(b["text"]) and text == digest(b["text"][:2]) and
             integer(b["visible_zero_slots"]) and b["visible_zero_slots"] == 116,"bypass baseline")
        for name in ("no_iq","all_dark"):
            must(canon(b[name]) == canon(dict(slots=0,encoder_calls=0,trace_sha256=b["text_sha256"])),
                 "no-IQ or all-dark changed text")
        if t:
            must(canon(t["masked_zero"]) == canon(dict(slots=0,encoder_calls=0,
                 trace_sha256=b["text_sha256"])) and t["visible_zero_encodes"] is not True and
                 integer(t["visible_zero_encodes"]) and t["visible_zero_encodes"] == 1,
                 "masked or visible zero encoding")
            z,r = t["zero_host"]
            must(h(t["zero_prefix_sha256"]),"visible-zero prefix digest")
            _clock(z,0,116,t["zero_prefix_sha256"],tiny)
            _clock(r,116,120,ints(prompts["T"]),tiny)
    else:
        must(b is None and (not t or all(t[k] is None for k in
             ("zero_prefix_sha256","visible_zero_encodes","zero_host","masked_zero"))), "bypass repeated")
    if prior is not None:
        must(text == prior,"interposed text drift across pages")
    if t:
        _text(t["atb"],2,prompts,tiny)
        must(text == digest(t["atb"]),"ATB text was not consumed")
    return text


def _inspect(a,p,*,text_sha256=None,tiny=False):
    canon(a)
    must(type(tiny) is bool and integer(p) and p in PAGES and integer(a["pages"]) and
         a["pages"] == p and a["schema"] == "emff-e2/v1" and a["fixture"] is tiny
         and a["real_4b_verified"] is False and a["stage_C"] == "NOT_EVALUATED", "scope")
    must(a["exact_pass"] is True and a["prefix_from_caller"] is True and
         integer(a["local_signal_encodes"]) and a["local_signal_encodes"] == 0 and
         integer(a["factory_signal_encodes"]) and a["factory_signal_encodes"] == 1
         and integer(a["root_prefills"]) and a["root_prefills"] == 11 and
         h(a["prefix_sha256"]), "main encoder/root scope")
    must(set(a["references"]) == set(a["numerical"]) == {"A","B"}, "question coverage")
    t = a.get("b_trace")
    if "b_trace" in a:
        must(type(t) is dict and t["schema"] == TRACE and t["fixture"] is tiny and
             t["sources"] == SOURCES and (t["hardware"] is None) is tiny, "wrong trace source")
    prompts = TEST if tiny else NATIVE
    width = p*116
    root_bytes = _clock(a["root"],0,width,a["prefix_sha256"],tiny)
    text = _bypass(a,p,t,tiny,prompts,text_sha256)
    expected = {"ATB.T":text}
    all_metrics,record_keys,fixed,first_free,by_q = [],set(),[],{},{}
    must(a["references"]["A"][0]["logits_sha256"] != a["references"]["B"][0]["logits_sha256"],
         "indistinguishable questions")
    for q in "AB":
        query = prompts[q]
        n = width+len(query)
        ref = a["references"][q]
        must(len(ref) == 5,"same-partition branch length")
        _clock(ref[0],width,n,ints(query),tiny)
        for i,tok in enumerate(FORCED+[ref[0]["token"],ref[3]["token"]]):
            _clock(ref[i+1],n+i%2,n+i%2+1,ints([tok]),tiny)
        for mode in ("Rprime","S","AB","BA","ATB","N"):
            expected[mode+"."+q] = digest(ref)
        numeric = a["numerical"][q]
        choices = [ref[k]["token"] for k in (0,3,4)]
        must(len(numeric["fixed"]) == 3 and 1 <= len(numeric["free"]) <= 3 and
             canon(numeric["fixed"][0]) == canon(numeric["free"][0]) and
             canon(numeric["split_choices"]) == canon(choices), "N comparison horizon")
        first_free[q] = None
        by_q[q] = {}
        for track in ("fixed","free"):
            first_byte = first_state = first_choice = first_alarm = None
            for j,x in enumerate(numeric[track]):
                if not j:
                    label,idx,suffix = "question",0,query
                else:
                    label = track+"."+str(j-1)
                    idx = j if track=="fixed" else j+2
                    suffix = query + (FORCED if track=="fixed" else choices)[:j]
                key = "N."+q+"."+label
                record_keys.add(key)
                binding = t["numeric"][key] if t else None
                _trace_point(x,n+j,ref[idx],binding,suffix,a["prefix_sha256"],tiny)
                metrics = [("whole",x["whole"]),("uncached",x["uncached"])]
                metrics += [(k,x["states"][k]) for k in _layout(n+j,tiny)]
                if track=="fixed":
                    fixed.append(x)
                if track=="fixed" or j:
                    all_metrics.extend(m for _,m in metrics)
                for name,m in metrics:
                    place = dict(step=j,cursor=n+j,role=name,first_byte=m["first_byte"])
                    if not m["exact"]:
                        first_byte = first_byte or place
                        if name not in ("whole","uncached"):
                            first_state = first_state or place
                    if not m["diagnostic_pass"]:
                        first_alarm = first_alarm or place
                mismatched = [k for k in ("whole","uncached") if not x[k]["same_argmax"]]
                if mismatched and first_choice is None:
                    first_choice = dict(step=j,cursor=n+j,disagreeing=mismatched,
                                        split=x["whole"]["split_token"], whole=x["whole"]["reference_token"],
                                        uncached=x["uncached"]["reference_token"])
                    if track == "free":
                        first_free[q] = j
            by_q[q][track] = dict(observed=len(numeric[track]),first_byte_difference=first_byte,
                                  first_state_difference=first_state,first_choice_difference=first_choice,
                                  first_diagnostic_failure=first_alarm)
        limit = 3 if first_free[q] is None else first_free[q]+1
        must(len(numeric["free"]) == limit and canon(numeric["first_free_difference"]) == canon(first_free[q]),
             "comparisons do not stop at first free disagreement")
    must(not t or set(t["numeric"]) == record_keys, "extra/missing N joins")
    must(expected == a["same_partition_sha256"],"same-partition digest mismatch")
    all_ok = all(m["diagnostic_pass"] for m in all_metrics)
    free_ok = all(v is None for v in first_free.values())
    exact = all(m["exact"] for m in all_metrics)
    must(a["numerical_diagnostic_pass"] is all_ok and a["free_choice_agreement"] is free_ok and
         a["cross_partition_exact"] is exact, "N aggregate")
    coverage = _Schedule(a,p,t,tiny).validate()
    missing = []
    if not t:
        missing += ["owner_and_operation_transcript","whole_state_and_uncached_input_bindings"]
        if p==1:
            missing += ["masked_zero_full_trace","visible_zero_host_trace"]
    if p > 1 and text_sha256 is None:
        missing += ["p1_ATB_text_anchor"]
    states = [s for x in fixed for s in x["states"].values()]
    return dict(**NO_AUTH, scope="CPU_TEST_ONLY" if tiny else "UNTRUSTED_RECEIPT_ONLY", pages=p,
                text_sha256=text, prefix_sha256=a["prefix_sha256"], root_logical_cache_bytes=root_bytes,
                exact_O_record_consistent=True, billed_or_hardware_proof=False, missing=missing,
                exact_bypass_record_consistent=True if p==1 else None,
                visible_zero_host_record_consistent=True if p==1 and t else None,
                whole_state_bindings_checked=bool(t), uncached_state="NOT_APPLICABLE_NO_CACHE",
                N_first_free_difference=first_free, N_by_question=by_q, N_screen=all_ok,
                N_byte_equal=exact, free_agreement=free_ok,
                fixed_cursors=[x["cursor"] for x in fixed], fixed_state_comparisons=len(states),
                fixed_state_differences=sum(not s["exact"] for s in states),
                fixed_logits={role:{k:sum(x[role][k] for x in fixed) for k in
                              ("exact","strict_margin","same_argmax")} for role in ("whole","uncached")},
                **coverage)


def paired(a,p,*,text_sha256=None):
    """Native E2 receipt shape and internal consistency, not proof of execution."""
    return _inspect(a,p,text_sha256=text_sha256)


def _platform(platform, expected_card):
    name = platform["card"]
    must(type(name) is str, "card tag")
    matches = [k for k,pat in {
        "H100":r"(?:NVIDIA )?H100(?: 80GB HBM3| PCIe| NVL| SXM5 80GB)?",
        "A100":r"(?:NVIDIA )?A100(?:-SXM4-(?:40|80)GB| (?:40|80)GB PCIe|-PCIE-(?:40|80)GB)?",
        "L4":r"(?:NVIDIA )?L4"
    }.items() if re.fullmatch(pat,name)]
    must(len(matches)==1,"unsupported/ambiguous/MIG card")
    family = matches[0]
    must(expected_card is None or expected_card in (family,name), "selected hardware mismatch")
    sm = {"H100":[9,0],"A100":[8,0],"L4":[8,9]}[family]
    if "compute_capability" in platform:
        must(canon(platform["compute_capability"]) == canon(sm),"SM mismatch")
    total,free = platform["total"],platform["free_before_load"]
    must(integer(total,1) and integer(free,1,total) and platform["native_bf16"] is True and
         platform["versions"] == VERSIONS and platform["transformers_sha256"] == TRANSFORMERS_SHA,
         "platform receipt")
    if family == "L4":
        must(21*2**30 <= total <= 24*2**30 and free >= 18*2**30,"frozen L4 limits")
    return family


def verify_native(*,paired,platform,native_mapping,frozen,before_w=None,text_sha256=None,
                  page=None,plan=(1,),expected_card=None,expected_origin=ORIGIN):
    """Cross-bind E2, immutable E1 ledger, hardware label and neighboring E3 receipts.

    No object from this function is an admission token or a Stage A verdict.
    Missing evidence is explicit. A screen failure remains a recorded failure.
    """
    must(type(plan) in (list,tuple) and all(integer(p) for p in plan) and
         tuple(plan) in ((1,),PAGES), "page plan")
    p = paired["pages"] if page is None else page
    must(integer(p) and p in plan,"page outside plan")
    family = _platform(platform,expected_card)
    must(native_mapping["sha256"] == LEDGER_SHA and canon(native_mapping["routes"]) ==
         canon({"BF16->BF16":675,"F32->BF16":48,"excluded":15}), "native parameter mapping")
    must(expected_origin in (ORIGIN,LEGACY) and frozen["origin"] == expected_origin and
         all(h(frozen[k]) for k in ("host_sha256","frontend_sha256","W_sha256")) and
         native_mapping["host_sha256"] == frozen["host_sha256"], "frozen source linkage")
    out = _inspect(paired,p,text_sha256=text_sha256)
    missing = out["missing"]
    if page is None:
        missing.append("independently_selected_page")
    if expected_card is None:
        missing.append("independently_selected_card")
    if expected_origin == LEGACY:
        missing.append("known_legacy_metadata_alias_gap")
    if "b_trace" in paired:
        hardware = paired["b_trace"]["hardware"]
        sm = {"H100":[9,0],"A100":[8,0],"L4":[8,9]}[family]
        must(canon(hardware) == canon(dict(card=platform["card"],total=platform["total"],
             native_bf16=True,compute_capability=sm)), "mismatched observed hardware")
    elif "compute_capability" not in platform:
        missing.append("compute_capability")
    if before_w is not None:
        must(integer(before_w["pages"]) and before_w["pages"] == p and
             before_w["W_attempted"] is False and before_w["paired_sha256"] == digest(paired)
             and before_w["freeze"] == {k:v for k,v in frozen.items() if k!="origin"}
             and paired["prefix_sha256"] == before_w["prefix_sha256"],"E3 link")
        must(out["N_screen"] and out["free_agreement"],"W after native N failure")
    else:
        missing.append("E3_before_W_link")
    out.update(card=platform["card"],card_family=family,
               cohort="L4_SEPARATE" if family=="L4" else family+"_SEPARATE",
               ledger_sha256=LEDGER_SHA,revision=REV,prompt_source_sha256=TOKENS_SHA,
               adapter_record_complete=not missing, measured_host_verdict=None,
               independently_required=["provider_and_execution_attestation","actual_G2_and_load",
                                       "live_meter_and_dispatch","external_stop_and_final_accounting"])
    return out
