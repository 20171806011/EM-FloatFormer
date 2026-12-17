from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import ast
import hashlib
import json

SYMS=("A","B")
PREFIX='{"v":1,"items":[{"slot":"side","kind":"choice","value":"'
EVIDENCE=(2,4)
STATE={s: (s,0,"fixed receiver status") for s in (-1,1)}


def render(symbol,alt=False):
    end=',"evidence":[{"start_sample":2,"end_sample":4}]}' if alt else ',"evidence":[[2,4]]}'
    return PREFIX+symbol+'"}]'+end


def duplicate_guard(pairs):
    out={}
    for k,v in pairs:
        if k in out:
            raise ValueError("duplicate key")
        out[k]=v
    return out


def typed(text,meaning,truth):
    try:
        v=json.loads(text,object_pairs_hook=duplicate_guard)
    except json.JSONDecodeError:
        return "SYNTAX"
    except ValueError:
        return "SCHEMA"
    if not isinstance(v,dict) or set(v)!={"v","items","evidence"} or type(v["v"]) is not int or v["v"]!=1:
        return "SCHEMA"
    items,ev=v["items"],v["evidence"]
    if not isinstance(items,list) or len(items)!=1 or not isinstance(items[0],dict) or not isinstance(ev,list) or len(ev)!=1:
        return "SCHEMA"
    if isinstance(ev[0],dict) and set(ev[0])=={"start_sample","end_sample"}:
        iv=(ev[0]["start_sample"],ev[0]["end_sample"])
    elif isinstance(ev[0],list) and len(ev[0])==2:
        iv=tuple(ev[0])
    else:
        return "SCHEMA"
    if any(type(z) is not int for z in iv) or not (0<=iv[0]<iv[1]<=8):
        return "SCHEMA"
    it=items[0]
    if it=={"slot":"side","kind":"abstain","reason":"insufficient_evidence"}:
        return "ABSTAIN"
    if set(it)!={"slot","kind","value"} or it["slot"]!="side" or it["kind"]!="choice" or not isinstance(it["value"],str):
        return "SCHEMA"
    if it["value"] not in meaning:
        return "SYMBOL"
    if meaning[it["value"]]!=truth:
        return "WRONG_VALUE"
    return "PASS" if iv==EVIDENCE else "WRONG_EVIDENCE"


def symmap(m):
    return dict(zip(SYMS,((-1,1) if m else (1,-1))))


def visible_prompt(m,o):
    meanings=symmap(m)
    shown=SYMS[::-1] if o else SYMS
    return "Which signed side? "+" | ".join(f"{k} means {meanings[k]:+d}" for k in shown)


def predeclared_pair(left,right):
    # Synthetic manifest validation: all observable nonphysical context and
    # literal candidate renderings must match, at the prelocked state values.
    s0,m0,o0=left
    s1,m1,o1=right
    context=lambda m,o:(visible_prompt(m,o),tuple(symmap(m).items()),
                        tuple(render(sym,r) for sym,r in product(SYMS,(False,True))))
    return (s0,s1)==(-1,1) and STATE[s0][1:]==STATE[s1][1:] and context(m0,o0)==context(m1,o1)


def key_for(meaning,truth):
    return next(a for a,v in meaning.items() if v==truth)


def distribution(world,m,o,which):
    meaning=symmap(m)
    corrected=key_for(meaning,world)
    if which=="prior":
        # Strong A bias with a weaker *correctly signed* state-dependent factor.
        odds=16*(F(2) if corrected=="A" else F(1,2))
        pa=odds/(1+odds)
    elif which=="order":
        pa=F(1,16) if o else F(15,16)
    elif which=="format_foil":
        pa=F(1,2)
    else:
        pa=F(3,4) if corrected=="A" else F(1,4)
    out={}
    for symbol,p in zip(SYMS,(pa,1-pa)):
        if which=="format_foil":
            c=F(7,8) if symbol==corrected else F(1,8)
        elif which=="renderer":
            c=F(1,8) if symbol==corrected else F(7,8)
        else:
            c=F(3,4)
        out[render(symbol)]=p*c
        out[render(symbol,True)]=p*(1-c)
    assert sum(out.values())==1
    return out


def prefix_mass(d,prefix):
    return sum((p for s,p in d.items() if s.startswith(prefix)),F(0))


def greedy(d):
    p=""
    while True:
        nxt={}
        for s,w in d.items():
            if not s.startswith(p):
                continue
            char=s[len(p):len(p)+1] # empty means EOS
            nxt[char]=nxt.get(char,F(0))+w
        c=min(nxt,key=lambda k:(-nxt[k],k))
        if c=="":
            return p
        p+=c


def scored(d,meaning,world):
    plus=key_for(meaning,+1)
    minus=key_for(meaning,-1)
    y=key_for(meaning,world)
    z=key_for(meaning,-world)
    # Shared-position token ratios compare logits as well, because normalization cancels.
    first=prefix_mass(d,PREFIX+y)/prefix_mass(d,PREFIX+z)
    semantic={s:sum(d.get(render(s,r),F(0)) for r in (False,True)) for s in SYMS}
    assert all(typed(render(s,r),meaning,meaning[s])=="PASS" for s,r in product(SYMS,(False,True)))
    return first,d[render(y)]/d[render(z)],semantic[y],semantic[z],prefix_mass(d,PREFIX+plus)/prefix_mass(d,PREFIX+minus),typed(greedy(d),meaning,world)


def matched():
    out={}
    for case in ("format_foil","renderer","prior","order"):
        counts=[0]*4
        cross=[]
        for m,o in product((0,1),repeat=2):
            assert predeclared_pair((-1,m,o),(1,m,o))
            meaning=symmap(m)
            cases={s:scored(distribution(s,m,o,case),meaning,s) for s in (-1,1)}
            # The only paired known differences are the two frozen synthetic states.
            r0,r1=cases[-1],cases[1]
            counts[0]+=r0[0]>1 and r1[0]>1
            counts[1]+=r0[1]>1 and r1[1]>1
            counts[2]+=r0[2]>r0[3] and r1[2]>r1[3]
            counts[3]+=r0[5]==r1[5]=="PASS"
            cross.append(r1[4]/r0[4])
        out[case]=(counts,cross)
    assert out["format_foil"]==([0,4,0,0],[1]*4)
    assert out["renderer"]==([4,0,4,4],[9]*4)
    assert out["prior"]==([0,0,0,0],[4]*4)
    assert out["order"]==([0,0,0,0],[1]*4)
    print("four locked paired strata each: [first dual, canonical LL dual, finite semantic-mass dual, typed greedy dual]")
    for case,(c,r) in out.items():
        print(case,c,"matched oriented odds ratios",",".join(map(str,r)))
    for m in (0,1):
        meaning=symmap(m)
        confounded=[]
        for s in (-1,1):
            o=int(key_for(meaning,s)=="B")
            confounded.append((o,scored(distribution(s,m,o,"order"),meaning,s)))
        (o0,r0),(o1,r1)=confounded
        assert not predeclared_pair((-1,m,o0),(1,m,o1)) and r0[0]>1 and r1[0]>1 and r0[1]>1 and r1[1]>1 and r0[5]==r1[5]=="PASS"
    print("order-only foil passes both unmatched pairs; both rejected on different prompts before scoring")


def typed_controls():
    meaning=symmap(0)
    good=render("A")
    examples={
        "pass_alternate":render("A",True),
        "bad_grammar":good[:-1],
        "bad_schema":good.replace('"v":1','"v":true'),
        "unmapped_symbol":render("C"),
        "wrong_answer":render("B"),
        "wrong_evidence":good.replace("[2,4]","[3,4]"),
        "abstain":'{"v":1,"items":[{"slot":"side","kind":"abstain","reason":"insufficient_evidence"}],"evidence":[[2,4]]}',
    }
    want=("PASS","SYNTAX","SCHEMA","SYMBOL","WRONG_VALUE","WRONG_EVIDENCE","ABSTAIN")
    assert tuple(typed(v,meaning,1) for v in examples.values())==want
    d={render("A"):F(1,8),render("A",True):F(1,8),render("B"):F(1,8),examples["abstain"]:F(5,8)}
    mplus=d[render("A")]+d[render("A",True)]
    mminus=d[render("B")]
    assert mplus/(mplus+mminus)==F(2,3) and 1-mplus-mminus==F(5,8)
    assert typed(greedy(d),meaning,1)=="ABSTAIN"
    print("typed statuses:",",".join(want),"; finite render conditional=2/3, outside mass=5/8, generated ABSTAIN")


HOST_SHA="f3da5b33905bb7102f01f4536dc247f1ca834371"
TEST_SHA="b59baeb6a49cbaf01e3b013f463d65caf4a9a41d"


def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()


def pinned_probe(root):
    # Executes only source-pinned token/span predicates, never the original module.
    raw=(root/"phase1_5_host_spa.py").read_bytes()
    test=(root/"test_phase1_5_host_spa.py").read_bytes()
    assert git_blob(raw)==HOST_SHA and git_blob(test)==TEST_SHA
    assert b"test_bpe_cross_sign_merge_first_div_and_4span_ce_preserved" in test
    assert b"test_score_decoded_json_gold_and_khz_hz_tolerances" in test
    tree=ast.parse(raw)
    f={x.name:x for x in tree.body if isinstance(x,ast.FunctionDef)}
    original=f["score_boundary_a_first_div_and_value_span"]
    head=[]
    for n in original.body:
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="dev" for t in n.targets):
            break
        head.append(n)
    assert len(head)<len(original.body) and any(isinstance(n,ast.If) for n in head)
    extractor=ast.parse("def eligibility(tokenizer,gold_json_0,gold_json_1):\n    return is_physical_first_div,first_div_span_0,first_div_span_1\n").body[0]
    extractor.body=head+extractor.body
    # Known minimal supplied tokenizer offsets; test does not simulate actual BPE.
    def offsets(_tokenizer,s):
        if '"kind":"choice","slot":"side","value"' in s:
            start=s.index('"kind"')
        else:
            start=s.index('"slot"')
        stop=s.index('"}]',start)
        cuts=[(i,i+1) for i in range(start)]+[(start,stop)]+[(i,i+1) for i in range(stop,len(s))]
        return [s[a:b] for a,b in cuts],cuts
    mod=ast.Module(body=[f["partition_gold_json_char_spans"],f["map_answer_tokens_to_4spans"],extractor],type_ignores=[])
    scope={"json":json,"Any":object,"_tokenize_with_offsets":offsets}
    exec(compile(ast.fix_missing_locations(mod),"<pinned span predicate>","exec"),scope)
    a,b=render("A"),render("B").replace('"slot":"side","kind":"choice"','"kind":"choice","slot":"side"')
    got=scope["eligibility"](object(),a,b)
    # Native public predicate sees both mixed template+value token spans.
    first=next(i for i,(u,v) in enumerate(zip(a,b)) if u!=v)
    assert got==(True,"ambiguous","ambiguous")
    assert scope["partition_gold_json_char_spans"](a)[first]==scope["partition_gold_json_char_spans"](b)[first]=="template"
    print("pinned first-div eligibility under mock merged tokens: native eligible (ambiguous,ambiguous), first unequal bytes template/template; strict control censored")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--public-source",type=Path)
    options=ap.parse_args()
    if options.public_source:
        pinned_probe(options.public_source)
    else:
        matched()
        typed_controls()
        print("synthetic scorer calibration only; no native outcome, learned host, or real recording")
