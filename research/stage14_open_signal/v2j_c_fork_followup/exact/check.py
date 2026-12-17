#!/usr/bin/env python3
"""Single-process Linux finite-state and exact rational controls; no models or network."""
import sys, os, resource
if not __debug__:
    raise RuntimeError("Do not disable assertions.")
caps = [2_999_984_128] + [n for n in resource.getrlimit(resource.RLIMIT_AS)
                         if n != resource.RLIM_INFINITY]
resource.setrlimit(resource.RLIMIT_AS,(min(caps),min(caps)))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
assert len(os.sched_getaffinity(0))==1

from collections import deque, Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
PRIOR="d6a42a06b113592acc2d8117a3aa9a505ff0e7e343c80557c9ce9f52c8f9829e"
CASES=("clean","chunk_BF16","chunk_FP32","copy_bad_K","copy_bad_H","alias_K",
       "alias_K_reverse","alias_H","alias_both_flip","alias_quiet","alias_dead_H",
       "same_token","delayed","invisible","ambient")
QUESTIONS="AB"
ORDERS=("AB","BA")
P_BY_NAME={"chunk_BF16":8,"chunk_FP32":24}
COLUMNS=("G","Gt","K","H","Share","L","T","I","Ks","Hs","End","Env","Post","Probe")

def encode(v):
    if isinstance(v,F):
        return str(v)
    if isinstance(v,(tuple,list)):
        return [encode(t) for t in v]
    if isinstance(v,dict):
        return {str(k):encode(t) for k,t in v.items()}
    return v

def rne(x,p):
    """Exact binary RNE for the normal inputs and exact zeros in these examples."""
    x=F(x)
    if x<0:
        return -rne(-x,p)
    if not x:
        return F(0)
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if F(2)**e>x:
        e-=1
    assert -126<=e<=126 and p in (8,24)
    ulp=F(2)**(e+1-p)
    div=x/ulp
    a,b=divmod(div.numerator,div.denominator)
    assert 2*b!=div.denominator, "examples deliberately avoid half-way cases"
    return (a+int(2*b>div.denominator))*ulp

def terms(p,q):
    scale=1<<p
    out=(F(scale),F(3,4),F(-scale+(q=="B")))
    assert all(rne(x,p)==x for x in out)
    return out

def packed(p,q):
    a,b,c=terms(p,q)
    return rne(a+rne(b+c,p),p)

def source(case):
    # Each component has its own independently mutable storage cell.
    if case in P_BY_NAME:
        p=P_BY_NAME[case]
        a,b,_=terms(p,"A")
        k=rne(a+b,p)
    else:
        k=1
    return [[k],[1]]

def snap(s):
    return (s[0][0],s[1][0])

def restore(case,root):
    branch=[[t[0]] for t in root]
    if case=="copy_bad_K":
        branch[0][0]=0
    if case in ("copy_bad_H","same_token","delayed","invisible"):
        branch[1][0]=0
    if case in ("alias_K","alias_K_reverse","alias_both_flip","alias_quiet"):
        branch[0]=root[0]
    if case in ("alias_H","alias_dead_H"):
        branch[1]=root[1]
    return branch

def challenge(case):
    # Disposable synthetic clones ONLY. Never mutate a real runtime state in this test.
    for i in (0,1):
        s=source(case)
        b=restore(case,s)
        old=snap(s)
        b[i][0]+=17
        if snap(s)!=old:
            return 1
    return 0

def bit(b):
    assert b in (0,1)
    return (2*b-1,0)

def step(case,s,env,q):
    k,h=s
    if case=="delayed":
        z=bit(h[0]==2)
        h[0]=min(2,h[0]+1)
        return z
    if q=="C":
        return bit(1)
    if case in P_BY_NAME:
        p=P_BY_NAME[case]
        k[0]=rne(k[0]+terms(p,q)[2],p)
        return (k[0],F(1,2))
    if case in ("alias_quiet","invisible"):
        return bit(1)
    if case=="same_token":
        return (1+h[0],0) if q=="A" else bit(1)
    if case=="alias_dead_H":
        if q=="A":
            h[0]^=1
        return bit(1)
    if case=="ambient":
        if q=="A":
            env[0]^=1
            return bit(1)
        return bit(env[0])
    if case=="alias_both_flip":
        z=bit(k[0])
        k[0]^=1
        return z
    if case=="alias_K_reverse":
        q="B" if q=="A" else "A"
    if case=="alias_H":
        k,h=h,k
    if q=="A":
        z=bit(h[0])
        k[0]^=1
        return z
    return bit(k[0])

def token(logits):
    assert logits[0]!=logits[1]
    return int(logits[1]>logits[0])

def baseline(case,q):
    fresh=source(case)
    env=[1]
    z=step(case,fresh,env,q)
    post=snap(fresh)
    probe=step(case,fresh,env,"C")
    full=(packed(P_BY_NAME[case],q),F(1,2)) if case in P_BY_NAME else z
    return {"packed":full,"split":z,"post":post,"probe":probe}

def isolated(case,q):
    s=source(case)
    env=[1]
    branch=restore(case,s)
    pre=snap(branch)
    z=step(case,branch,env,q)
    post=snap(branch)
    c=step(case,branch,env,"C")
    return {"restored":pre,"score":z,"post":post,"probe":c}

def paired(case,order):
    root=source(case)
    env=[1]
    trace=[]
    for q in order:
        b=restore(case,root)
        pre=snap(b)
        z=step(case,b,env,q)
        trace.append({"q":q,"clone_before":pre,"z":z,"clone_after":snap(b),
                      "root_after":snap(root),"ambient_after":env[0]})
    return trace

def label(condition):
    return "".join(q for q in QUESTIONS if condition(q)) or "-"

def matrix_row(case):
    original=snap(source(case))
    base={q:baseline(case,q) for q in QUESTIONS}
    one={q:isolated(case,q) for q in QUESTIONS}
    both={order:paired(case,order) for order in ORDERS}
    for order,seq in both.items():
        assert seq[0]["z"]==one[order[0]]["score"]
    def wrong_pre(i):
        return int(any(one[q]["restored"][i]!=original[i] for q in QUESTIONS))
    def source_touched(i):
        return int(any(seq[0]["root_after"][i]!=original[i] for seq in both.values()))
    def isolated_wrong(q):
        return one[q]["score"]!=base[q]["split"]
    interference=",".join(order for order in ORDERS if
        both[order][1]["z"]!=one[order[1]]["score"]) or "-"
    row=[
        case,
        label(lambda q:base[q]["packed"]!=base[q]["split"]),
        label(lambda q:token(base[q]["packed"])!=token(base[q]["split"])),
        wrong_pre(0),wrong_pre(1),challenge(case),label(isolated_wrong),
        label(lambda q:token(one[q]["score"])!=token(base[q]["split"])),
        interference,source_touched(0),source_touched(1),
        int(any(seq[1]["root_after"]!=original for seq in both.values())),
        int(any(seq[0]["ambient_after"]!=1 for seq in both.values())),
        int(any(one[q]["post"]!=base[q]["post"] for q in QUESTIONS)),
        label(lambda q:not isolated_wrong(q) and one[q]["probe"]!=base[q]["probe"])
    ]
    assert len(row)==len(COLUMNS)+1
    traces={"root":original,"base":base,"isolated":one,"pairs":both}
    return row,traces

def matrix():
    rows,raw=[],{}
    for case in CASES:
        row,traces=matrix_row(case)
        rows.append(row)
        raw[case]=traces
    def signatures(case):
        t=raw[case]
        return ([t["isolated"][q]["score"] for q in QUESTIONS],
                [[e["z"] for e in t["pairs"][o]] for o in ORDERS])
    assert signatures("alias_K")==signatures("alias_H")==signatures("ambient")
    assert signatures("clean")==signatures("alias_quiet")==signatures("alias_dead_H")
    for name,p in P_BY_NAME.items():
        fresh=raw[name]["base"]
        assert [fresh[q]["packed"][0] for q in QUESTIONS]==[1,2]
        assert [fresh[q]["split"][0] for q in QUESTIONS]==[0,1]
        assert [sum(terms(p,q)) for q in QUESTIONS]==[F(3,4),F(7,4)]
    return {"columns":COLUMNS,"rows":rows,"traces":raw}

def partitions(n):
    """All canonical visible partitions, encoded by restricted growth strings."""
    def extend(p):
        if len(p)==n:
            yield p
        else:
            for c in range(max(p)+2):
                yield from extend(p+(c,))
    return list(extend((0,)))

def refine(n,b,T,Y,P,pairs):
    """Independent algorithm 1: Moore/Mealy refinement; return first split depths."""
    colors=P
    first={pair:0 for pair in pairs if P[pair[0]]!=P[pair[1]]}
    steps=0
    while True:
        ids={}
        next_colors=[]
        for s in range(n):
            key=(P[s],)+tuple((Y[j],colors[T[j]]) for j in range(s*b,(s+1)*b))
            next_colors.append(ids.setdefault(key,len(ids)))
        nxt=tuple(next_colors)
        if nxt==colors:
            break
        assert len(ids)>len(set(colors))
        steps+=1
        for i,j in pairs:
            if nxt[i]!=nxt[j] and (i,j) not in first:
                first[i,j]=steps
        colors=nxt
        assert steps<=n-len(set(P))
    return first,colors,steps

def distance(b,T,Y,P,start):
    """Independent algorithm 2: pair graph BFS. None means no witness at any depth."""
    if P[start[0]]!=P[start[1]]:
        return 0
    todo=deque([(start,0)])
    seen={start}
    while todo:
        (i,j),d=todo.popleft()
        for a in range(b):
            ia,ja=b*i+a,b*j+a
            u,v=T[ia],T[ja]
            if Y[ia]!=Y[ja] or P[u]!=P[v]:
                return d+1
            if u!=v:
                e=(min(u,v),max(u,v))
                if e not in seen:
                    todo.append((e,d+1))
                    seen.add(e)
    return None

def enumerate_group(n,b):
    pairs=tuple(combinations(range(n),2))
    ps=partitions(n)
    output_choices=list(product(range(2),repeat=n*b))
    n_machines=n_pairs=0
    finite_same=never_same=violations_if_root_only=0
    max_visible,max_root=Counter(),Counter()
    by_obs=Counter()
    bit_counts=Counter()
    for T in product(range(n),repeat=n*b):
        for Y in output_choices:
            out_dist={pair:distance(b,T,Y,(0,)*n,pair) for pair in pairs}
            for P in ps:
                m=max(P)+1
                n_machines+=1
                by_obs[m]+=1
                first,C,depth=refine(n,b,T,Y,P,pairs)
                assert depth==max(first.values(),default=0)
                assert depth<=n-m
                fibres={}
                for s in range(n):
                    fibres.setdefault(P[s],set()).add(C[s])
                size=max(map(len,fibres.values()))
                bit_counts[(size-1).bit_length()]+=1
                for pair in pairs:
                    n_pairs+=1
                    d=distance(b,T,Y,P,pair)
                    assert d==first.get(pair)
                    if d==0:
                        continue
                    if d is None:
                        never_same+=1
                    else:
                        finite_same+=1
                        assert d<=n-m
                        max_visible[m]=max(d,max_visible[m])
                    dr=out_dist[pair]
                    if dr is not None:
                        assert d is not None and d<=dr<=n-1
                        max_root[m]=max(dr,max_root[m])
                        violations_if_root_only+=int(dr>n-m)
    count=n**(n*b)*2**(n*b)*len(ps)
    assert n_machines==count
    for m in range(1,n):
        assert max_visible[m]==n-m and max_root[m]==n-1
    return {"N":n,"alphabet":b,"canonical_partitions":len(ps),"machines":count,
            "pair_comparisons":n_pairs,"finite_same_start":finite_same,
            "never_distinguished_same_start":never_same,
            "would_break_N_minus_m_if_projection_only_at_start":violations_if_root_only,
            "longest_every_step_by_m":dict(max_visible),"longest_start_only_by_m":dict(max_root),
            "machine_counts_by_m":dict(by_obs),"unrestricted_auxiliary_bit_histogram":dict(bit_counts)}

def tight_chains():
    count=0
    for n in range(2,65):
        T=tuple(min(i+1,n-1) for i in range(n))
        Y=tuple(int(i==n-1) for i in range(n))
        assert distance(1,T,Y,(0,)*n,(0,1))==n-1
        for m in range(1,n):
            P=tuple(max(0,i-(n-m)) for i in range(n))
            assert len(set(P))==m and P[0]==P[1]
            assert distance(1,T,Y,P,(0,1))==n-m
            count+=1
    T,Y,P=(1,2,2),(0,0,1),(0,0,0)
    assert len(set(Y))==2
    first,C,depth=refine(3,1,T,Y,P,tuple(combinations(range(3),2)))
    assert first[0,1]==depth==2 and len(set(C))==3
    return {"n_range":[2,64],"tight_N_m_pairs":count,"delayed_classes_one_token":2,
            "delayed_classes_unbounded":3,"delayed_bits_one_token":1,"delayed_bits_unbounded":2}

def write_budget():
    # -1 is an unreachable label; all other words must admit all three destinations.
    def works(words,bits):
        if not {0,1,2}.issubset(set(words)):
            return False
        for i,s in enumerate(words):
            if s<0:
                continue
            targets={s}|{words[i^(1<<d)] for d in range(bits)}
            if not {0,1,2}.issubset(targets):
                return False
        return True
    checked=feasible=0
    for labels in product(range(-1,3),repeat=4):
        checked+=1
        feasible+=int(works(labels,2))
    assert checked==256 and feasible==0
    cycle=(0,1,3,7,6,4)
    colors=[-1]*8
    for i,v in enumerate(cycle):
        colors[v]=i%3
        assert (v^cycle[i-1]).bit_count()==1
    assert works(colors,3)
    return {"two_bit_partial_colorings":checked,"feasible":feasible,
            "three_bit_cycle_words":[format(w,"03b") for w in cycle],
            "three_bit_cycle_classes":[colors[w] for w in cycle],
            "unrestricted_bits":2,"one_flip_with_redundant_labels":3}

def ordered_budget(n,repeats=False):
    labels=range(n)
    directions=tuple((i,j) for i in labels for j in labels if repeats or i!=j)
    d=len(directions)
    total=1<<d
    fully_covering=[]
    for selected in range(total):
        survivors=sum(1 for faulty in range(1,total) if not (faulty&selected))
        assert survivors==(1<<(d-selected.bit_count()))-1
        if not survivors:
            fully_covering.append(selected)
    assert fully_covering==[total-1]
    return {"queries":n,"repeats":repeats,"necessary_ordered_executions":d,
            "test_subsets":total,"nonempty_fault_subsets":total-1,
            "fully_covering_test_subsets":len(fully_covering)}

def run():
    observations=matrix()
    universe=[enumerate_group(n,b) for n,b in ((2,2),(3,2),(4,1))]
    total=sum(g["machines"] for g in universe)
    assert total==295232
    return {"schema":"C-fork-independent-v1","diagnostics":observations,"finite":universe,
            "total_machines":total,"chains":tight_chains(),"write_budget":write_budget(),
            "ordered_budget":[ordered_budget(2),ordered_budget(3),ordered_budget(2,True)]}

def check_prior(result):
    raw=(ROOT/"prediction.json").read_bytes()
    assert sha256(raw).hexdigest()==PRIOR
    assert (ROOT/"PRIOR.sha256").read_text()==PRIOR+"  prediction.json\n"
    prior=json.loads(raw)
    actual=result["diagnostics"]
    assert tuple(prior["columns"])==actual["columns"]
    assert len(actual["rows"])==len(prior["rows"])
    discrepancies=[]
    for row,expected in zip(actual["rows"],prior["rows"]):
        assert row[0]==expected[0]
        for field,a,e in zip(COLUMNS,row[1:],expected[1:]):
            if a!=e:
                discrepancies.append([row[0],field,e,a])
    extra=prior["additional_predictions"]
    assert [g["machines"] for g in result["finite"]]==extra["machine_counts"]
    assert result["total_machines"]==extra["total"]
    result["prediction_check"]={"prior_sha256":PRIOR,"matrix_cells":len(actual["rows"])*len(COLUMNS),
                                "mismatches":discrepancies}
    return discrepancies

def main():
    if sys.argv[1:] not in ([],["--emit"]):
        raise SystemExit("usage: python3 -I -B -S check.py [--emit]")
    data=run()
    mismatches=check_prior(data)
    encoded=(json.dumps(encode(data),ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
    if sys.argv[1:]:
        sys.stdout.buffer.write(encoded)
    else:
        assert (ROOT/"observed.json").read_bytes()==encoded
        expected={"README.md","THEOREMS.md","check.py","prediction.json","PRIOR.sha256","observed.json"}
        for line in (ROOT/"SHA256SUMS").read_text().splitlines():
            digest,name=line.split("  ",1)
            assert name in expected
            expected.remove(name)
            assert sha256((ROOT/name).read_bytes()).hexdigest()==digest
        assert not expected
        print("PASS: 6/6 payload hashes and byte-identical observed.json")
        print("prior matrix:",data["prediction_check"])
        print("machines:",data["total_machines"],"pair comparisons:",
              sum(g["pair_comparisons"] for g in data["finite"]))
        print("chains:",data["chains"])
        print("one-flip:",data["write_budget"])
    if mismatches:
        raise SystemExit(str(mismatches))

if __name__=="__main__":
    main()

