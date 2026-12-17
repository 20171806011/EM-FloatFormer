#!/usr/bin/env python3
import collections, concurrent.futures, json, random, re, sys, urllib.request

ARM=("raw","receipt","receipt_decoy","checked","false_receipt","decoy_only","erased")
def verified(lines, ident, rx1, rx2):
    relevant = []
    for line in lines:
        head, sep, tail = line.partition(" | ")
        if sep and head == f"Window {ident}" and tail.startswith("RX"):
            pairs = re.findall(r"RX([1-4])=(-?\d+)", tail)
            if len(pairs) == 4 and len({k for k,v in pairs}) == 4:
                relevant.append({int(k):int(v) for k,v in pairs})
    if len(relevant) != 1:
        return "INSUFFICIENT"
    a,b=relevant[0][rx1],relevant[0][rx2]
    return "INSUFFICIENT" if a==b else f"RX{rx1 if a>b else rx2} | {abs(a-b)}"

def items():
    rng=random.Random(14906728)
    cases=[]
    for i in range(64):
        j,k=((1,2),(2,3),(3,4),(1,4))[i%4]
        rx1,rx2=(j,k) if i//4%2==0 else (k,j)
        win,lose=(rx1,rx2) if i//8%2==0 else (rx2,rx1)
        gap=rng.randrange(2,45)
        lo=rng.randrange(-104,-65); hi=lo+gap
        vals={q:rng.randrange(-125,-25) for q in range(1,5)}
        vals[win]=hi; vals[lose]=lo
        n=rng.randrange(10,99)
        ident=f"W{n}{'K' if i//16%2 else 'M'}"
        decoy=f"W{n}{'M' if ident.endswith('K') else 'K'}"
        # One of these tokens may be the same RX pair, but the window is wrong.
        fakegap=2+(gap-1)%43
        assert fakegap != gap
        read=lambda w,a,b:f"Window {w} | stronger RX{a} | difference {b} units."
        receipt=read(ident,win,gap); wrong=read(ident,lose,fakegap)
        other=read(decoy,lose,fakegap)
        raw='Window '+ident+' | '+', '.join(f'RX{q}={vals[q]}' for q in range(1,5))+'.'
        question=(f"At window {ident}, compare RX{rx1} and RX{rx2}. "
                  "Which receiver is stronger, and by how many units?")
        correct=f"RX{win} | {gap}"; false=f"RX{lose} | {fakegap}"
        materials={
            "raw":[raw], "receipt":[receipt], 
            "receipt_decoy":[receipt,other] if i%2 else [other,receipt],
            "checked":[receipt,raw] if i%2 else [raw,receipt],
            "false_receipt":[wrong,raw] if i%2 else [raw,wrong],
            "decoy_only":[other], "erased":[],
        }
        for arm in ARM:
            evidence=materials[arm]
            expected=correct if arm not in ("decoy_only","erased") else "INSUFFICIENT"
            guard=verified(evidence, ident, rx1, rx2)
            body=(f"Question: {question}\n\nEvidence:\n"
                  +( '\n'.join(evidence) if evidence else '(none)' ))
            cases.append(dict(id=i,arm=arm,body=body,expected=expected,false=false,guard=guard))
    return cases

SYSTEM=("Answer from the evidence for the exact window in the question. "
        "Ignore other windows. A comparison receipt gives the stronger receiver and the positive difference. "
        "If the original signed receiver readings are present, they override a conflicting receipt; "
        "the larger signed number is stronger. If there is no applicable evidence, reply INSUFFICIENT. "
        "Give exactly one line, in the form RX<number> | <positive integer>, or INSUFFICIENT. "
        "Do not add any other text.")

def request(case):
    url=sys.argv[1].rstrip("/")+"/v1/chat/completions"
    req=urllib.request.Request(url,data=json.dumps({
        "messages":[{"role":"system","content":SYSTEM},{"role":"user","content":case["body"]}],
        "max_tokens":20,"temperature":0,"seed":173,"stream":False
    }).encode(),headers={"Content-Type":"application/json"})
    with urllib.request.urlopen(req,timeout=150) as r:
        j=json.load(r)
    return {**case,"answer":j["choices"][0]["message"]["content"].strip()}

def summary(rows):
    out={}
    for arm in ARM:
        subset=[r for r in rows if r["arm"]==arm]
        s=collections.Counter(n=len(subset))
        for r in subset:
            got,expected=r["answer"],r["expected"]
            s["strict"]+=got==expected
            s["guard"]+=r["guard"]==expected
            s["guard_abstained"]+=r["guard"]=="INSUFFICIENT"
            s["abstained"]+=got=="INSUFFICIENT"
            s["false_result"]+=got==r["false"]
            answer=re.fullmatch(r"(RX[1-4])\s*\|\s*(\d+)",got)
            truth=re.fullmatch(r"(RX[1-4]) \| (\d+)",expected)
            s["format"]+=answer is not None or got=="INSUFFICIENT"
            s["winner"]+=bool(answer and truth and answer[1]==truth[1])
            s["gap"]+=bool(answer and truth and int(answer[2])==int(truth[2]))
        out[arm]=dict(s)
    return out

if __name__=="__main__":
    if sys.argv[1]=="offline":
        rows=[json.loads(l) for l in open(sys.argv[2])]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            rows=list(pool.map(request,items()))
        with open(sys.argv[2],"w") as out:
            for row in rows: print(json.dumps(row,sort_keys=True),file=out)
    print(json.dumps(summary(rows),indent=2))
