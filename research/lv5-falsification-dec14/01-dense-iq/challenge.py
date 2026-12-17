"""Custodian-only challenge law and two independent integer raw scans.
No imports here are visible in a reader, main or reference child.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import base64, hashlib, math, random, struct
import numpy as np

N, L, B = 8192, 769, 128
QUESTIONS = ("A","G","B","C")  # G: 2i times A; C: never present
CONDITIONS = ((769,769),)*5 + ((0,0),(750,0),(0,787),(777,779))
DEN = {"twins":(10,60,20), "duration_controls":(4,12,20)}
DOMAIN = b"continuous-analytic-surrogate-v1/locked-civilian-noise/"
def need(c,k):
    if not c:
        raise ValueError(k)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def rng(key,i,scope):
    x=hashlib.sha256(DOMAIN+scope.encode()+b"/"+bytes([i])+key).digest()
    return random.Random(int.from_bytes(x,'little'))

def codebook(r):
    # Stop at first law-admissible code, before any render. No decoder outcome
    # or actual background participates. No draw after MAX_TRIES exhaustion.
    out=[]
    for _ in range(3):
        for attempt in range(64):
            c=[r.choice((-1,1)) for j in range(B)]
            if all(abs(sum(a*b for a,b in zip(c,v[k:]+v[:k])))<=64
                   for v in out+[c] for k in range(int(v is c),B)):
                out.append(c)
                break
        else:
            raise ValueError("CODEBOOK_UNRESOLVED")
    return {q:[v[t%B] for t in range(L)] for q,v in zip(("A","B","C"),out,strict=True)}

def lay_out(law, r, n):
    pos={}
    for name,k in zip(("A","B"),law,strict=True):
        if not k:
            continue
        for _ in range(1024):
            s=r.randint(0,N-max(L,k))
            if all(max(s-b,a-s-k)>1024 for a,b in pos.values()):
                pos[name]=(s,s+k)
                break
        else:
            raise ValueError("SUPPORT_UNRESOLVED")
    for j in range(n):
        k=r.randint(65,384)
        for _ in range(1024):
            s=r.randint(0,N-k)
            if all(max(s-b,a-s-k)>240 for a,b in pos.values()):
                pos["T"+str(j)]=(s,s+k)
                break
        else:
            raise ValueError("DISTRACTOR_UNRESOLVED")
    return pos

def bytes_c64(x,y,scale=1):
    z=np.empty(len(x),dtype="<c8")
    z.real=np.asarray(x)/scale
    z.imag=np.asarray(y)/scale
    return z.tobytes()
def raw_iq(blob,scale):
    x,y=zip(*struct.iter_unpack("<ff",blob))
    xi,yi=([int(v*scale) for v in a] for a in (x,y))
    need(all(v*scale==i for a,b in ((x,xi),(y,yi)) for v,i in zip(a,b)),"NOT_EXACT")
    return xi,yi
def energy(x,y):
    return [u*u+v*v for u,v in zip(x,y,strict=True)]
def ref_bytes(c):
    z=[0]*L
    d={k:bytes_c64(v,z) for k,v in c.items()}
    d["G"]=bytes_c64(z,[2*v for v in c["A"]])
    return d
def ref_laws(refs,rho):
    need(set(refs)==set(QUESTIONS),"MISSING_REF")
    for b in refs.values():
        need(len(b)==L*8 and b[8*B:]==b[:-8*B],"PERIOD")
        scalar=rho({"ref":base64.b64encode(b).decode()})
        need(struct.pack("<d",scalar)==struct.pack("<d",1.),"LEGACY_RHO")
    a,a0=raw_iq(refs['A'],1)
    gx,gy=raw_iq(refs['G'],1)
    need(not any(a0+gx) and gy==[2*x for x in a],"GAUGE")
    cols=[]
    for key in "ABC":
        re,im=raw_iq(refs[key],1)
        need(not any(im) and set(re)=={-1,1},"FAMILY")
        cols.append(tuple(t*re[0] for t in re[:B]))
    need(len(set(cols))==3,"PROPORTIONAL_REFERENCE")
    for i,c in enumerate(cols):
        for j,v in enumerate(cols[:i+1]):
            need(all(abs(sum(u*w for u,w in zip(c,v[k:]+v[:k])))<=64
                     for k in range(int(j==i),B)),"COHERENCE_BOUND")

@dataclass
class Page:
    family:str
    source:int
    raw:bytes
    refs:dict
    windows:dict
    order:tuple

    def target(self,q):
        return self.windows.get("A" if q=="G" else q)

def build(key,rho):
    pages=[]
    for i,law in enumerate(CONDITIONS):
        carrier=codebook(rng(key,i,'code'))
        refs=ref_bytes(carrier)
        ref_laws(refs,rho)
        twins=i<5
        distractors=(i%3) if twins else (0,1,3,2)[i-5]
        pos=lay_out(law,rng(key,i,"layout"),distractors)
        r=rng(key,i,'noise')
        nr,ni=([r.choice((-1,1)) for t in range(N)] for _ in range(2))
        for q,(s,e) in pos.items():
            if q.startswith("T"):
                for t in range(s,e):
                    nr[t]+=r.choice((-8,8)); ni[t]+=r.choice((-8,8))
        for side in range(1+int(twins)):
            p=pos.copy()
            if side: p['A'],p['B']=p['B'],p['A']
            x,y=nr.copy(),ni.copy()
            for q,(s,e) in p.items():
                if q in ("A","B"):
                    for t in range(s,e):
                        val=carrier[q][(t-s)%B]
                        x[t]=val*(x[t]+32); y[t]*=val
            need(min(energy(x,y))>0,"ZERO_BACKGROUND")
            raw=bytes_c64(x,y,32)
            need(raw_iq(raw,32)==(x,y),"NONEXACT_SERIALIZATION")
            order=list(QUESTIONS)
            rng(key,i,"order"+str(side)).shuffle(order)
            page=Page("twins" if twins else "duration_controls",i,raw,refs,p,tuple(order))
            if side:
                prev=pages[-1]
                need(energy(*raw_iq(prev.raw,32))==energy(x,y) and prev.raw!=raw,"TWIN_POWER")
                need(all(prev.target(q)==page.target(t) for q,t in [('A','B'),('B','A')])
                     and prev.refs==page.refs,"SWAP_FAILED")
            pages.append(page)
    need(len(set(sha(p.raw) for p in pages))==len(pages)==14,"DUPLICATE_CAPTURE")
    for kind,(n,h,z) in DEN.items():
        block=[p for p in pages if p.family==kind]
        need(len(block)==n and 2*sum(bool(p.target(q)) for p in block for q in QUESTIONS)==h
             and 8*n-h==z,"DENOMINATOR")
    return pages

def scan_direct(raw,ref):
    # Direct real/imag products over every complete window; int64 no rounding.
    x,y=np.array(raw_iq(raw,32),dtype=np.int64)
    a,b=np.array(raw_iq(ref,1),dtype=np.int64)
    need(len(x)==N and len(a)==L,"RAW_SIZE")
    need(max(abs(x).max(),abs(y).max())<=33 and max(abs(a).max(),abs(b).max())<=2,
         "RAW_INTEGER_DOMAIN")
    re=np.correlate(x,a,'valid')+np.correlate(y,b,'valid')
    im=np.correlate(y,a,'valid')-np.correlate(x,b,'valid')
    e0=np.correlate(x*x+y*y,np.ones(L,dtype=np.int64),"valid")
    e1=int(a@a+b@b)
    return e0.tolist(),(re*re+im*im).tolist(),e1

def scan_periodic(raw,ref):
    # Cross-check: no NumPy, de-gauge, exact prefix energy and six
    # disjoint full periods plus one chip. Python integer comparisons below.
    samples=[(round(x*32),round(y*32)) for x,y in struct.iter_unpack("<ff",raw)]
    chips=[(int(a),int(b)) for a,b in struct.iter_unpack("<ff",ref)]
    d=chips[0]
    seq=[1 if pair==d else -1 for pair in chips]
    need(all((d[0]*s,d[1]*s)==pair for s,pair in zip(seq,chips))
         and seq[B:]==seq[:-B],"REF_INCONSISTENT")
    acc=[0]
    for x,y in samples: acc.append(acc[-1]+x*x+y*y)
    energies=[acc[i+L]-acc[i] for i in range(N-L+1)]
    plus=[i for i,c in enumerate(seq[:B]) if c>0]
    comps=[]
    for v in map(list,zip(*samples)):
        cum=[0]
        for a in v: cum.append(cum[-1]+a)
        block=[2*sum(v[u+j] for j in plus)-cum[u+B]+cum[u] for u in range(N-B+1)]
        comps.append([sum(block[s:s+6*B:B])+v[s+6*B] for s in range(N-L+1)])
    scale=d[0]**2+d[1]**2
    return energies,[scale*(x*x+y*y) for x,y in zip(*comps)],L*scale

def oracle(raw,ref,target):
    data=scan_direct(raw,ref)
    need(data==scan_periodic(raw,ref),"SECOND_SCAN_DISAGREES")
    en,num,eref=data
    maxe=max(en)
    need(maxe>0 and eref>0,"NO_SIGNAL")
    # Python arbitrary-precision integer cross-products, ties retained.
    top=second=None
    allowed=0
    for i,e in enumerate(en):
        if not e or e*4<maxe: continue
        allowed+=1
        if top is None or num[i]*en[top]>num[top]*e:
            top,second=i,top
        elif second is None or num[i]*en[second]>num[second]*e:
            second=i
    need(top is not None and second is not None,"NO_RUNNER")
    score=lambda i:Fraction(num[i],en[i]*eref)
    peak,gap=score(top),score(top)-score(second)
    valid=((top==target[0] and peak>=Fraction(3,4) and gap>=Fraction(1,8))
           if target else peak<Fraction(1,2))
    return bool(valid),peak,gap,allowed

def adjudicate(pages):
    rawstats={}
    ok=True
    for kind in DEN:
        hits=[]; misses=[]; counts=[]; issues=0
        for p in pages:
            if p.family!=kind:
                continue
            for q in QUESTIONS:
                v,pk,gap,n=oracle(p.raw,p.refs[q],p.target(q))
                counts.append(n)
                if not v: issues+=1
                (hits if p.target(q) else misses).append((pk,gap))
        rawstats[kind]={"positive":len(hits),"absent":len(misses),"unresolved":issues,
                        "lag_windows_per_reference":N-L+1,
                        "eligible_total":sum(counts),"eligible_min":min(counts),
                        "eligible_max":max(counts),"positive_peak_min":str(min(s for s,g in hits)),
                        "positive_gap_min":str(min(g for s,g in hits)),
                        "absent_peak_max":str(max(s for s,g in misses))}
        ok=ok and not issues
    return ok,rawstats
