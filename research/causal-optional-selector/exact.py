"""Integer-only checks for the optional-probe theorem (Python >= 3.10)."""
from collections import Counter
from fractions import Fraction as Q
from json import dumps

if not __debug__:
    raise SystemExit("enable assertions")

G = (24,13,11,10,5,9,6,7,14,17,49,33,16,32,15,48)
P = frozenset((0,15,48,63))
HIT = frozenset(g^24 for g in P)
N, J, CAP = 2**19, 2**15, 2**27


def span(cols):
    s = {0}
    for g in cols:
        s |= {x ^ g for x in s}
    return frozenset(s)


def parity(x):
    return x.bit_count() & 1


def fibres():
    # Independent one-row enumeration; the full U has three independent rows.
    out=Counter()
    for t in range(64):
        type_id=0 if t in P else 1 if t in HIT else 2
        for flip in (0,1):
            target=t ^ (24*flip)
            singular=target in P
            assert singular == ((type_id,flip) in ((0,0),(1,1)))
            acts=Counter((parity(u&target),parity(u&15),parity(u&48)) for u in range(64))
            assert len(acts)==(4 if singular else 8)
            assert set(acts.values())==({16} if singular else {8})
            out[(type_id,flip, len(acts)**3)] += 1
    assert 8**3 < 2**18//64
    return [[*k,v] for k,v in sorted(out.items())]


def actual_schedule():
    # Check both trigger eligibility and every linear update along the prefix.
    assert set(G[:14]) == set(G)-P and len(set(G))==16
    assert len(span(G))==len(span(G[1:]))==64
    prev={0:(0,span(G))}
    profile=[]
    moves=0
    for i in range(15):
        H=span(G[i:])
        rank=len(H).bit_length()-1
        bits=i+3*rank+3*(rank<6)
        assert bits<=26
        if i:
            nxt={}
            for a,(q,before) in prev.items():
                for v in (0,1):
                    z=q ^ (v*G[i-1])
                    after=span(tuple(H)+(z,))
                    assert after<=before
                    nxt[a+(v<<(i-1))]=z,after
                    moves+=1
            prev=nxt
        profile.append([rank,bits])
    assert set(H)==P and moves==32766 and len(prev)==2**14
    counted=Counter()
    tested=0
    acted=0
    for a,(q,retained) in prev.items():
        buy=q in HIT
        if buy:
            acted+=1
            assert 24 in retained
        for j in range(4):
            t=q ^ ((j&1)*15) ^ ((j>>1)*48)
            assert t in retained and ((t in HIT)==buy)
            category=0 if t in P else 1 if t in HIT else 2
            counted[category,a&1]+=1
            # Counterfactual compulsory-slot changes.  The other five mandatory
            # slots (15,48 and three raw b's) do not affect the purchase predicate.
            if buy:
                for g in G:
                    assert ((t^g) in HIT)==(g in P)
                    tested+=1
                for extra in range(4):
                    s=(a&1)+extra.bit_count()
                    flip=(s>=2)!=(a&1)
                    target=t ^ (24*flip)
                    assert target in retained and (target in P)==flip
    assert counted==Counter({(j,h): (2048 if j<2 else 28672)
                               for j in range(3) for h in range(2)})
    assert acted==1024 and tested==65536
    return dict(ranks_bits=profile,trigger_prefixes=acted,moves=moves,
                by_category_and_first_bit=[[*k,v] for k,v in sorted(counted.items())],
                selector_interventions=tested,required_before_purchase=14)


def bsc():
    # First, majority-equal and majority-flipped weights from direct noisy paths.
    rows=[]
    for first in range(2):
        for s2 in range(2):
            for s3 in range(2):
                votes=first+s2+s3
                h=int(votes>=2)
                weights=[3**(3-sum(z!=p for z in (first,s2,s3))) for p in (h,1-h)]
                assert weights==([27,1] if votes in (0,3) else [9,3])
                rows.append([first,s2,s3,int(first!=h),*weights])
    for h in range(2):
        assert sum(r[-2]+r[-1] for r in rows if r[0]==h)==64
        assert sum(r[-1] for r in rows if r[0]==h and not r[3])==7
    return rows


def prices():
    # The per-physical-name bound is affine in calibration mass n, so
    # the two bin endpoints suffice for all splittings of every U cell.
    contracts=[(48,16,(16,)),(27,1,(3,16,24)),(9,3,(3,16,24))]
    checks=0
    for H,L,prices in contracts:
        for price in prices:
            assert L<=price<=7*H
            for cost,maxn in ((0,1),(L,8),(H,8),(H+L,512)):
                for n in (0,maxn):
                    assert (n-8)*price<=7*n*(cost-L)
                    checks+=1
    for L in (16,3):
        for n in (0,1,8,64,65,512):
            for b in (16,24):
                assert max(0,L*(64-n)*8)>=b*(64-n)
    # Every possible positive old-matrix selection count on a fixed y.
    # Multiply by 448*2^18. A type-2 key could only tie at 4096 matrices;
    # then both observed majorities would force a single triple, size 512.
    U=2**18
    left=[]
    for a in range(1,U+1):
        assert 3*448*a+13*(U-64*a)>6*U
        if 384*a<=6*U and 384*a+13*(U-64*a)<=6*U:
            left.append(a)
        assert 960*a+8*(U-64*a)>6*U
    assert left==[4096] and left[0]>512
    # One integer representative for each pair in a nonrequesting key.
    ok=0
    for m in range(1,65):
        for bonus in (-1,0,1):
            if bonus==1 and m>1 or bonus==0 and m>8:
                continue
            assert 7*m*bonus<=8-m
            ok+=1
    return dict(fractional_endpoint_checks=checks,
                positive_mass_counts=U,tie_before_joint_constraint=left,
                tie_after_joint_constraint=[],integer_bins=ok)


def packing():
    raw=15*J
    E=CAP-64*raw-256*J
    upgrades,rest=divmod(E,7)
    cells=8*upgrades+rest
    assert E==94371840 and (upgrades,rest)==(13481691,3)
    assert upgrades < 64*14*J and cells==8*E//7==107853531
    # In each pair distinguished by b3, the finer partition prevails at b2.
    # Check all nested row codes directly; seven has all eight names.
    for small in range(8):
        for big in range(small,8):
            fine={}
            for v in range(8):
                fine_code=min(big,v)
                coarse_code=min(small,v)
                assert fine.setdefault(fine_code,coarse_code)==coarse_code
            assert len(fine)==big+1
    before=32*raw+7*((upgrades+1)//2)+(rest if upgrades%2==0 else 0)
    assert 2*before<=CAP-256*J+7
    # The two branches are distinguished by paid names, not a remembered wire.
    caps=[[2**23,2**24],[2**23,2**25],[2**24,2**26],
          [2**25,2**20],[2**26,2**21],[before,2**22],
          [64*raw+7*upgrades+rest,256*J]]
    assert all(sum(c)<=CAP for c in caps)
    assert sum(caps[-1])==CAP
    # Positive mass on both trigger categories with every fixed first response.
    assert 2*J*8==N and Q(2*J,N)==Q(1,8)
    # Relaxed integer budget monotonicity, including residues of any name debit.
    for rem in range(7):
        assert 8*(E-rem)//7<=cells-rem
    return dict(E=E,rows=upgrades,remainder=rest,extra_cells=cells,
                caps_ticks_15_to_21=caps)


def comparisons(pack):
    # Direct integer risk accounting by realized transaction:
    # 14J ordinary nonrequests; J selected, with tail weights 1+3+3+0.
    S=16*14*J-Q(pack['extra_cells'],32)+7*J
    floor=16*15*J-Q(CAP-64*N,28)-Q(15*J,7)
    assert S-floor==Q(3,224)
    opt=S/(64*N)
    no=(16*15*J-Q(8*(CAP-64*N)//7,32))/(64*N)
    forced=Q(15*10,16*64)
    mix=(15*no+forced)/16
    assert opt==Q(134367525,2**30)
    assert no==Q(68307237,2**29)
    assert forced==Q(75,512)
    assert mix==Q(1103251755,2**33)
    assert 64*N*no-(floor+Q(15*J,7))==Q(3,112)<Q(45,56)
    assert opt<no<mix<forced
    # Feasibility of an alternative, paid one-bit precommit implementation.
    # Read s1 and the two optional/idle slots first, then fixed B; five
    # charged variants per observed majority, with support always unknown.
    B=(24,5,10,11,13,9,14,15,6,7,17,33,49,16,32,48)
    paid=[]
    for i in range(1,17):
        h=len(span(B[i:])).bit_length()-1
        size=2**(i+3*h-(6-h))*(1+8*(2**(6-h)-1))
        paid.append(5*size)
    paid.extend(5*2**(16+3+j) for j in range(1,4))
    assert max(paid)<CAP
    return dict(mean_extra='1/8',opt=str(opt),skip=str(no),triple=str(forced),
                public_equal_mean=str(mix),idle_gap=str(no-opt),
                paid_feasible_peak_bound=max(paid))


def manual_selector():
    # Reduced three-anchor sensor with one pair. Deliberately let the trigger
    # depend jointly on the old U and two mandatory observations. Check
    # posterior and potential-probe mass both when observed and marginalized.
    counts=[0,0,0]
    for u in range(4):
        row=sum(parity(u&g)<<k for k,g in enumerate([1,2,3]))
        for y in range(16):
            act=parity(u ^ (y&3))
            first=y&1
            weights={}
            for p in range(2):
                original=(y&14)+p
                for extra in range(4):
                    receipt=extra if act else None
                    k=weights.setdefault(receipt,[[0]*32,[0,0]])
                    errors=(p^first)+(extra ^ (3*p)).bit_count()
                    for truth in range(32):
                        enc=(truth&7) | (parity(truth&(24|row))<<3)
                        mass=(1+16*(enc==original))*3**(3-errors)
                        assert mass>0
                        k[0][truth]+=mass
                        k[1][p]+=mass
                        counts[0]+=1
            assert sum(sum(p) for _,p in weights.values())==64*64
            for extra,(w,l) in weights.items():
                h=int(first+extra.bit_count()>=2) if act else first
                H,L=(l[h]//64,l[1-h]//64)
                assert (H,L) in ([(27,1),(9,3)] if act else [(48,16)])
                counts[1]+=1
                z=(y&14)+h
                c=z ^ (parity(z&row)<<3)
                for q in range(32):
                    num=sum(mass*parity(q & truth) for truth,mass in enumerate(w))
                    if q==0:
                        assert num==0
                    elif q>>3 in (1,2):
                        assert 2*num==sum(w)
                    else:
                        sign=parity(c&((q&7) | (8*(q>>3==3))))
                        # Midpoints at 3/4 - 1/16 and 1/4 + 1/16.
                        assert (num*2>sum(w))==bool(sign)
                        approx=11 if sign else 5
                        assert 12*abs(16*num-approx*sum(w))<=16*sum(w)
                    counts[2]+=1
    assert counts==[16384,160,5120]
    return counts


if __name__=='__main__':
    pack=packing()
    print(dumps(dict(fibres=fibres(),schedule=actual_schedule(),bsc=bsc(),prices=prices(),
                packing=pack,risks=comparisons(pack),toy=manual_selector()),
                indent=2,sort_keys=True))
