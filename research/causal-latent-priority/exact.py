"""Finite checks for a latent priority and forced replay. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
from json import dumps

if not __debug__:
    raise SystemExit("enable assertions")

A = (24,32,33,48,49,16,17,5,10,11,13,7,14,6,9,15)
B = (24,5,10,11,13,9,14,15,6,7,17,33,49,16,32,48)
C = (24,13,11,10,5,9,6,7,14,17,49,33,16,32,15,48)
P = (15,48)
D = (0,15,48,63)
N = 2**19
assert sorted(A) == sorted(B) == sorted(C) and len(set(A)) == 16 and 0 not in A


def parity(x):
    return x.bit_count() % 2


def span(cols):
    basis = {0}
    for x in cols:
        basis |= {x ^ y for y in basis}
    return frozenset(basis)


def rank(cols):
    return len(span(cols)).bit_length()-1


def cut(i,h):
    return (1 << (i+3*h-(6-h))) * (1+8*((1 << (6-h))-1))


def fixed_geometry():
    # All fixed 11->12 anchor transitions, dropping b charges in the lower bound.
    assert rank(A) == rank(A[1:]) == 6
    hist = Counter()
    for last in combinations(A,5):
        h11 = rank(last)
        assert not (h11<=3 and set(D) <= span(last))
        for x in last:
            four = tuple(y for y in last if y != x)
            if h11 >= 4:
                assert cut(11,h11) > 2**25
                hist['posterior_overflow'] += 1
                continue
            assert rank(four) == 3
            widths = []
            for g in P:
                h = rank(four+(g,))
                widths.append(cut(12,h))
                # Recount by enumerating 64 possible prefix sums before reducing
                # modulo the retained space, not by the quotient-size formula.
                costs = [8**rank(four+(g,z)) for z in range(64)]
                assert max(costs) <= 32768
                assert sum(costs) * (2**12//64) == widths[-1]
            hist[sum(widths)//2] += 1
    assert sum(hist.values()) == 21840
    best = min(x for x in hist if isinstance(x,int))
    gap = Q(8*(best-2**25),7*2**12*32768)
    assert best == 59899904 and gap == Q(201,896)
    # Local exact lower if at least one label is needed for an unknown 8-way fibre.
    for k in range(1,9):
        best_case_bad = 0 if k==8 else 9-k
        assert 8*(8-k)<=7*best_case_bad
    return dict(transitions={str(k):v for k,v in hist.items()}, loss=str(gap))


def profiles():
    out = {}
    for key,order,protected,limit in [('A',A,(15,),25),('B',B,(48,),25),('C',C,P,26)]:
        tab = []
        for i in range(17):
            h = rank(order[i:]+protected)
            bits = i + 3*h + 3*(h<6)
            assert bits <= limit
            if key=='B' and 8<=i<=15:
                assert bits <= 24 and 127+8<=256
            tab.append([h,bits,cut(i,h)])
        if order==C:
            assert max(x[2] for x in tab)==52428800
        out[key]=tab
    return out


def switched():
    # Exhaustively check linear recoverability, not individual U evaluations:
    # on each extension, every new direction must lie in the previous span.
    # bit i equals the i-th physical anchor receipt in route order; bit 0 is h.
    basic, special, extra, transitions = 0,0,0,0
    for h,order in enumerate((A,B)):
        lead,other = P[h],P[1-h]
        prev = {0:(0,span(A))}
        hist = Counter()
        for i in range(1,17):
            H = span(order[i:]+(lead,))
            nxt = {}
            for a,(q,R) in prev.items():
                for v in ((h,) if i==1 else (0,1)):
                    u = a | (v << (i-1))
                    z = q ^ (order[i-1]*v)
                    # If the hidden extra action is needed, preserve it as
                    # soon as the designated mixed string's special prefix holds.
                    bonus = h==1 and i>=8 and (u & 255)==3
                    L = span(tuple(H)+(other if z in H else z,))
                    assert L <= R
                    if bonus:
                        assert z not in span(tuple(H)+(other,))
                        L2 = span(tuple(L)+(other,))
                        assert L2 <= R
                        L = L2
                    nxt[u] = z,L
                    transitions += 1
                    if i==16:
                        assert z in L and lead in L
                        assert (other in L)==(z in D or bonus)
                        hist[z]+=1
                        if bonus:
                            extra+=1
                        elif z in D:
                            special+=1
                        else:
                            basic+=1
            prev = nxt
        assert set(hist)==set(range(64)) and set(hist.values())=={512}
    assert transitions==131070 and special==4096 and extra==256
    assert extra*8*448==N//32*56
    assert (2**21+extra*448)*4<2**24
    return dict(prefix_edges=transitions,plane_anchor_assignments=special,
                promoted_assignments_one_mixed_string=extra,ordinary_remaining=basic)


@lru_cache(None)
def block_dp(h,l,shape='ordinary'):
    """Relax only the compatibility between distinct address bins.
    Max weighted numerator for n=64 physical target pairs at each name count.
    For ordinary, T has separately been fixed; the complete key has 8 blocks.
    For t=minor or t=sum, knowing the likely action already gives both.
    """
    assert h>=l>=0
    def fee(n):
        if n==1:
            return h+l
        if n>8:
            return 0
        return n*(h if shape=='ordinary' else l)
    row = [[-1]*65 for _ in range(65)]
    row[0][0]=0
    for n in range(1,65):
        for k in range(1,n+1):
            row[n][k] = max(row[n-q][k-1]+fee(q) for q in range(1,n-k+2)
                            if row[n-q][k-1]>=0)
    return tuple(row[64][1:])


def integer_bank():
    # Check the integer gain over all partitions of a fixed 8x8 block,
    # including bins that answer neither side. Max over compatibility-relaxed bins.
    vals=block_dp(1,1)
    # For the augmented one-probe score take eta=1/2, so (score-1)*2
    # per item is replaced by signed bonus = payoff - 1.
    for k,w in enumerate(vals,1):
        assert w - 64 <= 8*(k-8)//7
        if k>=8:
            assert w-64 == 8*(k-8)//7
    # Each extra name can protect one cell, each full 7-name group eight.
    out={}
    for b in (25,26,27):
        E=(1 << b)-64*N
        rows,last=divmod(E,7)
        assert rows+(last>0) <= 60*N
        gain=rows*8+last
        assert gain==8*E//7
        # Order the decision keys by (anchors,b1,b2,T,lead,b3);
        # just before b3, keep the union of both nested subpartitions.
        pre=32*N+7*((rows+1)//2)+(last if rows%2==0 else 0)
        assert pre <= 2**b and 2*pre <= 2**b+7
        out[b] = dict(rows=rows, singles=last,gain=gain,penultimate=pre,
                      risk_factor=str(Q(15,16)-Q(gain,512*N)))
    assert 2**27 < 484*N <= 2**28
    return out


def dual_vertices():
    # Normalize g to 8. For any fixed partition the slack is nondecreasing
    # with H, linear in L on each interval [0,1] and [1,8].
    # The maximum over partitions need only be tested at these endpoints.
    count = 0
    for l in (0,1,8):
        for k,(w,u) in enumerate(zip(block_dp(8,l),block_dp(8,l,'strong'),strict=True),1):
            assert 7*(w-64*8) <= (k-8)*8*8
            assert 7*(u-64*(8+l)) <= (k-64)*8
            count += 2
            if l>=1:
                assert 7*(w-64*(8+l)) <= (k-64)*8
                count+=1
            if l<=1:
                assert 7*(w-64*8) <= (k-8)*8
                count+=1
    assert count == 640
    return count


def dual_checks(a,d):
    # H,L are scaled by d^3, one specific probe string at a time.
    assert 0<3*a<d
    g=a*a*(d-a)
    f=a**3
    flags=[]
    for key,h,l in [('unanimous',(d-a)**3,f),('split',a*(d-a)**2,g)]:
        assert h>=g>=l>0
        ordinary=block_dp(h,l)
        strong=block_dp(h,l,'strong')
        cheap=(8*l<g)
        assert cheap==(key=='unanimous' and 9*a<d)
        for k,(w,u) in enumerate(zip(ordinary,strong,strict=True),1):
            # generic: 8 fixed-T blocks, each of mass 1/8
            assert 7*(w-64*h)<=(k-8)*8*g
            # special t in {0,lead}, one full 64-cell block per raw key
            if cheap:
                assert 7*(w-64*h)<=(k-8)*g
            else:
                assert 7*(w-64*(h+l))<=(k-64)*g
            # t in {other,lead+other}; ignore extra T restrictions
            assert 7*(u-64*(h+l))<=(k-64)*g
        assert ordinary[7]==64*h and ordinary[-1]==strong[-1]==64*(h+l)
        flags.append(cheap)
    # Explicit sum over raw-key categories: f,g are per string, not conditional.
    risk_units=0
    words=0
    for s in range(8):
        h=(s.bit_count()>=2)
        unanimous=s in (0,7)
        rare=f if unanimous else g
        for t in range(64):
            count=N//128
            if t in D:
                discounted=unanimous and flags[0] and t in (0,P[h])
                words += count*(8 if discounted else 64)
                risk_units += count*rare*discounted
            else:
                words+=count*64
                risk_units+=count*rare
    if flags[0]:
        words+=2048*448
        risk_units-=2048*g
    assert words==2**27
    eta=Q(a,d)
    r3=Q(risk_units,N*d**3)
    r1=eta*(Q(15,16)-Q(8*(2**27-64*N)//7,512*N))
    assert r3==Q(15,16)*eta**2*(3-2*eta)-eta**2*max(0,1-9*eta)/256
    return dict(one=str(r1),three=str(r3),swap=flags[0],closer='one' if r1<r3 else 'three')


def toy(a,d,n):
    # Three anchors, one pair bit; the first measured anchor is latent.
    # Directly sum all 32 physical worlds over both possible original bits.
    counts=[0,0,0,0]
    for u in range(4):
        row=sum(parity(u&g)<<k for k,g in enumerate([1,2,3]))
        for s in range(1 << n):
            h=int(2*s.bit_count()>n)
            probs=[a**((s^mask).bit_count())*(d-a)**(n-(s^mask).bit_count())
                   for mask in (0,(1 << n)-1)]
            assert 0 < probs[1-h]*d <= a*sum(probs)
            stats={}
            for rest in range(8):
                wt=[0]*32
                for p in range(2):
                    y=2*rest+p
                    for world in range(32):
                        source=(world&7) | (parity(world&(24|row)) << 3)
                        mass=(1+16*(source==y))*probs[p]
                        assert mass>0
                        wt[world]+=mass
                        counts[0]+=1
                den=sum(wt)
                assert den==64*sum(probs)
                z=2*rest+h
                est=z ^ (parity(row&z)<<3)
                for q in range(32):
                    num=sum(mass*parity(world&q) for world,mass in enumerate(wt))
                    if not q:
                        assert not num
                    elif q>>3 in (1,2):
                        assert num*2==den
                    else:
                        sign=parity(est&((q&7) | (8*(q>>3==3))))
                        attenuated=parity(q & 1)^int(q>>3==3 and row&1)
                        err=16*probs[1-h]*2*attenuated
                        assert num==(48*sum(probs)-err if sign else 16*sum(probs)+err)
                        assert (2*num>den)==bool(sign)
                        approx=(3*d-a if sign else d+a)
                        assert 12*abs(num*4*d-approx*den)<=den*4*d
                        counts[1]+=1
                    stats[rest,q]=num
                    counts[2]+=1
            for (rest,q),num in stats.items():
                for i in (1,2):
                    flip=stats[rest^(1<<(i-1)),q] != num
                    expected=(q>>3 in (0,3) and bool((q^((q>>3==3)*row))&(1<<i)))
                    assert flip==expected
                    counts[3]+=1
    return counts


if __name__=='__main__':
    rates = {str(Q(a,d)):dual_checks(a,d) for a,d in
             [(1,100),(1,10),(1,9),(1,5),(21,100),(22,100),(1,4),(33,100)]}
    assert rates['1/5']['closer']=='three' and rates['1/4']['closer']=='one'
    result = dict(cuts=fixed_geometry(),profiles=profiles(),moves=switched(),
                  one=integer_bank(),dual=rates,affine=dual_vertices(),
                  toy={f'{a}/{d}:{n}':toy(a,d,n) for a,d in [(1,10),(1,5),(1,4)] for n in (1,3)})
    print(dumps(result,sort_keys=True,indent=2))
