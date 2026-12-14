"""Independent standard-library checks. All assertions use exact arithmetic."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Do not disable the assertions.")


def fmt(x):
    x = F(x)
    with localcontext() as c:
        c.prec = 35
        return f"{Decimal(x.numerator) / Decimal(x.denominator):.12f}"


def one(n):
    N = 1 << n
    r = F(N+1,N)
    H = [1 << (n-k) for k in range(1,n+1)]
    Z = (r+1/r)
    for a in H:
        Z *= (r**a+r**(-a))**2
    assert Z == (r+1/r)*((r**N-r**(-N))/(r-r**(-1)))**2
    assert 2*N*N <= Z <= 18*N*N
    return N,r,H,Z


def prediction(x,y,t):
    return int(2*(x-y)+t > 0)


def law(n, x, y, t, h):
    _,r,H,Z = one(n)
    ans = F(1,2)
    for a in H:
        den = r**a + r**-a
        ans *= r**(h*a*(1 if x & a else -1)) / den
        ans *= r**(-h*a*(1 if y & a else -1)) / den
    ans *= r**(h*t)/(r+1/r)
    assert ans == r**(h*(2*(x-y)+t))/(2*Z)
    return ans


def latent():
    for n in (1,2,3,4):
        N = 1 << n
        total = 0
        for x,y,t in product(range(N),range(N),(-1,1)):
            plus,minus = (law(n,x,y,t,h) for h in (1,-1))
            assert int(plus>minus) == prediction(x,y,t)
            total += plus + minus
        assert total == 1
    print("Independent logistic bit expansion: all target/word atoms, n=1..4; positive, normalized, Bayes sign correct.")


def routing():
    # Three reads, n=1. Keep the true hidden beacons. The second and third
    # routes may depend on the actual observed (possibly corrupted) bits.
    # Integrate channels directly, then minimize H,V error per received word.
    def run(mode):
        agg = defaultdict(Counter)
        B = (0,1)
        for x,y,t,h in product(B,B,(-1,1),(-1,1)):
            base = law(1,x,y,t,h)
            for w0,w1,z0,z1,v in product(B,repeat=5):
                w = base/F(8) * F(3 if w0==z0 else 1,4) * F(3 if w1==z1 else 1,4)
                a = z0 if mode != 'adaptive' else x
                for yr in B:
                    py = int(y==yr) if a==z0 else F(1,2)
                    b = {'best':z1,'flip':1-z1,'adaptive':x^yr}[mode]
                    for tr,d in product((-1,1),B):
                        pt = int(tr==t) if b==z1 else F(1,2)
                        true_d = F(9,16) + F(int(a==w0)+int(b==w1),8)
                        pd = true_d if d==v else 1-true_d
                        key = (x,yr,tr,z0,z1,a,b,d)
                        agg[key][h,v] += w*py*pt*pd
        total = Hrisk = Vrisk = errors = F(0)
        assert len(agg)==64
        for (x,yr,tr,z0,z1,a,b,d),mass in agg.items():
            assert all(mass[h,v] > 0 for h,v in product((-1,1),B))
            p = sum(mass.values())
            total += p
            errs = int(a!=z0) + int(b!=z1)
            errors += errs*p
            vgood = sum(mass[h,d] for h in (-1,1))
            assert vgood/p == F(3,4) - F(errs,16)
            hp = sum(mass[1,v] for v in B)
            assert mass[1,d]*p == vgood*hp
            Hrisk += min(hp,p-hp)
            Vrisk += p-vgood
        assert total==1 and Vrisk == F(1,4)+errors/16
        return Hrisk,Vrisk
    pairs = [run(t) for t in ('best','flip','adaptive')]
    assert all(h > pairs[0][0] and v > pairs[0][1] for h,v in pairs[1:])
    print("Hidden-beacon joint integration for n=1; correct, last-wrong, adaptive x/observed-y routes:"
          f" (H,V) = {', '.join(f'({h},{v})' for h,v in pairs)}.")


def schedules(n):
    for K in combinations(range(2*n),n):
        yield ''.join("X" if j in K else "Y" for j in range(2*n))


def lag(word,b):
    i = j = d = 0
    for c in word:
        i = min(b,i+int(c=='X'))
        j = min(b,j+int(c=='Y'))
        d = max(d,abs(i-j))
    return d


def sweep(word,b):
    # Transition k=(scaled X - scaled Y) / least place among consumed digits.
    # Once out of range, lock comparisons. This implementation uses a
    # fixed X orientation even on Y-leading prefixes.
    i=j=0
    layers=[]
    for c in word:
        u = min(b,i+int(c=='X')); v = min(b,j+int(c=='Y'))
        missing = abs(u-v)
        top = (1 << max(0,u-v))
        bot = -(1 << max(0,v-u))
        new = set()
        transition = {}
        for k in ([0] if not layers else layers[-1][-1]):
            for bit in (0,1):
                z = k << (max(u,v)-max(i,j))
                if u>i: z += bit << (max(u,v)-u)
                if v>j: z -= bit << (max(u,v)-v)
                z = min(top,max(bot,z))
                transition[k,bit] = z
                new.add(z)
        assert len(new) == (1 << missing) + 2*int(min(u,v)>0)
        layers.append((transition,new))
        i,j = u,v
    for x,y in product(range(1<<b),repeat=2):
        ix=iy=k=0
        for c,(tr,_) in zip(word,layers):
            ix += (c=='X')
            iy += (c=='Y')
            bit = ((x >> (b-ix)) & 1) if c=='X' and ix<=b else (
                ((y >> (b-iy)) & 1) if c=='Y' and iy<=b else 0)
            k=tr[k,bit]
        assert k == (x>y)-(x<y)
    return max(len(v) for _,v in layers)


def residuals(word):
    # Assign IDs to the true truth table on all suffixes, independently of
    # the arithmetic compiler. Routing is forced and contributes factor two.
    n=len(word)//2
    rows={}
    for w in product((0,1),repeat=len(word)):
        x=y=0
        for bit,c in zip(w,word):
            if c=='X': x=2*x+bit
            else: y=2*y+bit
        rows[w] = (prediction(x,y,-1),prediction(x,y,1))
    ans=0
    for s in range(len(word),0,-1):
        i=word[:s].count('X'); j=s-i
        count=len(set(rows.values()))
        assert count==(1 << abs(i-j)) + 2*int(min(i,j)>0)
        ans=max(ans,count)
        rows={p:(rows[p+(0,)],rows[p+(1,)]) for p in product((0,1),repeat=s-1)}
    return ans


def schedule_tests():
    cases=steps=0
    for n in range(1,5):
        for word in schedules(n):
            cases+=1
            ds=[lag(word,b) for b in range(n+1)]
            assert all(0<=v-u<=1 for u,v in zip(ds,ds[1:]))
            for b in range(n+1):
                mx=sweep(word,b)
                assert mx <= (1<<ds[b])+2
                if b==n: assert mx == residuals(word)
                steps+=1
        assert lag('X'*n+'Y'*n,n)==n
        assert lag('XY'*n,n)==1
    print(f"Independent residual tables and clipped streaming: {cases} schedules n=1..4, {steps} schedule/precision pairs.")


def distortion(r,d):
    return (r**d-r**(-d))**2/(r-r**(-1))


def formula(n,m):
    N,r,_,Z=one(n)
    assert 1<=m<=N
    val=sum(max(N-m*(2*k+1),0)*(r**(2*k+1)-r**(-2*k-1)) for k in range(N)) / Z
    radius=((N+m-1)//m)//2
    d=max(0,2*radius-1)
    worst=(r**d-r**(-d))/(r**d+r**(-d))
    return val,worst


def cell_oracles(n):
    N,r,_,Z=one(n)
    groups = range(1,1<<N)
    def cost(mask):
        total = worst = F()
        for y,t in product(range(N),(-1,1)):
            xp,xm = F(),F()
            up,um = F(),F()
            for x in range(N):
                if mask >> x & 1:
                    a=2*(x-y)+t
                    p,q = r**a,r**(-a)
                    if p>q:
                        xp += p-q
                        up=max(up,(p-q)/(p+q))
                    else:
                        xm += q-p
                        um=max(um,(q-p)/(p+q))
            total += min(xp,xm)
            worst=max(worst,min(up,um))
        return total/(2*Z),worst
    c={mask:cost(mask) for mask in groups}

    def partitions(s):
        if s==0:
            yield []
        else:
            i=(s & -s)
            j=(s-i)
            while True:
                for rem in partitions(s^i^j): yield [i|j]+rem
                if j==0: break
                j=(j-1)&(s-i)
    by_m={}
    count=0
    for seq in partitions((1<<N)-1):
        count+=1
        m=len(seq)
        vals=[sum(c[k][0] for k in seq),max(c[k][1] for k in seq)]
        by_m[m]=[min(a,b) for a,b in zip(vals,by_m.get(m,[1,1]))]
    for m in range(1,N+1):
        assert tuple(by_m[m])==formula(n,m)
    print(f"Free suffix decoder n={n}: all {count} partitions and every m=1..{N}; both exact optima match.")


def quantizer(n,m):
    N,r,_,Z=one(n)
    q=N//m
    assert m>=4 and m & (m-1)==0 and N%m==0
    # Reconstructed cut centre c = stored b digits followed by public suffix.
    # State count after each bit is measured by actual table entries.
    b=m.bit_length()-1
    ctrl = {}
    mid=(q-1)//2
    limit=0
    for x in range(N):
        label = 0
        for i in range(n):
            bit=x >> (n-1-i)&1
            new=2*label+bit if i<b else label
            assert ctrl.setdefault((i,label,bit),new)==new
            label=new
        assert label==x//q
    for i in range(n): limit=max(limit,len({v for (j,l,u),v in ctrl.items() if i==j}))
    hist=Counter()
    for cell,y in product(range(m),range(N)):
        centre=cell*q+mid
        label=cell
        for j in range(n):
            bit=(y >> (n-1-j))&1
            if label in ('+','-'):
                new=label
            else:
                if j<b:
                    digit=label >> (b-1-j) & 1
                    rem=label%(1 << (b-1-j))
                else:
                    digit=mid >> (n-1-j) & 1
                    rem=0
                new='+' if digit>bit else ('-' if digit<bit else rem)
            assert ctrl.setdefault((n+j,label,bit),new)==new
            label=new
        for t in (-1,1):
            out=int(label=='+' or (label==0 and t==1))
            assert out==prediction(centre,y,t)
            for x in range(cell*q,cell*q+q):
                if out!=prediction(x,y,t): hist[abs(2*(x-y)+t)] += 1
    for j in range(n,2*n): limit=max(limit,len({v for (i,l,u),v in ctrl.items() if i==j}))
    assert limit==m
    delta = sum(c*(r**d-r**(-d)) for d,c in hist.items())/(2*Z)
    d=max(hist,default=0)
    peak=(r**d-r**(-d))/(r**d+r**(-d))
    assert (delta,peak)==formula(n,m)
    assert delta==m*sum(distortion(r,abs(j-mid)) for j in range(q))/Z
    print(f"Blocked n={n} m={m} per command; H average excess={fmt(delta)}; deterministic max posterior excess={fmt(peak)}; V excess=0.")


def path_decoder():
    count=0
    for u in range(1,13):
        P=1<<u
        for x in range(P):
            l,h=0,P
            annuli=Counter()
            while h-l>1:
                t=(l+h)//2
                gap=abs(2*x+1-2*t)
                a=gap.bit_length()-1
                assert t%(1<<a)==0
                annuli[a]+=1
                for H in (1,2,3,4,7,16):
                    j=(t-1)*H+(H-1)//2
                    assert 2*abs(2*(x*H-j)-1)>=H*gap
                    assert (x*H>j)==(x>=t)
                if x<t: h=t
                else: l=t
                count+=1
            assert x==l and max(annuli.values())<=2
    print(f"Hypothetical label replay n=1..12: {count} splits, six spacings; at most two per dyadic margin annulus.")


def tv_examples():
    # R-fold product: exact multinomial TV, no asymptotic substitution.
    def repeated(p,q,R):
        assert sum(p)==sum(q)==1 and min(p+q)>0
        tv=0
        for i in range(R+1):
            for j in range(R+1-i):
                k=R-i-j
                a,b=(v[0]**i * v[1]**j * v[2]**k for v in (p,q))
                tv += comb(R,i)*comb(R-i,j)*max(a-b,0)
        return tv
    R=32
    e,d=F(1,R),F(1,R**3)
    p=(1-e-2*d,e+d,d); q=(p[0],p[2],p[1])
    a=((1+e)/2,(1-e)/4,(1-e)/4); b=((1-e)/2,(1+e)/4,(1+e)/4)
    assert repeated(p,q,1)==repeated(a,b,1)==e
    tv1=repeated(p,q,R); tv2=repeated(a,b,R)
    assert tv2**2 <= 1-(1-e*e)**R
    assert 1-(1-e-d)**R-R*d<=tv1<=1-(1-e)**R
    print(f"Same ordered row TVs 1/{R}: product tests rare={fmt(tv1)}, diffuse={fmt(tv2)}.")


def bellman():
    # A cue; then one common probe; a binary response; adaptive late
    # selection of one of two noisy terminal marks. Enumerate only this toy.
    p=(F(3,5),F(2,5)); q=(F(1,3),F(2,3))
    def mass(c,a,x,h):
        z=F(3,4) if c==a else F(1,2)
        return z if x==h else 1-z
    def end(j,x,h):
        z=F(3,4) if j==x else F(1,2)
        return (z,1-z) if h else (1-z,z)
    def val(c,a,choices):
        return sum(max(p[c]*mass(c,a,x,1)*s-q[c]*mass(c,a,x,0)*t,0)
            for x,j in enumerate(choices) for s,t in zip(end(j,x,1),end(j,x,0)))
    B=(0,1)
    controls=list(product(B,repeat=2))
    adaptive=max(sum(val(c,a[c],j[c]) for c in B)
                 for a in controls for j in product(controls,repeat=2))
    by_stage=sum(max(sum(max(sum(max(p[c]*mass(c,a,x,1)*s-q[c]*mass(c,a,x,0)*t,0)
                     for s,t in zip(end(j,x,1),end(j,x,0))) for j in B)
                     for x in B) for a in B) for c in B)
    fixed=max(sum(val(c,a,(j,j)) for c in B) for a,j in product(B,repeat=2))
    fixed_a=max(sum(val(c,a,j[c]) for c in B) for a in B for j in product(controls,repeat=2))
    fixed_q=max(sum(val(c,a[c],(j,j)) for c in B) for a in controls for j in B)
    assert adaptive==by_stage==F(3,5) and fixed_a==fixed_q==F(11,20) and fixed==F(1,2)
    print(f"Weighted common-action Bellman example: adaptive {adaptive}, either fixed {fixed_a}, both fixed {fixed}.")


if __name__=="__main__":
    bellman()
    tv_examples()
    latent()
    routing()
    schedule_tests()
    for n in (1,2,3): cell_oracles(n)
    for n,m in ((3,4),(4,4),(4,8),(4,16),(8,4),(8,8),(8,16),(8,64),(8,256)):
        quantizer(n,m)
    path_decoder()
    print("PASS. All equalities and inequalities checked on exact integers/Fractions; decimals for display only.")
