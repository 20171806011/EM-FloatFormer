from pv2types import *
from collections import defaultdict
def type_catalog():
    wg=defaultdict(set)
    for f in truth(4):
        line=[]
        for b in range(4):
            code=sum(((f>>(b+4*t))&1)<<t for t in range(4))
            if code not in (0,15,10,5,12,3):break
            line.append({0:0,15:1,10:2,5:-2,12:3,3:-3}[code])
        else:
            tag=tuple(0 if x==0 else 3 if x==1 else 2 if x>0 else 1 for x in line)
            h={}
            arr=tuple((0 if abs(x)<2 else h.setdefault(abs(x),len(h)+1)*(1 if x>0 else -1)) for x in line)
            wg[tag].add(arr)
    return wg
CAT=type_catalog()
assert sorted(CAT)==TYPES
def arrangements(rows,idx=0,used=0):
    if idx==len(rows):yield ();return
    for ls in CAT[rows[idx]]:
        m0=max(map(abs,ls))
        for s in range(m0+1):
            for w in permutations(range(1,used+s+1),m0):
                if [j for j in w if j>used]!=list(range(used+1,used+s+1)):continue
                out=tuple(0 if not x else (1 if x>0 else -1)*w[abs(x)-1] for x in ls)
                for a in arrangements(rows,idx+1,used+s):yield (out,)+a
def lay(rows,labels):
    n=len(rows)
    h=max(max(map(abs,l)) for l in labels)
    o=[]
    for b in range(4):
        cf=[i for i,l in enumerate(labels) if not l[b]]
        hard=[i for i in cf if rows[i][b]]
        T=[]
        for j in range(1,h+1):
            g=[i for i,l in enumerate(labels) if abs(l[b])==j]
            s=sum(int(labels[k][b]<0)<<a for a,k in enumerate(g))
            T.append((tuple(g),s))
        e=len(cf)+sum(max(0,len(g)-1) for g,s in T)
        o.append((cf,hard,T,e))
    return o
def data(n):
    for (s,g),u in gettop(n):
        nodes,v=dp(u,n)
        for x,z in zip(nodes,v):
            rows=tuple(tuple(int(a)>>(2*j)&3 for a in x) for j in range(n))
            yield s,g,rows,z
@lru_cache(None)
def score(g,s):
    t=len(g);result=[]
    for h in range(6):
        for l in range(6-h):
            if not t and h+l==0:continue
            a=group(t,s,h,l) if (t or h+l<5) else np.array([.95])
            result.append((a,h,l))
    return result
def phase_values(g,b,p0,pad=1):
    n=len(g).bit_length()-1
    X=np.arange(1<<n)
    cf,hard,T,e=p0
    w=(B/P)**2*q**b.bit_count()*r**((g^b)%2+((g^b)>>1))
    for i in cf:w*=q**(X>>i&1)*r**(((X>>i)&1)^(1 if i in hard else 0))/B
    groups=[]
    for I,s in T:
        if not I:
            groups.append([(np.ones_like(w),0,0)])
            continue
        ix=[pv.proj(x,I) for x in X]
        keep=[]
        for a,h,l in score(I,s):
            if not pad and h+l:continue
            if pad>1:
                keep.append((a[ix],h,l));continue
            if not any(np.all(a[ix]<=b[0]+1.e-15) and h+l>=b[1]+b[2] for b in keep):
                keep.append((a[ix],h,l))
        groups.append(keep)
    vals=[]
    for config in product(*groups):
        e0=e+sum(h+l for v,h,l in config)
        v0=w*c**max(0,e0-2)*prod(v for v,h,l in config)
        vals.append((sum(v0),tuple((h,l) for v,h,l in config),v0))
    return sorted(vals,key=lambda v:-v[0])
def candlist(nmax=5,tris=False):
    for n in range(1,nmax+1):
        for s,g,rows,z in data(n):
            if tris and s[0][0]<3:continue
            for l in arrangements(rows):
                terms=lay(rows,l)
                best=[phase_values(g,b,p0)[0][0] for b,p0 in enumerate(terms)]
                if sum(best)>=1-1e-10:yield s,g,rows,l,terms,best
def fmt(rows,l):
    return tuple(''.join(str(y) if y else ('_' if x==0 else '^') for x,y in zip(t,z)) for t,z in zip(rows,l))
def main():
    cnt=Counter()
    prodtot=0
    for s,g,rows,l,terms,best in candlist():
        cnt[s]+=1
        labels=fmt(rows,l)
        gap=sum(best)-1
        cols=[]
        for b,p0 in enumerate(terms):
            vals=phase_values(g,b,p0,pad=2)
            use=[(z,m) for z,m,v in vals if z>=best[b]-gap-1e-10]
            cols.append((len(use),max([h+j for z,m in use for h,j in m]+[0])))
        prodtot+=prod(a for a,b in cols)
        if cnt[s]<=4 or s[0][0]==3:print('case',s,labels,round(gap,8),cols,flush=True)
    print('cnt',sum(cnt.values()),prodtot,cnt,flush=True)
if __name__=='__main__':
    from collections import Counter
    main()

