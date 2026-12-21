"""R304 unilateral two-occurrence extremal certificate. Run with Python 3.10+."""
import base64,zlib,json
from itertools import product,permutations
from fractions import Fraction as Q
from functools import lru_cache
if not __debug__:raise RuntimeError("assertions required")
S=10**17
ql,qh=map(Q,(".452635694306432",".452635694308432"))
rl,rh=map(Q,(".283617917258245",".283617917258445"))
cl,ch=map(Q,("1.1303531785","1.1303531790"))
assert cl**2<1+ql**2+2*ql*rl**2<1+qh**2+2*qh*rh**2<ch**2
pc=int.bit_count
def bit(z,j):return z>>j&1
def view(z,J):return sum(bit(z,j)<<i for i,j in enumerate(J))
def val(F,y):return sum(bit(f,view(y,J))<<i for i,(f,*J)in enumerate(F))
def word(n):return range(1<<n)
def freeze(z):return tuple(map(freeze,z))if type(z)==list else z
@lru_cache(None)
def gates(d):
    b={sum(bit(x,i)<<x for x in word(d))for i in range(d)}
    u=(1<<(1<<d))-1
    a=b|{0};a=a|{x^u for x in a}
    return a|{((~m)&x)|(m&y)for m,x,y in product(b,a,a)}
def essential(d,f):
    return all(any(bit(f,x)!=bit(f,x^(1<<i))for x in word(d))for i in range(d))
@lru_cache(None)
def valid(h,w,k,t):
    e,F,m,v,choices=h
    assert 0<=e<=k and m in word(w) and v in word(w)
    assert len(F)<=t and len(choices)==1<<len(F)
    n=e+pc(m)
    for f,*J in F:
        assert f in gates(len(J)) and len(set(J))==len(J)
        assert all(0<=i<n for i in J)
    assert all(sum(i in a[1:]for a in F)<=1+(i<e)for i in range(n))
    assert all(x in word(t) and len(g)==1<<(w+k)and all(a in word(n)for a in g)for x,g in choices)
    return True
@lru_cache(None)
def power(sign,a,b,d):
    assert min(a,b,d)>=0 and sign in (-1,1)
    q,r,c=(ql,rl,ch)if sign==1 else(qh,rh,cl)
    return (S*sign*q**a*r**b/c**d)//1
@lru_cache(None)
def wt(F,w,k,x,g,z,sign,extra):
    a,b,d=extra
    return sum(power(sign,a+pc(x)+pc(y),b+pc(x^val(F,y))+pc(y^g),d+len(F)+w+k)
               for y in range(z<<k,(z+1)<<k))
zero=(0,0,0)
def star(F,w,k,i,x,g,z):
    f,*J=F[i];d=len(J)
    for y in range(z<<k,(z+1)<<k):
        u,v,h=bit(x,i),view(g,J),view(y,J)
        A=pc(x)+pc(y)-u-pc(h)
        B=pc(x^val(F,y))+pc(y^g)-(u^bit(f,h))-pc(h^v)
        yield ((f,*range(d)),),d,0,u,v,h,(A,B,len(F)+w+k-1-d)
def rewrite(F,w,k,x,g,z,extra,h):
    if h[0]=='star':
        _,i,code=h
        assert 0<=i<len(F)and extra==zero
        return sum(rewrite(*arg,code) for arg in star(F,w,k,i,x,g,z))
    assert valid(h,w,k,len(F))
    e,L,m,v,choices=h
    ans=wt(F,w,k,x,g,z,-1,extra)
    if (z^v)&~m:return ans
    u=view(z^v,[i for i in range(w)if bit(m,i)])
    for b,(a,guesses)in enumerate(choices):
        if a==x:ans+=wt(L,pc(m),e,b,guesses[g],u,1,extra)
    return ans
def field(F,w,k,x,g,z,extra,h,mode=0):
    kind=h[0]
    if kind=='star' or (kind=='prod' and h[1]!=-1):
        i=h[1]
        assert extra==zero and 0<=i<len(F)
        if kind=='star':
            code=h[2]
            assert code[0]=='odds'
        else:
            assert k==1 and len(F)==2 and len(F[i])==3 and 0 in F[i][1:]
            code=('prod',-1,*h[2:])
        return sum(field(*a,code,1)for a in star(F,w,k,i,x,g,z))
    a,b,d=extra
    if kind=='prod':
        _,j,l,m,ab=h
        assert j==-1 and mode==1 and w==2 and len(ab)==2 and set(ab)<={0,1}
        if (x,g)!=(l,m):return 0
        t=sum(bit(z,i)!=ab[i]for i in range(w))
        return power((-1)**(1+t),a,b+t,d)
    if kind=='obs':
        _,l,m,h1=h
        assert h1 in word(w+k)
        if (x,g)!=(l,m):return 0
        return wt(F,w,k,x,h1,z,1,extra)+wt(F,w,k,x,g,z,-1,extra)
    _,l,m,u,j=h
    if kind=='odds':
        assert 0<=j<w
        v=u^(1<<j)
    else:
        assert kind=='out_shared'and w==2 and mode==2
        v=j
    assert u in word(w)and v in word(w)
    if (x,g)!=(l,m):return 0
    return (power(1,a,b+1,d)if z==u else 0)+(power(-1,a,b,d)if z==v else 0)
def certify(data):
    seen=set()
    rows=cols=0
    slack=10**15
    for j,(H,U)in data:
        F,w,k,mode=j
        assert j not in seen and all(type(t)==int and t>0 for h,t in H+U)
        seen.add(j)
        rows+=len(H)+len(U)
        total=sum(t for h,t in H)
        assert total>0
        for x,g,z in product(word(len(F)),word(w+k),word(w)):
            cols+=1
            a=(F,w,k,x,g,z,zero)
            t=sum(v*rewrite(*a,h)for h,v in H)+sum(v*field(*a,h,mode)for h,v in U)
            assert t>0,(j,x,g,z,t/S/total)
            slack=min(slack,t*10**12//(-wt(*a[:-1],-1,zero)*total))
    print("jobs",len(seen),"rows",rows,"columns",cols,"slack_e12",slack)
    return seen
def decode(s):return freeze(json.loads(zlib.decompress(base64.b64decode(s))))

d411=decode('''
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
''')

d412=decode('''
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
''')

def main():
    disallowed=certify([(( ((m,*range(d)),),d,0,0),a)for t in d412 if t for (m,d),a in [t]])
    banned=certify(d411)
    assert all(w==len(F[1])-2 and k==1 and len(F)==2 for F,w,k,mode in banned if F[0]==(2,0))
    assert all((F[0]==(2,0) and F[1][1:]==tuple(range(w+1)) and (mode==0 or w==2 and mode in (1,2)))or
               (F in {((2,0,1),(2,0,2)),((4,0,1),(4,0,2))} and w==2 and k==1 and mode in(0,1,2))for F,w,k,mode in banned)
    def orbit(m,d,fix):
        return {sum(bit(m,view(y,p))<<y for y in word(d))
                for p in permutations(range(d))if not fix or p[0]==0}
    left=[{1,2},{1,2,8,6,9,7,13,14},{27,78,177,228}]
    for d,ms in enumerate(left,1):
        assert set.union(*(orbit(m,d,False) for m in ms))=={m for m in gates(d)if essential(d,m)}
        for m in ms:
            assert ( (((m,*range(d)),),d,0,0) in disallowed)==bool(m&1)
    for d,rep in [(2,{4}),(3,{116,228})]:
        ok=set()
        for m in gates(d):
            if m&1 or not essential(d,m):continue
            bad=False
            for f in orbit(m,d,True):
                p=((2,0),(f,*range(d)))
                bad|=(p,d-1,1,0)in banned or all((p,d-1,1,t)in banned for t in (1,2))
            if not bad:ok.add(m)
        print("copy allowed",d,sorted(ok))
        assert ok==set.union(*(orbit(m,d,True)for m in rep))
    assert (((4,0,1),(4,0,2)),2,1,0)in banned
    assert all((((2,0,1),(2,0,2)),2,1,t)in banned for t in(1,2))
    print("OK")
if __name__=='__main__':main()
