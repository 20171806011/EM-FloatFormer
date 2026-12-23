"""R304 two-output marker with boundary certificate. Run with Python 3.10+."""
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

def rewrite(F,w,x,g,z,h):
    assert valid(h,w,0,2)
    e,L,m,v,choices=h
    if (z^v)&~m:return 0
    u=view(z^v,[i for i in range(w)if bit(m,i)])
    return sum(wt(L,pc(m),0,b,hg[g],u,1,zero)for b,(a,hg)in enumerate(choices)if a==x)
def field(F,w,x,g,z,h,off):
    kind,l,m,*others=h
    assert l in word(2)and m in word(w)and kind in ('obs','odds')
    if (x,g)!=(l,m):return 0
    if kind=='obs':
        y,=others
        assert y in word(w)
        return wt(F,w,0,x,y,z,1,(0,off,0))+wt(F,w,0,x,g,z,-1,(0,off,0))
    u,j=others
    assert 0<=j<w and u in word(w)
    v=u^(1<<j)
    return (power(1,0,off+1,0)if z==u else 0)+(power(-1,0,off,0)if z==v else 0)
def decode(s):return freeze(json.loads(zlib.decompress(base64.b64decode(s))))

def original(a,b,same):
    F=[];w=0
    for j in (a,b):
        if j<2:F.append((j,))
        else:
            F.append((2 if j==2 else 1,0 if same else w))
            w+=1
    if same:
        assert w==2
        return tuple(F),0,1
    return tuple(F),w,0
# Units of one millionth. For m=8 these are the bounds with a remaining literal.
base={2:(933500,457800),8:(983000,313200),14:(843400,574000),6:(852600,541500)}
def check(data):
    exp={(m,h,a,b)for m in base for h,a,b in product(word(1),range(4),range(4))if max(a,b)>=2}
    assert len(exp)==len(data)and set(k for k,_ in data)==exp
    slack=10**18;cnt=[0,0,0]
    for key,(U,V) in data:
        m,h,a,b=key
        F,w,k=original(a,b,0)
        assert k==0 and 1<=w<=2
        assert all(type(v)==int and v>0 for _,v in U+V)
        n=sum(v for _,v in U)
        assert n>0
        cnt[0]+=len(U);cnt[1]+=len(V)
        for x,g,z in product(word(2),word(w),word(w)):
            t=F,w,x,g,z
            off=h^bit(m,x)
            W=-wt(*t[:2],0,x,g,z,-1,(0,off,0))
            H=sum(v*rewrite(*t,h0)for h0,v in U)+sum(v*field(*t,h0,off)for h0,v in V)
            r=base[m][h]*H-10**6*n*W
            assert r>0,(key,x,g,z,r/(10**6*n*W))
            slack=min(slack,r*10**12//(10**6*n*W))
            cnt[2]+=1
    print("tables, rewrites, other rows, columns, slack_e12",len(data),*cnt,slack)

def small(m,h,a,b,same,q,r,c):
    F,w,k=original(a,b,same)
    assert w==0
    # max reverse for the internal input. If neither input is live k=0.
    return sum(max(sum(q**(pc(x)+pc(t))*r**(pc(x^val(F,t))+pc(g^t)+(h^bit(m,x))) for t in word(k))
                   for g in word(k))/c**(2+k) for x in word(2))
def ws(x,g,q,r,c):
    return sum(q**(pc(x)+t)*r**(pc(x^(3*t))+(t^g)+(1^bit(8,x))) for t in word(1))/c**3
def costs():
    u=Q(1,10**6)
    # confirm all-internal and all-constant cases
    for m in base:
        for h in word(1):
            for i,j in product((0,1),repeat=2):
                a=small(m,h,i,j,0,qh,rh,cl)
                z=base[m][h]
                if m==8 and h==0:z=987265 if i==j==0 else 983000
                if m==2:z=(924530,438200)[h]
                assert a<=u*z,(m,h,i,j,a)
            for i,j in product((2,3),repeat=2):
                a=small(m,h,i,j,1,qh,rh,cl)
                if (m,h,i,j)==(8,1,2,2):continue
                assert a<=u*base[m][h],(m,h,i,j,a)
    L=(1+qh*rh)/cl
    assert L<Q('0.99826')
    M=small(8,0,0,0,0,qh,rh,cl)
    # A0 includes the extra unused private input, G_t(11)=1.
    def closed(q,r,c):
        return sum(q**(pc(x)+t)*r**(pc(x)+bit(8,x)+(t^bit(8,x)))for x,t in product(word(2),word(1)))/c**3
    a0=closed(ql,rl,ch)
    a1=small(8,1,2,2,1,ql,rl,ch)
    B=small(8,1,2,2,1,qh,rh,cl)
    assert Q('.98426')<a0 and Q('.32274')<a1<=B<Q('.32275')
    best=[ws(x,bit(8,x),ql,rl,ch)for x in word(2)]
    delta=[v-ws(x,1-bit(8,x),qh,rh,cl)for x,v in enumerate(best)]
    assert min(delta)>Q('.00988') and min(delta[0],delta[3])>Q('.0378')
    assert sum(best)==a1
    # Acyclic subset loss. Smaller upper bound on B-delta also gives a smaller product.
    for d,v in [(2,Q('.00988')),(3,Q('.0378'))]:
        assert (B-v)*B**d<Q('.31950')**(d+1)
    assert u*983000<a0 and u*313200<a1
    assert Q('.983')<((1+ql*rl)/ch)*small(8,0,0,0,0,ql,rl,ch)<L*M<Q('.98554')
    # compare independent high-bit tables
    rows=[('A-free',M,u*313200,'0.99884'),('A-limited',L*M,Q('.31950'),'0.99983'),
          ('B',u*933500,u*457800,'1.00917'),('B-constant',u*924530,u*438200,'0.99339'),
          ('not B',u*457800,u*933500,'0.77882'),('OR',u*843400,u*574000,'0.97600'),
          ('XOR',u*852600,u*541500,'0.97112'),('NOR',u*574000,u*843400,'0.84554'),
          ('XNOR',u*541500,u*852600,'0.82047'),('NAND',B,M,'0.68087')]
    for tag,t0,t1,bound in rows:
        assert (t0+qh*t1)/cl<Q(bound),tag
        print(tag,round(float((t0+qh*t1)/cl),10),bound)
    assert Q('0.97112')*Q('1.00917')**3<1
    assert Q('0.97600')*Q('1.00917')**2<1
    print('A0 lower, A1 upper, min loss',float(a0),float(B),float(min(delta)))

d547=decode('''
eNrFXcmu3EiS/Jc+6+BLrN9SqEuj73OY/wfGjJnJJejBJF9JPRJQgIoZXGJxN9/M//rrL/sl+Gt///oLf+TXX3//Uvz7r7/8F/6lf+PPL0+5pG
Y9df6KFzHo788PhT/kP/F/1yE91SYirVSVaJCug47PkS7evdT3GP5cXy+j/DnHJ/PkXXpNfy8v/a//+c9//vdfuCt/iodZkuxVrDRR/uB9XT/X
XVrt0jxZX274mQI/TYFsr1Z7F5Nkxfru1dYvef1IRXOt2rVFn2zrJ+/um/HrXnLqvenwzbJ9s1uXLJ6qFotu7eutd29TSsmmJXX34c663Tlpcz
X3Wg+TaZ/JUtdakpTqqe0m09frpWvG22G2d5Op1/vJMEixTCbl9obK3XPLRRUvfHtD4a0K9qFnS/1iR6k0y6ruxeMtpVlKslYsmUVbCt+StGjD
LfwwDec9td8uXgr3urQ2X3rOLj654uE+7LzdNvKqbrlV7KPrrbd7vLUsuYhrK32+QTJ2vHEKpV/vvN3bJOxnnDLXpBZvq4ozbE27VQ13lWbcIx
leru7mkw/+zOf6FnrYMbuZM4EEwoNa2U6WHDbY8qo9NW0dm7yO36eHmbPdocn4sJYxJ8ONbbuxCl4+l+JWvkjN3X5VzHVpXSHB7HrQcR0zDqHm
ZjKRiFkw0ZAymPHddK+r4bjmPRXTfJhtjWc7nBMVs1qTi7b5pJhlLHlLtWi9PSmQPt4hMbyk+5sbO8iKJnyTfRm0FxfJcBgkYUvUiSDAonrlnd
WjmYR8Fkml11b1MJV2mEo+b9ntnxf5ZevL6Ft+cnSD1oFkkfT5hLSO9dfh8+XXn8V4KbK3zugNOqNuW9TxkGWM/fJfm8rtlppD+u1+t97bfq3L
i0MCPdF6Pqhz3uz1Ptvy/Tqsxq+9KN9/5/KVv17iEsfcKeKypL3q3H3q/uPe07S9HNAAZJ951/Ngieb49ez3TqmeE87GcZdY8EHv26ySkRpDay
747905eYmnW3OiUCjQviKl7W4/u/E4OFFpa8/t7pv5Z7X065sBBLlAcfVosSxaLPvcmXuaIhFr1eOFXn5tk4XOChTqK2hoh6euI3V96rbPC84s
dlc973Lb3T/V6rVIjz/r9Gr7z6rVDBJqJoA7dnYF6HnJvd115/WeqIUhN+xw1V4y2Kwlh5TvPefh+jJae0+KV6/1dBWjIZOBSQnTDlf9dW8tog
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
''')

check(d547)
costs()
