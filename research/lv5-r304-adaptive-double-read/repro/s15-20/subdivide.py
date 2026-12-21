"""One subdivision of every edge of any simple cubic graph.
Python 3.10+, standard library only. Keep assertions enabled."""
from itertools import product, combinations_with_replacement
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
if not __debug__: raise RuntimeError("enable assertions")
D=10**9
q,r,c=map(F,('0.452635694308432','0.283617917258445','1.1303531785'))
lo,ro=map(F,('0.452635694306432','0.283617917258245'))
assert c*c<1+lo*lo+2*lo*ro*ro
W=[[ceil(D*q**x*r**(x^t)/c)for t in range(2)]for x in range(2)]
packed=[
    (884679248,884679248,0,0,884679248,0,0,113571223,113571223,113571223),
    (591626745,473954222,-86430425,-20581920,1379798693,104189862,24811025,422362473,118792301,114814533),
    (858535155,406759892,55603026,174097274,2034519341,-88682963,-498655113,55555098,137063625,585747718),
    (650235974,650235974,0,0,650235974,0,0,294320012,294320012,294320012),
    (1079615841,899523085,-261336901,-113552415,1050114432,-49564445,-86004931,447904551,183553880,356503856),
    (96820654,341377073,0,0,1203651294,0,0,544815539,154519449,43824484),
    (913755638,210724317,-72950360,118715109,940221230,100824920,-164076521,296597901,102590597,598269534),
    (250910886,250910886,0,0,884679248,0,0,512015429,241951301,338685852),
    (900587017,737425485,-1224096,52042048,1613997726,11331110,-481738660,113665417,109566611,570692249),
    (806446490,121442756,-173886228,198294023,1299502439,238897946,-272431206,454864917,51503914,471216883),
    (847867304,240470359,65844835,232160349,68201702,18674775,65844835,32163951,113405921,399854571),
    (631379550,193882135,-98549316,21360097,247212135,-5166776,28913318,434954046,343439821,611888843),
    (1097584987,1097584987,-288451591,-288451591,1097584987,-288451591,-288451591,476827812,476827812,476827812),
    (266910396,356494487,6220130,-35662821,1353285397,104643362,-97430830,400219503,175104617,320693600),
    (934266098,245778640,-95080837,95694348,251442074,9840879,-9904377,295884991,216947255,585111529),
    (250910886,250910886,0,0,250910886,0,0,400437406,400437406,400437406),
]
I=range(4)
def gram(f):
    G=[[0]*4 for _ in I];it=iter(packed[f])
    for i in I:
        for j in range(i,4):
            G[i][j]=G[j][i]=next(it)+40*int(i==j)
    return G
P=[gram(f)for f in range(16)]
def transpose(A):return list(zip(*A))
def bit(m,j):return (m>>j)&1
def rev(f):return (f&9)+((f&4)>>1)+((f&2)<<1)
def edge(f):
    return [[W[i>>1][bit(f,(i&1)+2*(j&1))] if i>>1==j>>1 else 0 for j in I]for i in I]
def pos(A):
    # Fraction-free elimination, no division required.
    while A:
        assert A[0][0]>0
        A=[[A[0][0]*r[j]-r[0]*A[0][j]for j in range(1,len(A))] for r in A[1:]]
def masks():
    X=range(8)
    opts=[0,255]
    for j in range(3):
        a=sum(bit(x,j)<<x for x in X)
        opts.extend((a,a^255))
    M={sum(bit(v if bit(x,j) else u,x)<<x for x in X)
       for j,u,v in product(range(3),opts,opts)}
    assert len(M)==62
    return sorted(M)
def rot(m):
    # old first slot becomes the new third slot
    return sum(bit(m,(u>>2)+2*(u&3))<<u for u in range(8))
def vertex(m):
    return [[W[i&1][bit(m,(i>>1)+2*(j>>1)+4*(k>>1))]
        if i&1==j&1==k&1 else 0 for j,k in product(I,repeat=2)]for i in I]
def mul(A,B):
    C=transpose(B)
    return [[sum(x*y for x,y in zip(u,v))for v in C]for u in A]
@lru_cache(None)
def outer(g,h):
    return [[P[g][j][l]*P[h][k][s]for l,s in product(I,repeat=2)]for j,k in product(I,repeat=2)]
@lru_cache(None)
def left(m,g,h):
    T=vertex(m)
    return mul(mul(T,outer(g,h)),transpose(T))
def val(m,f,g,h):
    R=mul(left(m,g,h),P[f])
    return sum(R[i][j]*R[j][i]for i,j in product(I,repeat=2))
def main():
    for f in range(16):
        E=edge(f);a=rev(f)
        assert edge(a)==[list(r)for r in transpose(E)]
        B=[x+y for x,y in zip(P[f],E)]+[x+y for x,y in zip(edge(a),P[a])]
        pos(B)
    print('all 16 block matrices positive',W,flush=True)
    M=masks()
    assert sorted(map(rot,M))==M and all(rot(rot(rot(m)))==m for m in M)
    seen=peak=0
    for f,g,h in combinations_with_replacement(range(16),3):
        for m in M:
            y=[val(m,f,g,h),val(rot(m),g,h,f),val(rot(rot(m)),h,f,g)]
            s=2*sum(y)+max(y)
            if s>peak:peak=s;arg=(f,g,h,m,y)
            seen+=1
    den=7*D**10
    assert seen==50592 and peak*10**6<999800*den
    print('local cases',seen)
    print('arg',arg)
    print('peak',peak,den,peak/den)
    assert 999800*10**24<999950**4*10**6
if __name__=='__main__':main()
