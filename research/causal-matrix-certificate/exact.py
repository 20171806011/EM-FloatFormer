"""Read-only finite checks for the continuous matrix certificate. No floats."""
from fractions import Fraction as F
from math import ceil
from functools import cache
import json

def require(flag):
    if not flag:raise ArithmeticError('failed invariant')

def formula(D,G,N):
    # widths D/N, G/N in turns. Integers D,G may also mean grid capacities.
    require(0<D<=N and 0<=G<=D)
    L=(N+D-1)//D
    if 2*G<=D:
        if N-(L-1)*D<=G:return (L-1,1,'last shared')
        return (L,0,'separate')
    return (0,(N+G-1)//G,'all shared')

def independent(D,G,N):
    # Relax to integer cell counts and two continuous shortage lengths.
    # No symmetry or codebook equality is assumed between the two rows.
    L=(N+D-1)//D
    ans=2*L
    for i in range(L+1):
        x=max(0,N-i*D)
        for j in range(L+1):
            y=max(0,N-j*D)
            if G==0 and x+y>0:continue
            t=0 if x+y==0 else max((x+y+2*G-1)//(2*G),(x+D-1)//D,(y+D-1)//D)
            ans=min(ans,i+j+t)
    return ans,(L+1)**2

def sweep():
    count=pairs=tie=threshold=integer=boundary=0
    examples={}
    for N in range(6,66):
        for D in range(1,N//6+1):
            for G in range(D):
                i,j,mode=formula(D,G,N)
                L=(N+D-1)//D
                answer,num=independent(D,G,N)
                require(i*D+j*G>=N and i*2+j==answer)
                require(i==0 or j==0 or j==1)
                if 2*G==D:
                    require((N+G-1)//G==answer)
                    tie+=1
                if N-(L-1)*D==G:threshold+=1
                if N%D==0:integer+=1
                if G==0:
                    require(answer==2*L)
                    boundary+=1
                count+=1
                pairs+=num
                if (D,N)==(4,25) or (D,N)==(8,51) or (D,N)==(3,18):
                    examples[f'{D},{G},{N}']=[i,j,mode,2*answer]
    return {'rational_inputs':count,'count_pairs':pairs,'2g=d':tie,'tail=g':threshold,
            '1/d_integer':integer,'zero_cross_width':boundary,'examples':examples}

def bits(x):
    while x:
        k=x&-x
        yield k.bit_length()-1
        x^=k

def exhaustive(n,d,g):
    # Two rows of n equispaced orientations.
    # d,g are the largest allowed distances in *edges*.
    # g=-1 forbids crossing.  Do not use the continuous count in the solver.
    nbr=[0]*(2*n)
    for i in range(2*n):
        for j in range(2*n):
            w=(i-j)%n
            if i!=j and min(w,n-w)<=(d if i//n==j//n else g):
                nbr[i]|=1<<j
    full=(1<<(2*n))-1
    cells=[]
    def bk(s,p,x):
        if not p|x:
            cells.append(s)
            return
        pivot=max(bits(p|x),key=lambda i:(p&nbr[i]).bit_count())
        for i in bits(p&~nbr[pivot]):
            bk(s|(1<<i),p&nbr[i],x&nbr[i])
            p ^= 1<<i
            x |= 1<<i
    bk(0,full,0)
    for s in cells:
        for i in bits(s):require((s&~(1<<i))&~nbr[i]==0)
        left=(s&((1<<n)-1)).bit_count()
        right=(s>>n).bit_count()
        require(max(left,right)<=d+1)
        if left*right:require(left+right<=2*(g+1))
    choices=[[s for s in cells if s&(1<<i)] for i in range(2*n)]
    width=max(s.bit_count() for s in cells)
    @cache
    def cover(mask):
        if not mask:return 0
        lo=(mask.bit_count()+width-1)//width
        first=(mask&-mask).bit_length()-1
        best=mask.bit_count()
        for v in sorted(set(mask&~s for s in choices[first]),key=lambda a:(a.bit_count(),a)):
            if 1+(v.bit_count()+width-1)//width>=best:continue
            best=min(best,1+cover(v))
            if best==lo:break
        return best
    m=cover(full)
    x,y,_=formula(d+1,g+1,n)
    require(m==2*x+y)
    return m,len(cells),cover.cache_info().currsize

def grids():
    rows=[]
    for n in range(6,26):
        for d in range(n//6+1):
            for g in range(-1,d+1):
                m,k,j=exhaustive(n,d,g)
                rows.append([n,d,g,m,k,j])
    return {'cases':len(rows),'maximal_cliques':sum(x[-2] for x in rows),
            'subproblems':sum(x[-1] for x in rows),
            'columns':['n','same_edge_max','cross_edge_max','minimum_cover','maximal_cliques','subproblems'],
            'examples':[r for r in rows if r[0] in [11,19,25] and r[1]==r[0]//6]}

def numerical():
    # sin²(a0)=sin²(b)=1/200, epsilon=1/100. Test the whole slab
    # eps <= E <= eps+7/10^6, including the preceding scalar inflation.
    # pi lower bound from 16 atan(1/5)-4 atan(1/239) and alternating terms;
    # same source for pi upper bound.
    x=F(1,5);y=F(1,239)
    require(F(314,100)<16*(x-x**3/3)-4*y)
    require(16*(x-x**3/3+x**5/5)-4*(y-y**3/3)<F(22,7))
    e=F(1,100);s=F(1,200);a=F(7,10**6)
    dlo,dhi=F(1,32),F(161,5000)
    z=F(314,100)*dhi
    require((F(22,7)*dlo)**2<e and e+a<(z-z**3/6)**2)
    glimit=F(14,10000)
    require(a/(1-s)<4*glimit**2)
    require(2*glimit<dlo and 31*dhi+glimit<1)
    require((1-e)**2<=1-e and e**2/(4*(2-e)**2)<a)
    require(1-31*dlo>0 and 32*dlo==1)
    return {'sin2_each':'1/200','eps':str(e),'E_max':str(e+a),
            'd_open':[str(dlo),str(dhi)],'g_lt':str(glimit),
            'L':32,'C_labels':1,'J_labels':128,'J_bits':7}

def primitive():
    # Tangent half-angle rational points. Independently expand the four
    # coordinates of the linear coefficient of the innovation matrix.
    def uv(t):
        h=1+t*t
        return ((1-t*t)/h,2*t/h)
    def dot(x,y):return sum(u*v for u,v in zip(x,y))
    def arr(x,y):return tuple(u*v for u in x for v in y)
    def cs(x,y):return (dot(x,y),x[1]*y[0]-x[0]*y[1])
    pts=[uv(F(t,4)) for t in range(-4,5)]
    n=rev=0
    for q in pts:
        for t in pts:
            for r in pts[::2]:
                for b in pts[::4]:
                    for parity in [1,-1]:
                        # Q columns r and parity * r-perp
                        R=(r,(-r[1]*parity,r[0]*parity))
                        D=cs(t,b)
                        v=arr(q,q)
                        obs=[arr(c,D) for c in R]
                        require(dot(obs[0],obs[1])==0 and all(dot(w,w)==1 for w in obs))
                        rho=dot(q,D)
                        true=tuple(dot(v,w) for w in obs)
                        require(true==tuple(dot(q,c)*rho for c in R))
                        require(dot(true,true)==rho**2 and 2-rho**2>=1)
                        n+=1
                        rev+=int(rho<0)
    return {'matrix_checks':n,'negative_gain':rev}

if __name__=='__main__':
    print(json.dumps(dict(sweep=sweep(),grids=grids(),numerical=numerical(),primitive=primitive()),
                     sort_keys=True,indent=2))
