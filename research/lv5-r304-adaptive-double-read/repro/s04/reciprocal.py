"""R304 cubic reciprocal selectors. Entire verification uses integers and Fractions."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod

q,Q=map(F,('.452635694306432','.452635694308432'))
r,R=map(F,('.283617917258245','.283617917258445'))
P=1+q*q+2*q*r*r
H=(228,78,27,177)
D=10**11
SCALE=(9*41)**3
LIM=F(99983,100000)
T=[
    391581115675,16391196403,1109567729959,30417022002,28467394679,139086965141,581805375814,28062910290,
    203233179230,12205331763,86474345487,185896224644,16265052472,76850754364,41563221846,133430358958,
    368950720370,41748698869,192461914228,13864344297,158854483648,322870587805,637871776573,20539701792,
    197258388484,16747610410,14178505009,96674414972,76555042046,178220221671,42390483275,130637196146,
    387248027621,18715867360,196711637233,14651946389,26801886745,152295495960,110418521390,9793146321,
    1104477538153,28776707311,84650802266,178596270433,76774180021,209270628174,48363818668,106206656525,
    368024674425,26103066190,101175930331,347827541309,50720926960,154200142613,93720934613,204210185803,
    198929320046,20885521882,587818476022,48149559321,19771811980,67776266767,305222093183,28912209675,
    369848915584,33495124335,46112902244,135358672143,102391273166,345964921160,92110153915,196323534778,
    188574901988,25707399943,126277060526,15585814692,93575517677,194874095511,396797464685,30336626746,
    399176903575,14766674015,49423799824,122540046405,45051225464,127686314224,19691738573,68339825002,
    1027516789094,57368403264,489101085042,48595021432,94948703821,211237456295,313234899274,30252668213,
    77002561381,238779751686,98856003973,346021594856,216130260975,28885299156,97051045853,228380999785,
    66493858232,114250897576,371488677532,65197269289,148991608563,10377522675,295581288200,43913886269,
    77976756289,220383781076,65133576610,118382414589,809431772444,84715025785,93952561124,245970715457,
    64702489994,109217541405,185170696970,10440203619,382752239649,65953673967,283947109308,47631927681,
    78233941349,225257205750,69933240930,109699234155,252146857591,30598291865,33463084834,32739466802,
    97409562747,344883467975,456899240367,77541136260,486552731850,69223485161,305179243009,52633457200,
    86454527839,215710447163,852718845083,83201425907,230184873986,19714862363,431863940456,68046417731,
    59214893284,123528350199,97470745418,213784753909,149357279694,16409228434,88527840635,93687650849,
    87414195203,213991112971,250367436787,18131611126,863975477595,89288266582,443380530204,70420681124,
    62278893856,125049703465,19456225306,46071972163,383828863772,82736915920,84567699067,93435792203,
    81801279557,234174833008,207996423738,31446867825,221574878879,18248160601,142519721409,16754696147,
    99969434672,298977101244,99347418622,220319592630,589491196479,75019470461,91013485331,96316927867,
]

def ceil(x):
    return -(-x.numerator//x.denominator)
def uroot(n):
    # round cube root up and verify
    t=1<<((n.bit_length()+2)//3)
    while True:
        k=(2*t+n//(t*t))//3
        if k>=t:break
        t=k
    if t**3<n:t+=1
    assert (t-1)**3<n<=t**3
    return t

def small():
    U=set()
    for m,k in product(H,permutations(range(3))):
        b=tuple((m>>sum(((j>>v)&1)<<i for i,v in enumerate(k)))&1 for j in range(8))
        U.add(b)
    assert len(U)==24
    w=[[ceil(D*Q**i*R**j/P**3) for j in range(7)] for i in range(7)]
    p=[z.bit_count() for z in range(8)]
    c=0
    for a,b,f in product(U,repeat=3):
        Fv=[a[j]+2*b[j]+4*f[j] for j in range(8)]
        t=sum(max(sum(w[p[x]+p[y]][p[x^Fv[y]]+p[y^g]] for y in range(8))
                  for g in range(8)) for x in range(8))
        c=max(c,t)
    print('K33',24**3,c,'/',D,flush=True)
    assert F(c,D)<LIM**6

def patterns(w=()):
    if len(w)==6:
        if max(w)>=3:yield w
        return
    for a in range(1,max(w,default=0)+2):
        if len(w)%2 and w[-1]==a:continue
        yield from patterns(w+(a,))

def weights():
    out=[]
    for pat in patterns():
        tab=[]
        for x in range(1<<max(pat)):
            z=sum(((x>>(j-1))&1)<<a for a,j in enumerate(pat))
            u=z.bit_count()-x.bit_count()
            v=6-max(pat)-u
            assert min(u,v)>=0 and u+v<=3
            tab.append((z,SCALE*50**(u+v)//(9**u*41**v)))
        out.append((pat,tab))
    assert len(out)==83
    return out

def columns():
    assert len(T)==192 and min(T)>0
    out=[]
    for j in range(12):
        f,t=divmod(j,3)
        foraux=[]
        for y,k in product(range(2),range(4)):
            bits=[k&1,k>>1]
            bits.insert(t,y)
            a=16*j+sum(v<<(s+1) for s,v in enumerate(bits))
            foraux.append((T[a],T[a+1]))
        out.append(foraux)
    return out
def roots():
    top=[]
    for j,m in enumerate(H):
        row=[]
        for y in range(2):
            v=[]
            for x in range(8):
                e=y^((m>>x)&1)
                d=prod(T[(3*j+t)*16+2*x+y] for t in range(3))
                v.append(ceil(Q**(6*y)*R**(6*e)*D**4/(P**3*d)))
            row.append(v)
        top.append(row)
    return top

def main():
    small()
    cols=columns()
    code=weights()
    best=0
    count=0
    M=D**3
    for j,Y in enumerate(roots()):
        bmax=0
        for i,k,l in product(range(12),repeat=3):
            h=[0]*64
            for y,a in enumerate(Y):
                for t in range(64):
                    b,B=cols[i][4*y+(t&3)]
                    d,E=cols[k][4*y+((t>>2)&3)]
                    f,G=cols[l][4*y+(t>>4)]
                    z=(((a[0]*b+a[1]*B)*d+(a[2]*b+a[3]*B)*E)*f
                      +((a[4]*b+a[5]*B)*d+(a[6]*b+a[7]*B)*E)*G)
                    u=(z+M-1)//M
                    h[t]+=u*u*uroot(u*D**2)
            for w,tab in code:
                v=sum(h[t]*s for t,s in tab)
                if v>best:
                    best=v
                    peak=(H[j],i,k,l,w)
                bmax=max(v,bmax)
                count+=1
        print('central mask',H[j],ceil(F(bmax*D,SCALE*M)),'/',D,flush=True)
    print('cases',count,'worst',peak,'max',best,'/',SCALE*M,flush=True)
    assert count==4*12**3*83==573696
    assert F(best,SCALE*M)<LIM**14
if __name__=='__main__':
    main()
