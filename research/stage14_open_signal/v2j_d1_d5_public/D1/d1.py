"""Public D1; stdlib only. No samples read, fitted or saved. See D1.md."""
from fractions import Fraction as Q
from math import ceil, floor, fsum, ulp
from struct import pack,unpack
from hashlib import sha1
import json,sys

N,T=1024,128
# P/ID/H, FP32 then BF16: A=mean |c|, D=mean |h|, S=mean h, W.
rows=[
    [13.344511955976486,61.991573721170425,-61.906379133462906,432],
    [13.346394687891006,61.99816486239433,-61.91325268149376,432],
    [10.368542045354843,9.742426306009293,-0.7206573784351349,512],
    [10.370591044425964,9.73958534002304,-0.7226852178573608,512],
    [10.950851857662201,85.23244619369507,-85.23244619369507,424],
    [10.949305921792984,85.2350705564022,-85.2350705564022,424],
]
def verify_input(b):
    assert sha1(b"blob %d\0"%len(b)+b).hexdigest()=="4d1c55b533a2975ff509e090bb9b0754eb7196d6"
    j=json.loads(b)
    for i,r in enumerate(rows):
        s=("phase2_promotion","in_dist_same_regime","phase2_heldout_tpl")[i//2]
        prec=("fp32","bf16")[i%2]
        key="onset_and_offset/full116/"+s
        m=j["timing_moments"][key+"/2241900/"+prec]
        assert [m[k] for k in ("mean_abs_center_samples","mean_abs_halfwidth_samples",
                "mean_signed_halfwidth_samples")]+[j["WBL"][key]["W_by_precision"][prec]]==r

def ranges(a,p,v,f,paired):
    # totals over N rows. Blocks (size, sum of |c|, sum of h) are constant inside.
    d=p+v
    seen=[]
    def example(*blocks):
        assert all(n>0 and x>=0 for n,x,h in blocks)
        assert tuple(map(sum,zip(*[(n,x,max(h,0),max(-h,0)) for n,x,h in blocks])))==(N,a,p,v)
        bad=sum(n for n,x,h in blocks if x+abs(h)>n*T)
        assert not paired or f<=bad<=2*f
        tags=[lambda x,h:h<0, lambda x,h:h>0,lambda x,h:h==0,
              lambda x,h:-h>x,lambda x,h:h>x,lambda x,h:abs(h)>x,
              lambda x,h:abs(h)<x,lambda x,h:abs(h)==x]
        seen.append([sum(n for n,x,h in blocks if fn(x,h)) for fn in tags])
    if f:
        j=int(p>0); m=N-f-j; b=(f-1)*Q(1025,8); z=(f-1)*65
        # Concentrate each sign; spread all but one sign; realize all strict opposites.
        example((1,0,-v),(f-1,b,0),(m,a-b-p-j,0),*([(1,p+1,p)] if j else []))
        example((1,0,-v),(f-1,b,(f-1)*p/(N-1)),(N-f,a-b,(N-f)*p/(N-1)))
        example((f,0,-200*f),(m,a,-v+200*f),*([(1,0,p)] if j else []))
        # At most one nontie is necessary. Maximize the number of outward rows.
        example((1,0,a-d),(f-1,z,-z),(m,a-p-z,-(a-p-z)),*([(1,p,p)] if j else []))
        k=f if paired else 1
        example((k,a,-v),(N-k,0,p))
        target=[(1,N-j),(j,(N-1)*j),
                (0,N-1-j),(1,N-j),(0,(N-k)*j),(1,N),(0,N-1),(0,N-1)]
    else:
        # ID: W=512 makes every member satisfy |c|+|h|<=128. With no W
        # a deliberately inactive cap 10^6 is bigger than the entire mass.
        K=T if paired else 10**6
        mp,mv=ceil(p/K),ceil(v/K)
        e=ceil((a-d)/K)
        example((mp,0,p),(mv,0,-v),(N-mp-mv,a,0))
        example((N//2,p+(a-d)/2,p),(N//2,v+(a-d)/2,-v))
        example((mp,0,p),(N-mp,a,-v))
        example((mv,0,-v),(N-mv,a,p))
        for h,g in ((p,-v),(-v,p)):
            r=floor((a+abs(g)-abs(h))/K)+1
            x=min(a,r*K-abs(g))
            example((r,x,g),(N-r,a-x,h))
        for x in (a-d,min(e*K,a)):
            example((e,x,0),((N-e)//2,(a-x)*p/d,p),
                    (N-e-(N-e)//2,(a-x)*v/d,-v))
        target=[(mv,N-mp),(mp,N-mv),(0,N-mp-mv),
                (0,N-1-floor((a+p-v)/K)),(0,N-1-floor((a+v-p)/K)),
                (0,N-e),(e,N),(0,N-e)]
    got=[(min(vv),max(vv)) for vv in zip(*seen)]
    assert got==target,(got,target)
    return got,len(seen)

def binary32(v):
    y=unpack("f",pack("f",v))[0]
    assert Q(y)==v
    return y

def check_h(A,D,S,W,perturb):
    # Artificial dyadic pages, not hidden targets. All normalized predictions
    # exactly binary32, 0 < L < R < 8192. True endpoints 160 and 1952.
    a,d=Q(A)*N,Q(D)*N
    t,w=160,1792
    u=Q(2)**-13
    g=Q(2)**-37 if perturb else 0
    rows=[(u-g,w+u),(u-g,w+u),(u/4+g,3*u/4+g)]
    def put(c,h):
        rows.append((t+c-h,t+w+c+h))
    for _ in range(85): put(0,-150)
    # Two correction rows with c near +10 and -10; left endpoint <256.
    aa,dd=a-(3*t+w//2-5*u/2)-20,d-w//2+u/4-85*150-128
    ra,rd=aa%1,dd%1
    put(10+(rd+ra)/2,-64-(rd+ra)/2)
    put(-10+(rd-ra)/2,-64-(rd-ra)/2)
    for i in range(934):
        put(int(aa)//934+int(i<int(aa)%934), -(int(dd)//934+int(i<int(dd)%934)))
    assert len(rows)==N
    edges=[]
    for l,r in rows:
        assert 0<l<r<8192
        edges.append((binary32(Q(l)/8192)*8192-t,binary32(Q(r)/8192)*8192-(t+w)))
    good=[max(abs(l),abs(r))<=T for l,r in edges]
    assert sum(x and y for x,y in zip(good[:512],good[512:]))==W
    means=[fsum(fn(l,r) for l,r in edges)/(2*N)
           for fn in (lambda l,r:abs(l+r),lambda l,r:abs(r-l),lambda l,r:r-l)]
    assert means==[A,D,S]
    H=[(Q(r)-Q(l))/2 for l,r in edges]
    assert sum(max(v,0) for v in H)==g and sum(v>0 for v in H)==2*int(perturb)
    assert sum(abs(h) for h in H)==d+g and sum(H)==-d+g

if __name__=="__main__":
    if not __debug__: raise SystemExit("assertions required")
    if len(sys.argv)>1: verify_input(open(sys.argv[1],"rb").read())
    print("n=1024. Each count column is a marginal min:max, not a simultaneous box.")
    print("p,v,min_in,min_out,min_same in samples per member; counts h-,h+,h0,in,out,opp,same,tie")
    ncase=0
    for i,(A,D,S,W) in enumerate(rows):
        a,d,s=[N*Q(x) for x in (A,D,S)]
        p,v=(d+s)/2,(d-s)/2
        print(("P","ID","H")[i//2],("FP32","BF16")[i%2],
              " ".join("%.9f"%(val/N) for val in (p,v,max(0,v-a),max(0,p-a),max(0,a-d))))
        for paired in [False,True]:
            vals,k=ranges(a,p,v,512-W,paired)
            ncase+=k
            print(" +W " if paired else " mom"," ".join("%d:%d"%r for r in vals))
        if D==-S:
            assert N*Q(ulp(D))/2==Q(2)**-37
            for b in [False,True]: check_h(A,D,S,W,b)
    print("PASS:",ncase,"rational block witnesses; four synthetic H binary32 fixtures,")
    print("each pair reproduces its three published moments and W, with zero vs two positive h per precision.")

