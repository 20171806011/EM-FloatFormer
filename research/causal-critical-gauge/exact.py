"""Finite integer and rational checks for a two-look critical calendar."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json

def check(ok):
    if not ok:
        raise ArithmeticError("exact check failed")

def ceil(x,y):
    return (x+y-1)//y

def ledger():
    rows=[]
    for q in (16,17,18):
        D=1<<q
        K=1<<D
        A=1<<(D//2)
        J=1<<(D-2*q-3)
        B=1<<(D+40)
        H=8*D**2
        delta=K*H*B
        a=8*delta
        n=(K//D)**2
        t0=n*H*B
        G=delta//D
        z=G//1024
        U=J*z
        N=t0+3*delta
        b=t0+a
        h=ceil(16*K,isqrt(D))
        d=h*H*B
        w=a-8*d
        check(K==D*(K//D) and t0==J*a and a==8*D*G and G==2**43*K*K*D)
        check(n>=128*K and K==8*J*D**2 and 1024*z==G and 64*z<=a<=U)
        check(24*U<=N and U%2==N%8==0 and N<16*D*J*G)
        check(4*1024**2*K<=J**2 and 2**312*D**2<=isqrt(A))
        check(2**32*K**2*D==z//2 and 512*2**10*D**2<=A)
        check(4*H*n+12288*K*K+4*H*(8*A)*(2*K-1)+1<=2**14*K**2)
        check(64*d<=a and 8*d<=delta and d*isqrt(D)<=32*delta)
        check((J-2)*(a+G)>=N and 2*(3*delta+d)<a and 3*delta+d<w)
        check(4*1024**2*64*D**2*isqrt(A)*2<=A)
        check(F(4,D**2)+F(1,isqrt(A))+F(9*G+2*z+1,a+G)<=F(2,D))
        check(16*(F(1+F(24,63),256*K**2)+F(2,64*D))<=F(1,D))
        check(16*(F(1+F(24,63),256*K**2)+F(1,64*K**6))<=F(1,8*K*K))
        # The explicit dyadic comparison with the ceiling involving sqrt(D)
        # is made without rounding sqrt(D) to a floating-point value.
        M=J+1+isqrt((64*J)**2//D)
        if D*(M-J-1)**2<(64*J)**2:
            M+=1
        check(D*(M-2-J)**2<(64*J)**2<=D*(M-1-J)**2)
        check(J<M<=2*J and M*w>=N and b-9*d>=N)
        check((J//2+1)*(a+z)*3<=2*N)
        vmax=isqrt(D)//64
        check(vmax>=1 and (128*vmax)**2>=D)
        for v in range(1,vmax+1):
            check(24*v<=K//D and (64*v)**2<=D)
            check(D*(1<<(288*v*v+24))<=v*isqrt(A))
            low=J+v*J//(256*D)
            check((low+1)*a<=(J+1)*a+v*J*G//32 and low<M)
            # Piecewise affine in the number of late slots. Test every
            # breakpoint and its neighboring integer, not a uniform grid.
            slots=low+1
            transitions=(0,slots,J//8,slots-(3*N//4)//(a+z),(N//4-3*U)//(a-v*G))
            candidates={x+e for x in transitions for e in range(-2,3) if 0<=x+e<=slots}
            for right in candidates:
                left=slots-right
                miss=max(0,3*N//4-left*(a+z))+max(0,N//4-3*U-right*(a-v*G))
                check(16*miss>=v*J*G)
            rows.append(dict(q=q,v=v,lower_exponent=288*v*v+24,
                             critical_bits=D-2*q-2,loose_bits=D-2*q-3,
                             checked_integer_breakpoints=len(candidates)))
    return rows

def tails():
    # Independent exact binomial recurrence, a toy horizon in trial units.
    # p_trial=1/4 is the worst allowed p_trial for the modular lemma,
    # not the astronomical physical pre-clock's actual probability.
    rows=[]
    for r,v in ((24,1),(32,1),(48,2),(64,2)):
        n=r*r
        for prefix in (0,n,2*n):
            for side in (-1,+1):
                m=4*(n+side*v*r)-prefix
                y=0 if prefix==0 else (prefix//4+side*(2*r-1))
                check(0<=y<=prefix and abs(4*y-prefix)<8*r and y<n)
                check(3*m>=4*n and m<=5*n)
                # side=-1: favor premature trigger; side=+1: favor delay.
                shifted=m//4-side*6*v*r
                check(m%4==0 and 0<shifted<m and shifted<=2*n)
                scale=1<<(2*m)
                term=3**m
                mass=central=total=0
                for count in range(m+1):
                    cross=(y+count<n) if side==1 else (y+count>=n)
                    if cross:mass+=term
                    if abs(count-shifted)<2*r:
                        central+=term
                        check(cross)
                    total+=term
                    if count<m:
                        term,res=divmod(term*(m-count),3*(count+1))
                        check(not res)
                check(total==scale and mass>=central and central*(4<<288*v*v)>=scale)
                rows.append(dict(r=r,v=v,prefix=prefix,side=side,y=y,
                                 scaled_tail_floor=(mass<<96)//scale,
                                 central_floor_log2=central.bit_length()-1-2*m))
    return rows

def mirror():
    # Two 4-bit blocks; at the first partial-parity cut choose the second
    # by an arbitrary binary policy, including early sealing without a cut.
    # Length 0 is the empty prefix, 8 the end of a completed block.
    words=[]
    for w in product((0,1),repeat=8):
        cnt=sum(w)
        whole=(sum(w[:4])%2,sum(w[4:])%2)
        states=[sum(w[(t//4)*4:t])%2 for t in range(9)]
        words.append((whole,states,7**cnt*9**(8-cnt),9**cnt*7**(8-cnt)))
    check(sum(u[-2] for u in words)==sum(u[-1] for u in words)==16**8)
    check(sum(u[-2] for u in words if u[1][1])==7*16**7)
    check(sum(u[-1] for u in words if u[1][1])==9*16**7)
    cases=atoms=0
    worst=F(1)
    for t in range(8):
        for choices in product([-1]+list(range(t+1,9)),repeat=2):
            buckets={}
            cases+=1
            for whole,states,a,b in words:
                s=states[t]
                t2=choices[s]
                key=(whole,s,t2,None if t2<0 else states[t2])
                x,y=buckets.get(key,(0,0))
                buckets[key]=(x+a,y+b)
            for a,b in buckets.values():
                check(0<a<=3*b and 0<b<=3*a)
                # Minimum of the weighted pair's squared error over z.
                check(6*b>=a+b)
                worst=max(worst,F(a,b),F(b,a))
                atoms+=1
    check(1<worst<3)
    return dict(policies=cases,word_paths=cases*len(words),atoms=atoms,
                max_ratio=str(worst),first_partial_odd=['7/16','9/16'])

def dither():
    # Reduced integral schedules, not the original probability bounds.
    # Check the rotated residues, including last offset and both clamps.
    schedules=paths=clamps=guarantees=0
    checks=0
    for a,G,z in ((16,2,1),(24,4,1),(32,4,2)):
        S=a+G
        J=ceil(2*S+3*a//8,G)+1
        t0=J*a
        N=t0+3*a//8
        T=N-1
        hi=T+N
        check(N<=(J-2)*S)
        for y in range(N):
            schedules+=1
            times=[]
            for u in range(S):
                i,rem=divmod(y+u,S)
                check(0<=i<J-1)
                raw=t0+a//2-u+i*S+S//2
                actual=max(T+1,min(hi,raw))
                check(T<actual<=hi and raw==t0+a//2+y+S//2-rem)
                times.append((rem,actual))
                clamps+=int(raw!=actual)
            check(sorted(x[0] for x in times)==list(range(S)))
            for e in range(a//2+2):
                safe=sum(abs(S//2-rem)+e<a//2 for rem,_ in times)
                check(safe+2*e+1>=a)
                checks+=1
            for j in (max(0,y-2),y,min(N-1,y+3)):
                for p in (t0-G,t0,t0+G):
                    f=z//2
                    hold=a-z//2
                    e=abs(y-j)+abs(p-t0)+z
                    check(p+f<=N<p+f+hold)
                    for rem,actual in times:
                        paths+=1
                        if abs(S//2-rem)+e<a//2:
                            check(j+p+f<=actual<j+p+f+hold)
                            guarantees+=1
    check(clamps and guarantees)
    return dict(offset_tables=schedules,residue_bounds=checks,
                phase_paths=paths,safe_paths=guarantees,clipped_times=clamps)

if __name__=='__main__':
    print(json.dumps(dict(ledgers=ledger(),tails=tails(),mirror=mirror(),dither=dither()),
                     sort_keys=True,indent=2))

