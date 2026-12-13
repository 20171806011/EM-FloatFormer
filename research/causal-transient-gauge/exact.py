"""Finite checks, integer or rational only. No large machine is allocated."""
from fractions import Fraction as F
from itertools import product
from math import comb
import json

def need(ok,cause):
    if not ok:
        raise ValueError(cause)

def ledgers():
    rows=[]
    for D in (128,130,146,160,192,256,384,512,1024):
        K,A,H,B=2**D,2**(D//2),8*D*D,2**40*2**D
        width=512*K
        need(A*A==K and D*D<=A and A>=150*D,'depth')
        need(2*D>=3*D//2+40 and D+40<=2*D,'trial lengths')
        test_nodes=sum(2**(i+1)-1 for i in range(D))
        arbiter=6*(2*width-1)*test_nodes
        run=2*2*256*width**2*8*D*D
        need(arbiter<12288*K*K and run==2**31*K*K*D*D,'tree')
        delta=K*H*B
        need(run<=delta,'tree paid duration')
        for n in sorted({128*K,257*K, (K*K//(D*D)+128*K)//2, K*K//(D*D)}):
            M=(n+3*K)*H*B
            W=2**14*K*K
            start=4*H*n
            store=4*H*(2*K-1)*8*A
            need(start+store+arbiter+1<=W,'all states')
            need(131*delta<=M and F(9*D,K)<=F(delta,3*M),'dwell')
            # Full timer discrepancy via coupling through all relevant blocks.
            leak=F(2*D*(n+12*K)*B,2*K**12)
            need(leak<=F(1,K**8),'global leak')
            # Exact Chernoff exponents for upper and lower passage tails.
            for target,cost,ticks in ((n,B,(n-K,n+K)),(8*A,B*A,(6*A,10*A))):
                for mu in ticks:
                    N=mu*cost
                    v=target-mu
                    z=1+F(v,2*mu)
                    need(F(N,cost)==mu and F(1,2)<=z<=F(3,2),'tilt')
                    need(F(v*v,6*mu)>=10*D,'passage exponent')
            fail=leak+F(4,K**10)+F(2*D,K**8)
            need(fail<=F(1,K**6),'timing reliability')
            eps=fail+F(6*D,K**8)
            need(eps<=F(1,K**5),'estimation radius')
            R=16*((1+F(24,63))*F(1,(16*K)**2)+fail/64)
            need(R<=F(1,8*K*K),'fixed cost')
            padding=leak+fail+eps+F(8*D,K)
            need(padding<=F(delta,3*M),'alias overhead')
            broad=F(13*delta+1,M-4*delta)
            need(broad<=F(15*delta,M)<=F(1,8),'broad bound')
            need(broad+padding<=F(16*delta,M),'geometric overlap')
            need(F(1,8)+broad+2*fail<=F(1,2),'TV')
            for J in (0,delta,2*delta,64*delta,M):
                scale=min(F(1),F(delta,2*J+1))
                small=F(2*min(J,delta)+1,2*J+1)
                large=F(min(J,4*delta)+min(J,9*delta)+1,2*J+1)
                need(small*(1-fail)>=scale/2 and large+padding<=15*scale,'uniform overlap')
                if J>=64*delta:
                    need(large<=F(1,8),'jitter')
            rows.append((D,n==K*K//(D*D),M.bit_length(),(start+store+arbiter+1).bit_length()))
    return dict(instances=len(rows),depths=sorted({r[0] for r in rows}),
                largest_n_budget_bit_lengths=[[d,m,w] for d,top,m,w in rows if top])

def trial_parity():
    checks=branches=0
    for h in (2,4,6,8,10,12):
        for p in (F(7,16),F(15,32),F(1,2),F(17,32),F(9,16)):
            a,b=p.numerator,p.denominator
            mass=0
            for word in product([0,1],repeat=h):
                hits=sum(word)
                if hits%2:
                    mass+=a**hits*(b-a)**(h-hits)
                branches+=1
            odd=F(mass,b**h)
            need(odd==(1-(1-2*p)**h)/2==(1-(1-2*(1-p))**h)/2,'mirror')
            need(abs(odd-F(1,2))<=F(1,2*8**h),'block bias')
            checks+=1
    return dict(length_parameter_pairs=checks,word_parameter_pairs=branches)

def upper_tail():
    # Guard tilts on complete binomial laws, including both tails and exact ties.
    checks=0
    for N in (8,16,32,64,96):
        for p in (F(1,8),F(1,4),F(1,2)):
            mu=N*p
            for r in range(2*int(mu)+1):
                v=r-mu
                z=1+v/(2*mu)
                if z==1:
                    continue
                law=[comb(N,j)*p**j*(1-p)**(N-j) for j in range(N+1)]
                bad=sum(w for j,w in enumerate(law) if (j-r)*v>=0)
                mgf=sum(w*z**j for j,w in enumerate(law))
                need(mgf==(1+p*(z-1))**N and bad*z**r<=mgf,'tilted tail')
                need(mu*(z-1)-r*(z-1)/z==-v**2/(4*mu*z)<=-v**2/(6*mu),'log cost')
                checks+=1
    return checks

def tilt_digit(q,j):
    # This finite comparison is the integer-floor rule, not a real logarithm.
    def floor(x):
        return max(y for y in range(-x,x+1) if (q/(1-q))**x*q**y>=1)
    return floor(j)-floor(j-1)

def graph():
    # Deliberately undersized replay: D=2, K=4, A=2, H=8, B=4, n=24.
    # Two-bit parity blocks, no +40, 4-site half-barriers instead of 512*K.
    def trigger(name):
        return ('timer',name,0,0,1,0)
    def tree(i,t,stage=0):
        if i==2: return trigger(t)
        return ('read',i,t,stage,4,-1)
    def update(x,bit):
        if x==('sink',): return x
        if x[0]=='timer':
            _,name,count,j,passed,xor=x
            start=name is None
            flag=2 if start else 3
            xor^=bit
            if j%2==1:
                if j//2<flag:
                    passed&=xor
                xor=0
            if j<7:
                return ('timer',name,count,j+1,passed,xor)
            count+=passed
            if count==(24 if start else 16):
                return tree(0,0) if start else ('sink',)
            return ('timer',name,count,0,1,0)
        _,i,t,stage,site,first=x
        if first<0: return ('read',i,t,stage,site,bit)
        q=F(1,2)+F(4*t+2*stage-1,64*2**i)
        e=tilt_digit(q,site)
        if first:
            r=site+(0 if e==1 and not bit else 1)
        else:
            r=site-(0 if e==-1 and not bit else 1)
        if 0<r<8: return ('read',i,t,stage,r,-1)
        if stage==0 and r==8: return tree(i,t,1)
        choice=-1 if not stage else int(r==8)
        return tree(i+1,2*t+choice)
    keys=[trigger(None)]
    lut={keys[0]:0}
    table=[]
    for x in keys:
        row=[]
        for b in (0,1):
            y=update(x,b)
            if y not in lut:
                lut[y]=len(keys)
                keys.append(y)
            row.append(lut[y])
        table.append(tuple(row))
    return keys,table,lut[('sink',)]


def dp_smoke():
    keys,table,sink=graph()
    W=len(table)
    need(W<=4*8*(24+7*16)+4*6*7+1,'register inventory')
    start=[j for j,x in enumerate(keys) if x[0]=='timer' and x[1] is None]
    name=[x[1] if x[0]=='timer' else None for x in keys]
    blank=[j for j,val in enumerate(name) if val is None]
    need(len(set(name))==8,'terminal name count')
    need(all(u==sink for u in table[sink]),'permanent erasure')
    m,delta=1152,128
    # Compare the entire joint state, not only its visible forecast.
    pa=[0]*W
    pb=[0]*W
    pa[0]=pb[0]=1
    den=1
    out=[]
    counts=[1]+[0]*23
    base=16**8
    trigger=(7*9*2)**2*16**4
    checked=0
    for t in range(m+9*delta+1):
        need(sum(pa)==den==sum(pb),'mass')
        pre=sum(pa[j] for j in start)
        need(pre==sum(pb[j] for j in start),'symmetric prefix time')
        if t%8==0:
            if t:
                counts=[z*(base-trigger)+(counts[j-1]*trigger if j else 0)
                        for j,z in enumerate(counts)]
            need(pre==sum(counts),'independent trial recurrence')
            checked+=1
        l1=sum(abs(x-y) for x,y in zip(pa,pb))
        lp=sum(abs(pa[j]-pb[j]) for j in start)
        need(4*lp==(pre if t%2 else 0),'parity mirroring on unswitched paths')
        need(l1<=2*(den-pre)+lp,'before complete window')
        need(l1<=2*(den-min(pa[sink],pb[sink])),'after complete window')
        if t in (0,1,m-4*delta,m-delta,m,m+delta,m+9*delta):
            def report(p,a):
                keep=den-sum(p[j] for j in blank)
                # blank -> midpoint; 1/2+t/64 is the leaf centre
                mse=sum(cnt*(32+(label or 0)-4*a)**2 for cnt,label in zip(p,name))
                return dict(retained_ppm=10**6*keep//den,sink_ppm=10**6*p[sink]//den,
                            mse_ppb=10**9*mse//(den*64**2))
            out.append(dict(t=t,pre_ppm=10**6*pre//den,
                            raw_TV_ppm=10**6*l1//(2*den),
                            left=report(pa,7),right=report(pb,9)))
        if t==m+9*delta:
            break
        qa=[0]*W
        qb=[0]*W
        for j,(u,v) in enumerate(table):
            x,y=pa[j],pb[j]
            if x or y:
                qa[u]+=9*x
                qa[v]+=7*x
                qb[u]+=7*y
                qb[v]+=9*y
        pa,pb=qa,qb
        den*=16
    return dict(W=W,L=len(set(name)),timesteps=t+1,trial_checks=checked,
                m=m,delta=delta,records=out)

def clocks():
    checks=boundaries=0
    for delta in (1,2,7,16):
        m=131*delta
        for J in sorted({0,1,delta-1,delta,delta+1,9*delta,64*delta,m}):
            small=sum(m-delta<=t<=m+delta for t in range(m-J,m+J+1))
            big=sum(m-4*delta<=t<=m+9*delta for t in range(m-J,m+J+1))
            need(small==2*min(J,delta)+1 and big==min(J,4*delta)+min(J,9*delta)+1,'bands')
            boundaries+=1
        for s in (F(1,2),F(9,10),F(m-1,m),F(2*m-1,2*m)):
            lo=m-4*delta
            hi=m+9*delta
            mass=(1-s)*s**lo
            for t in range(lo,hi+1):
                need((t+1)*mass<=1,'geometric atom')
                if s==F(2*m-1,2*m) and t<=m:
                    need(4*m*mass>=1,'centred atom')
                mass*=s
                checks+=1
            need(s**lo-s**(hi+1)<=F(15*delta,m),'geometric window')
    return dict(uniform_bands=boundaries,geometric_atoms=checks)

if __name__=='__main__':
    print(json.dumps(dict(budgets=ledgers(),parity=trial_parity(),tilts=upper_tail(),
                          clocks=clocks(),reduced=dp_smoke()),sort_keys=True,indent=2))

