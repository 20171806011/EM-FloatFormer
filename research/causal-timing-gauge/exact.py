"""Exact finite tests for the time-of-read experiment, using the standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt
import json

def need(ok,cause):
    if not ok:
        raise ValueError(cause)

def ledgers():
    cases=0
    depths=(65536,65538,66048,131072)
    for D in depths:
        K,A=1<<D,1<<(D//2)
        H,B=8*D**2,1<<(D+40)
        delta=K*H*B
        u=isqrt(D)
        h=(16*K+u-1)//u
        d=h*H*B
        need(256*K*K<=h*h*D<=1024*K*K and 8*h<=K,'rounding')
        need(2**32*K*K*D<=d,'duration')
        need(10*D*96*A**3<=h*h,'hold exponent')
        need(9*2**10*2**32<=3**32,'duration tail')
        for n in (128*K,513*K,K*K//(D*D)):
            t0=n*H*B
            m=t0+3*delta
            x=t0-d
            need(10*D*12*n<=h*h,'prefix exponent')
            need(D*(n+12*K)*B<=K**4,'joint coupling')
            need(D**2*x<=K*delta,'prefix cost')
            need(2*D**3+3<=K,'near-pair width')
            for R in (1,2,3,17,100003):
                for J in (1,5,73):
                    a,b=8*delta,t0+8*delta
                    low_list,low_feed=J*R*(a-4*d),J*((R-1)*(b-2*d)+a-4*d)
                    need(low_list>0 and low_list<=low_feed,'access ordering')
                    if R==1:
                        need(low_list==low_feed,'one observation')
                    if R>=2:
                        need(low_feed>=m,'two observations at one lifetime')
                    # u0=16/floor(sqrt(D)) is rational and >= 16/sqrt(D).
                    # Replace each denominator loss by this larger quantity.
                    bill_f=J*((R-1)*(b+3*d)+a+4*d)
                    bill_l=J*R*((a+4*d)*K+2*D*x)
                    lead_f=J*((R-1)*b+a)
                    lead_l=J*R*a
                    need(low_list*u>=lead_l*(u-16),'list lower')
                    need(low_feed*u>=lead_f*(u-16),'feedback lower')
                    need(bill_f*u*u<=lead_f*(u+64)*(u-16),'feedback upper')
                    need(bill_l*u*u<=lead_l*(u+64)*(u-16)*K,'list upper')
                    cases+=1
    return dict(depths=depths,instances=cases)

def segmented():
    # All internal cuts in three complete even-length blocks.  A complete
    # parity and every cut parity are jointly simulated on the same word.
    words=[]
    for word in range(1<<12):
        state=0
        obs=0
        for i in range(12):
            if i%4==0:
                state=0
            state^=(word>>i)&1
            obs|=state<<i
        j=word.bit_count()
        words.append((obs,9**j*7**(12-j)-8**12))
    full=sum(1<<i for i in (3,7,11))
    cuts=[i for i in range(12) if i%4!=3]
    def tv(mask):
        d={}
        for obs,w in words:
            x=obs&mask
            d[x]=d.get(x,0)+w
        return F(sum(map(abs,d.values())),2*16**12)
    count=0
    for h in range(10):
        for subset in combinations(cuts,h):
            mask=full+sum(1<<i for i in subset)
            gap=tv(mask)
            need(gap<=F(3,2*8**4)+F(2*h,16),'joint parity')
            count+=1
    # Adjacent snapshots of the same parity state disclose an individual bit.
    a,b=tv(1<<2),tv(1<<3)
    both=tv((1<<2)+(1<<3))
    need(both>=F(1,16)>a+b,'separate marginals are not a joint bound')
    return dict(masks=count,words_per_mask=len(words),tv_first=str(a),
                tv_second=str(b),tv_joint=str(both))

def calendars():
    # Idealized band checks: counting upper charges, not the true minimax law.
    N=9
    x,b=4,2
    allset=(1<<N)-1
    out=[]
    for R in (1,2,3):
        pats=[]
        for times in combinations(range(N+x+b-1),R):
            fixed=adaptive=0
            for tau in range(N):
                if any(tau+x<=t<tau+x+b for t in times):
                    fixed|=1<<tau
                if any(tau<=t<tau+x+b for t in times[:-1]) or tau+x<=times[-1]<tau+x+b:
                    adaptive|=1<<tau
            need(fixed.bit_count()<=R*b,'prelist count')
            need(adaptive.bit_count()<=(R-1)*(x+b)+b,'idle trace count')
            pats.append((fixed,adaptive))
        data=[]
        for col in (0,1):
            sets={row[col] for row in pats}
            best=[max((s&mask).bit_count() for s in sets) for mask in range(1<<N)]
            values=[best[mask]+best[allset^mask] for mask in range(1<<N)]
            bound=2*((R-1)*(x+b)+b if col else R*b)
            need(max(values)==min(N,bound),'two hints')
            data.append(dict(classes_tested=len(values),min_cover=min(values),max_cover=max(values)))
        out.append(dict(R=R,schedules=len(pats),fixed=data[0],adaptive=data[1]))
    return out

# Reuse precisely the previous package's toy transitions; the new test below
# reads one and the same trajectory twice instead of restarting its clock.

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



def replay():
    # All ages 0..191 are necessarily pre-activation of the comparison tree:
    # 24 successful eight-bit trials require at least 192 bits.
    keys,table,sink=graph()
    n,H,B,K=24,8,4,4
    endB=(n+3*K)*B
    last=endB*H+191
    root=keys.index(('read',0,0,0,4,-1))
    code=[x[1]+4 if x[0]=='timer' and x[1] is not None else 0 for x in keys]
    need(code[sink]==0 and len(set(code))==8,'physical tap')
    out=[]
    for a in (7,9):
        # D[0][t] is the unconditional terminal-law numerator after t whole
        # trials' worth of symbols, from a fresh tree root. It also includes
        # all hold and permanent-blank paths.  All denominators are 16**(8*t).
        base=16**H
        success=(2*a*(16-a))**2*16**4
        D=[[]]
        z=[0]*len(keys)
        z[root]=1
        for tick in range(endB*H+1):
            if tick%H==0:
                y=[0]*8
                for x,val in enumerate(z):
                    y[code[x]]+=val
                need(sum(y)==16**tick,'tree mass')
                D[0].append(y)
            if tick==endB*H:
                break
            fresh=[0]*len(keys)
            for x,val in enumerate(z):
                if val:
                    u,v=table[x]
                    fresh[u]+=(16-a)*val
                    fresh[v]+=a*val
            z=fresh
        # D[h][t] includes h more successful triggers before entering the tree.
        for h in range(1,n+1):
            D.append([[1]+[0]*7])
            for t in range(1,endB+1):
                D[h].append([x*(base-success)+y*success
                             for x,y in zip(D[h][t-1],D[h-1][t-1])])
                need(sum(D[h][t])==base**t,'countdown')
        # The correction ignores current partial pass/parity, so average
        # over the complete current trial *once*.  Treating the current
        # partially used trial as an additional fresh trial would be wrong.
        cases=nodes=splices=0
        worst=F(0)
        retain=[]
        for k in range(24):
            first=[comb(k,j)*success**j*(base-success)**(k-j) for j in range(k+1)]
            for r in range(endB-k+1):
                for c in range(8):
                    need(sum(x*D[n-j][r][c] for j,x in enumerate(first))==D[n][k+r][c],
                         'same stream')
                    splices+=1
            law=[sum(x*D[n-j][endB-B*j][c]*base**(B*j)
                     for j,x in enumerate(first)) for c in range(8)]
            den=base**(k+endB)
            need(sum(law)==den,'feedback law')
            for pos in range(H):
                age=k*H+pos
                tau=191-age
                cases+=1
                for j in range(k+1):
                    second=191-pos+(n-j+3*K)*B*H
                    need(191<second<=last,'strict time')
                    need(second-tau==H*(k+endB-B*j),'partial trial')
                    nodes+=1
            worst=max(worst,F(sum(z*(32+(c-4 if c else 0)-4*a)**2
                                  for c,z in enumerate(law)),den*64**2))
            retain.append(F(den-law[0],den))
        out.append(dict(p=f'{a}/16',offsets=cases,edges=nodes,splice_cells=splices,
                        min_retained_ppm=int(10**6*min(retain)),worst_mse_ppb=int(10**9*worst)))
    return dict(states=len(keys),absolute_deadline=last,reads=2,rows=out)

if __name__=='__main__':
    print(json.dumps(dict(ledgers=ledgers(),segmented=segmented(),calendar=calendars(),
                          reduced=replay()),indent=2,sort_keys=True))

