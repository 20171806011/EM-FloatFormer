from collections import deque
from fractions import Fraction as F
from random import Random

def shortest(pred,wt,cap):
    goal=1<<(len(wt)-1)
    p={0:None}
    q=deque([0])
    while q:
        a=q.popleft()
        if a==goal:
            path=[]
            while a:
                a,v=p[a]
                path.append(v)
            return path[::-1]
        for v,args in enumerate(pred):
            if a&args==args:
                b=a^(1<<v)
                if b not in p and live(b,wt)<=cap:
                    p[b]=a,v
                    q.append(b)
    return None

def live(s,wt):
    return sum(w for i,w in enumerate(wt) if (s>>i)&1)

def run(path,times,pred,w,a,cap):
    s=0; e=F(0); drops={}
    for j,v in enumerate(path):
        assert s&pred[v]==pred[v]
        if s>>v&1:
            drops[v]=j
            sign=0
        else:
            sign=1
        q=s^(1<<v)
        assert live(q,w)<=cap
        t=times[j]
        e+=a[v][sign]/t+(F(live(s,w)+live(q,w),2))*t
        s=q
    assert s==1<<(len(w)-1)
    return e

def pairs(path):
    last={}
    seen=set()
    for j,v in enumerate(path):
        if v in seen:
            seen.remove(v)
            last[v]=j
        else:
            if v in last:
                yield last.pop(v),j,v
            seen.add(v)

r=Random(20261210)
cases=edits=tight=0
for n in range(3,9):
    for trial in range(28):
        # A mandatory chain plus optional forward dependencies; a nonempty peak constraint is tested.
        pred=[0]+[(1<<(i-1)) | r.randrange(1<<i) for i in range(1,n)]
        w=[r.randrange(1,6) for _ in range(n)]
        a=[(F(r.randrange(1,13)),F(r.randrange(1,13))) for _ in range(n)]
        for M in range(max(w),sum(w)):
            path=shortest(pred,w,M)
            if path is None:
                continue
            cases+=1
            durations=[F(r.randrange(1,6),50) for _ in path]
            D=sum(durations)
            e=run(path,durations,pred,w,a,M)
            found=False
            for i,j,v in pairs(path):
                found=True
                new_path=path[:i]+path[i+1:j]+path[j+1:]
                new_t=durations[:i]+durations[i+1:j]+durations[j+1:]
                e2=run(new_path,new_t,pred,w,a,M+w[v])
                assert len(new_path)==len(path)-2 and sum(new_t)<D
                d=durations[i]+durations[j]
                aug=sum(durations[i+1:j])
                assert e-e2 >= a[v][0]/durations[i]+a[v][1]/durations[j]+(min(w)+F(w[v],2))*d-w[v]*aug
                edits+=1
                amin=min(min(z) for z in a)
                wmax=max(w)
                if D*D*wmax*wmax <= 16*amin*(min(w)+F(3*wmax,2)):
                    assert e>e2
                    tight+=1
            assert found
assert edits and tight
print(f"{cases} feasible weighted graph/cap cases, {edits} legal matched edits, {tight} strictly positive certified tight cases")
