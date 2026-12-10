"""Exact checks for the clean reversible line, no optional packages."""
from collections import deque
from fractions import Fraction
from math import ceil, isqrt
import json

def successors(mask, n, m):
    free = mask.bit_count() < m
    candidates = ((mask << 1)|1) & ((1<<n)-1)
    while candidates:
        a = candidates & -candidates; candidates ^= a
        if free or mask & a: yield a, mask ^ a

def bfs(n,m):
    seen={0:0}; queue=deque([0]); goal=1<<(n-1)
    while queue:
        s=queue.popleft()
        if s==goal: return seen[s]
        for _,v in successors(s,n,m):
            if v not in seen: seen[v]=seen[s]+1; queue.append(v)

def leg_histories(n,m):
    # one & mult record all placement events to date, saturated at two.
    first=(0,0,0); seen={first}; q=deque([first]); tests=0; H=m*(m+1)//2
    while q:
        mask,one,mult=q.popleft()
        if mask&(1<<(n-1)):
            tests+=1
            # Check the stronger rank inequalities interval by interval.
            prev=rank=0
            for j in range(1,n+1):
                if not mask&(1<<(j-1)): continue
                count=(one&(((1<<j)-1)^((1<<prev)-1))).bit_count()
                if count:
                    assert count+rank<=m
                    rank+=1
                prev=j
            assert one.bit_count()<=H
        for a,nxt in successors(mask,n,m):
            u,v=one,mult
            if not (mask&a):
                if one&a: u^=a; v|=a
                elif not mult&a: u|=a
            w=(nxt,u,v)
            if w not in seen: seen.add(w); q.append(w)
    return len(seen),tests

def clean(start, size):
    return list(range(start+1,start+size+1))+list(range(start+size-1,start,-1))

def double(start,size,K):
    if not size: return []
    k=K//2; assert k and size<=k*k
    pieces=[]
    while size:
        h=min(k,size); pieces.append(clean(start,h)); size-=h; start+=h
    return [j for p in pieces for j in p]+[j for p in pieces[-2::-1] for j in p[::-1]]

def plan(N,M):
    n=N-1
    # Smallest t with enough total capacity; the proof can spend a fixed ceiling instead.
    # Return no construction if no slot selection is feasible, not a nonreachability verdict.
    for t in range(M):
        S=(M-t-1)*(M-t)//2; e=max(0,n-S)
        if sum(((M-j)//2)**2 for j in range(1,t+1))>=e: break
    else: return None
    sd,dd=n-e,e; pieces=[]; start=0
    for j in range(1,M):
        K=M-j
        if j<=t:
            b=min(dd,(K//2)**2); dd-=b; piece=double(start,b,K)
        else:
            b=min(sd,K); sd-=b; piece=clean(start,b)
        if b: pieces.append(piece)
        start+=b
    assert not sd and not dd and start==n
    prefix=[i for p in pieces for i in p]; return prefix+[N]+list(reversed(prefix)),e,t

def tapered(start,b,K):
    # Clean b nodes with at most K slots, finally retain only the bth.
    if not b: return []
    assert 1<=b<=1+K*(K-1)//2 and K>=1
    left=b-1; prefix=[]; at=start
    for j in range(1,K):
        size=min(K-j,left)
        if size: prefix+=clean(at,size)
        at+=size; left-=size
    assert not left
    return prefix+[start+b]+prefix[::-1]

def levels(start,b,q,h):
    if not b: return []
    assert q>=1 and h>=1 and b<=q**h
    if h==1: return clean(start,b)
    pieces=[]; left=b
    while left:
        size=min(q**(h-1),left)
        pieces.append(levels(start,size,q,h-1)); start+=size; left-=size
    return [x for p in pieces for x in p]+[x for p in pieces[-2::-1] for x in p[::-1]]

def cubeplan(N,M):
    n=N-1; q=(M+1)//3; S=sum(1+K*(K-1)//2 for K in range(1,M-1))
    e=max(0,n-S)
    if M<2 or e>q**3: return None
    prefix=levels(0,e,q,3); start=e; left=n-e
    for j in range(2,M):
        K=M-j; b=min(left,1+K*(K-1)//2)
        prefix+=tapered(start,b,K); start+=b; left-=b
    assert not left and start==n
    return prefix+[N]+prefix[::-1],e

def verify_path(path,N,M):
    occupied={0}; peak=mids=0
    for i in path:
        a=len(occupied)-1
        assert 1<=i<=N and i-1 in occupied
        if i in occupied: occupied.remove(i)
        else: occupied.add(i)
        b=len(occupied)-1; peak=max(peak,b); mids+=a+b
    assert occupied=={0,N} and peak<=M
    return mids

def main():
    cases=reachable=unreachable=legs=lchecks=states=0
    for N in range(2,16):
      for M in range(1,N+1):
        cases+=1; L=bfs(N,M)
        if L is None: unreachable+=1; continue
        reachable+=1
        n=N-1; k=min(n,M-1); H=M*(M+1)//2
        assert L>=1+4*n-2*k+4*max(0,n-H)
        pl=plan(N,M)
        if pl: assert L<=len(pl[0])
    for n in range(1,8):
      for m in range(1,n+1):
        s,c=leg_histories(n,m); states+=s; lchecks+=c; legs+=1
    routes=steps=expansions=0
    for N in range(2,151):
      for M in range(2,min(N,28)+1):
        pl=plan(N,M)
        if not pl: continue
        path,e,t=pl; mids=verify_path(path,N,M)
        assert len(path)<=1+4*(N-1)+4*e
        D=Fraction(10,3); L=len(path); exposure=Fraction(mids,2)*D/L
        assert 0<=exposure<=M*D
        routes+=1; steps+=len(path); expansions+=int(e>0)
    cubes=cubesteps=cubewith=0
    for m in range(3,20):
      for n0 in range(2,151,3):
        for N in [n0]:
            pl=cubeplan(N,m)
            if pl:
                path,e=pl
                verify_path(path,N,m)
                assert len(path)<=1+8*(N-1)+8*e
                cubes+=1; cubesteps+=len(path); cubewith+=int(e>0)
    bounds=[]
    for N in (10**4,10**6,10**8,10**10):
        for M in (isqrt(N),isqrt(2*N),2*isqrt(N)):
            n=N-1; H=M*(M+1)//2; t=(16*n+M*M-1)//(M*M)
            assert 4*t<=M and M>=8
            S=(M-t-1)*(M-t)//2
            lb=1+4*n-2*(M-1)+4*max(0,n-H)
            ub=1+4*n+4*max(0,n-S)
            assert lb<=ub
            bounds.append([N,M,lb,ub])
    return dict(cubic_boundary_paths=cubes,cubic_boundary_toggles=cubesteps,nonempty_three_level_slot=cubewith,bfs_cases=cases,bfs_reachable=reachable,bfs_unreachable=unreachable,augmented_graphs=legs,augmented_states=states,augmented_terminal_profiles=lchecks,constructed_paths=routes,with_double_blocks=expansions,legal_toggles=steps,finite_move_intervals=bounds)
if __name__=='__main__': print(json.dumps(main(),indent=2))
