"""盲检 B。只从标准输入读协议和一个通道。无文件/网络访问，无主算法依赖。
把成对对手界转成兼容图，枚举全部极大团并独立找策略，再做精确覆盖。
固定分母的策略只给可行证书。找不到立即失败，不把网格缺口当连续下界。
"""
import json, sys, math
from fractions import Fraction
from itertools import product, combinations
from functools import lru_cache
if not __debug__: raise SystemExit('run without -O')
F=Fraction
args=json.load(sys.stdin)
assert set(args)=={'protocol','channel'}
p=args['protocol']
C=[[F(z) for z in row] for row in args['channel']['P_x_given_theta']]
ncol=len(C[0])
prior=list(map(F,p['source']['prior']))
assert len(C)==len(prior)==4 and sum(prior)==1
assert all(len(row)==ncol and min(row)>=0 and sum(row)==1 for row in C)
qvals=list(p['score']['queries'].values())
reject=F(p['score']['refuse'])
# Posterior risks from unnormalized joint masses, independently of the main program.
r=[]; masses=[]
for j in range(ncol):
    m=[prior[i]*C[i][j] for i in range(4)]
    assert sum(m)>0
    masses.append(sum(m)); block=[]
    for q in qvals:
        one=sum(m[i] for i in range(4) if q[i]==1)
        risk=[one,sum(m)-one,reject*sum(m)]
        block.append([(a-min(risk))/sum(m) for a in risk])
    r.append(block)
assert sum(masses)==1
unit=math.lcm(*(a.denominator for b in r for t in b for a in t),*(F(d).denominator for d in p['score']['gates']))
cost=[[[int(a*unit) for a in t] for t in b] for b in r]
assert all(F(c,unit)==a for b,u in zip(r,cost) for t,v in zip(b,u) for a,c in zip(t,v))
# Twice the best lower bound from the uniform prior on each pair, for a common query.
sep=[[max(min(v+w for v,w in zip(t,s)) for t,s in zip(x,y)) for y in cost] for x in cost]
all_mix=[(i,j,12-i-j) for i in range(13) for j in range(13-i)]
dot=lambda st,t:sum(a*b for a,b in zip(st,t))
abstain=(0,0,12)
def members(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def run(rule,D):
    n=1 if rule=='single' else 2
    avg=rule=='avg2'
    words=list(product(range(ncol),repeat=n))
    full=(1<<len(words))-1; lim=unit*F(D)
    assert lim.denominator==1
    lim=int(lim)
    adj=[0]*len(words); edge_count=0
    for i,j in combinations(range(len(words)),2):
        h=[sep[x][y] for x,y in zip(words[i],words[j])]
        if (sum(h)>2*n*lim if avg else max(h)>2*lim):
            edge_count+=1
        else:
            adj[i]|=1<<j; adj[j]|=1<<i
    def maximal(R,P,X):
        if not (P|X):
            yield R
            return
        pivot=max(members(P|X),key=lambda z:(P&adj[z]).bit_count())
        for u in members(P&~adj[pivot]):
            b=1<<u
            yield from maximal(R|b,P&adj[u],X&adj[u])
            P^=b; X|=b
    sets=sorted(maximal(0,full,0))
    # Search for explicit local policies on each extremal set. Only positive certificates are accepted.
    def certify(S):
        samples=[words[i] for i in members(S)]
        for free in (range(n) if avg else [-1]):
            dec=[]
            for k in range(n):
                table=[]
                for qi in range(len(qvals)):
                    if avg and k!=free: table.append(abstain);continue
                    inequalities=set()
                    for w in samples:
                        budget=lim
                        if avg:
                            budget=2*lim-max(row[2] for row in cost[w[1-k]])
                        inequalities.add((tuple(cost[w[k]][qi]),budget))
                    hit=next((a for a in all_mix if all(dot(a,t)<=12*b for t,b in inequalities)),None)
                    if hit is None:break
                    table.append(hit)
                if len(table)!=len(qvals):break
                dec.append(table)
            if len(dec)==n:
                for w in samples:
                    per=[max(dot(a,t) for a,t in zip(policy,cost[x])) for x,policy in zip(w,dec)]
                    assert (sum(per)<=12*lim*n if avg else max(per)<=12*lim)
                return dec
        raise AssertionError('pair relaxation lacks full strategy certificate')
    family=[{"mask":hex(s),"size":s.bit_count(),"policy_12":certify(s)} for s in sets]
    ids=[[i for i,s in enumerate(sets) if s>>j&1] for j in range(len(words))]
    @lru_cache(None)
    def solve(uncovered):
        if not uncovered:return ()
        u=min(members(uncovered),key=lambda j:len(ids[j]))
        return min(((i,)+solve(uncovered&~sets[i]) for i in ids[u]),key=len)
    solution=solve(full)
    assert (full & ~__import__('functools').reduce(int.__or__,[sets[i] for i in solution],0))==0
    alpha=max(s.bit_count() for s in sets)
    return {"D":D,"rule":rule,"N":len(words),"K":len(solution),"alpha":alpha,
            "coarse":(len(words)+alpha-1)//alpha,"edges":edge_count,
            "family":family,"solution_family_indices":solution,"dp_states":solve.cache_info().currsize}
print(json.dumps({"unit":unit,"X_mass":[str(x) for x in masses],
                  "checks":[run(rule,d) for d in p['score']['gates'] for rule in p['score']['rules']]},
                 separators=(',',':'),sort_keys=True))
