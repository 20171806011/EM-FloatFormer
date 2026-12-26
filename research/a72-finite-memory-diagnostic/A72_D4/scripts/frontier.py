"""主表的补充推论。固定原先的候选容量，求各容量的精确极小极大风险。
此补充在揭盲后编写，不参与盲检，也没有改变冻结判断或阈值。
"""
import sys,json,time,math
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'scripts'))
from score import costs,degenerate,score
if not __debug__:raise SystemExit('Use assertions')
pr=json.loads((root/'protocol.json').read_bytes())
q=list(pr['score']['queries'].values())
law=json.loads((root/'inputs/main.json').read_bytes())['P_x_given_theta']
T=costs(law,pr['source']['prior'],q,F(pr['score']['refuse']))
for x in range(8):
    for i,fn in enumerate(q):
        v=T[x]['r'][i]
        assert [v[fn[x%4]],v[1-fn[x%4]],v[2]]==([0,F(3,4),F(5,16)] if x<4 else [F(1,32),F(3,32),0])
def adversary(words,weights,Q):
    """同一个问题向量，对同一个标签中的词取指定权。返回每位置的动作代价下界。"""
    assert min(weights)>=0 and sum(weights)==1 and len(words)==len(weights)
    return [min(sum(wt*T[word[i]]['r'][b][a] for word,wt in zip(words,weights))
                for a in range(3)) for i,b in enumerate(Q)]
def choose(i,j):return next(b for b,f in enumerate(q) if f[i]!=f[j])
H=list(range(4)); L=list(range(4,8)); HH=list(product(H,repeat=2)); LL=list(product(L,repeat=2))
ALL=list(product(range(8),repeat=2))
reg=Counter()
# Every H-H separation, and every collision of strong strings.
for u,v in combinations(H,2):
    assert adversary([(u,),(v,)],[F(1,2)]*2,[choose(u,v)])==[F(5,16)]
    reg['single_H_pairs']+=1
for u,v in combinations(HH,2):
    Q=[choose(a,b) if a!=b else 0 for a,b in zip(u,v)]
    w=adversary([u,v],[F(1,2)]*2,Q)
    assert max(w)==F(5,16) and sum(w)/2>=F(5,32)
    if all(a!=b for a,b in zip(u,v)):
        assert sum(w)/2==F(5,16);reg['differ_both']+=1
    reg['all_HH_pairs']+=1
# The 1/11 : 10/11 dual distribution works regardless of which H word shares an L word.
for n,heavy,light in [(1,[(i,) for i in H],[(i,) for i in L]),(2,HH,LL)]:
    for u,v in product(heavy,light):
        z=adversary([u,v],[F(1,11),F(10,11)],[0]*n)
        assert min(z)>=F(5,176)
        reg['H_vs_L_n%d'%n]+=1
# All equality cases of four disjoint row-or-column classes on the 4x4 strong support.
lines=[{(i,j) for j in H} for i in H]+[{(i,j) for i in H} for j in H]
nonattacking=[]
for s in combinations(HH,4):
    if all(a==c or b==d for (a,b),(c,d) in combinations(s,2)):
        assert set(s) in lines;nonattacking.append(set(s))
assert len(nonattacking)==8
assert all(any(set(s)<=line for line in lines) or
           any(a!=c and b!=d for (a,b),(c,d) in combinations(s,2)) for s in combinations(HH,5))
partitions=[ii for ii in combinations(range(8),4) if set.union(*(lines[i] for i in ii))==set(HH)]
assert partitions==[(0,1,2,3),(4,5,6,7)]
reg['size4_subsets']=math.comb(16,4); reg['size5_subsets']=math.comb(16,5)
# An L_i H_k cannot be assigned to a different row j when aiming below 15/88.
# The transposed argument is identical, checked as well.
for swap in (False,True):
    for i,j,k,t in product(H,repeat=4):
        if i==j or k==t:continue
        u=(j,t);v=(i+4,k)
        Q=(choose(i,j),choose(k,t))
        if swap:u=u[::-1];v=v[::-1];Q=Q[::-1]
        z=adversary([u,v],[F(5,12),F(7,12)],Q)
        assert sum(z)/2==F(47,256)>F(15,88)
        reg['wrong_row_or_column']+=1
    for i in H:
        words=[(x,k) for x in (i,i+4) for k in H]
        if swap:words=[w[::-1] for w in words]
        weights=[F(1,44)]*4+[F(10,44)]*4
        for Q in product(range(3),repeat=2):
            z=adversary(words,weights,Q)
            assert sorted(z)==[F(5,176),F(5,16)] and sum(z)/2==F(15,88)
            reg['correct_row_or_column_all_Q']+=1
def mixed(j):
    return [[F(10,11)*int(a==fn[j]) if a!=2 else F(1,11) for a in range(3)] for fn in q]
def sharp(j):return [degenerate(fn[j]) for fn in q]
ab=[degenerate(2)]*3
def design(method,n):
    words=list(product(range(8),repeat=n))
    if method=='constant':
        return [0]*len(words),[[ab]*n]
    if method=='mix_by_index':
        return [sum((x%4)*4**(n-i-1) for i,x in enumerate(w)) for w in words],[
            [mixed(j) for j in z] for z in product(H,repeat=n)]
    if method=='mix_first':
        return [w[0]%4 for w in words],[[mixed(j),ab] for j in H]
    if method=='exact_first':
        return [min(w[0],4) for w in words],[[sharp(j) if j<4 else ab]+[ab]*(n-1) for j in range(5)]
    raise AssertionError
targets={
'single':[(F(5,16),'constant')]*3+[(F(5,176),'mix_by_index')]+[(F(0),'exact_first')]*2,
'pos2':[(F(5,16),'constant')]*5+[(F(5,176),'mix_by_index')],
'avg2':[(F(5,16),'constant')]*3+[(F(15,88),'mix_first'),(F(5,32),'exact_first'),(F(5,176),'mix_by_index')]}
out={}; designs={}
for rule,tests in targets.items():
    n=1 if rule=='single' else 2
    for budget,(target,method) in zip(pr['candidate_capacity_labels'],tests):
        key=rule+'_'+method
        if key not in designs:
            f,dec=design(method,n); audit=score(T,rule,f,dec)
            designs[key]=dict(encoding=f,decoder=dec,audit=audit)
        d=designs[key]; used=len(d['decoder'])
        assert used<=budget and d['audit']['worst']==target
        out.setdefault(rule,[]).append(dict(labels=budget,risk=str(target),policy=key,used=used))
data=dict(stage='post-blind mathematical corollary, primary table only',frontier=out,proof_checks=reg,partitions=partitions,constructive=designs)
path=root/'results/frontier.json'
path.write_text(json.dumps(data,ensure_ascii=False,sort_keys=True,indent=2,default=str)+'\n')
print({rule:[v['risk'] for v in values] for rule,values in out.items()})
print('dual certificates verified',dict(reg))
print('CPU',time.process_time())
