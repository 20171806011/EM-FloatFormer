#!/usr/bin/env python3
from collections import defaultdict
from itertools import product, combinations
from json import dumps

class Rec:
    def __init__(self,L,Q,r,C):
        self.L,self.Q,self.r,self.C=L,Q,r,tuple(C)
        self.t=0
        self.g={}
    def syn(self,ids,values):
        return tuple(sum(x*pow((i-1)%self.L,j,self.Q) for i,x in zip(ids,values))%self.Q
                     for j in range(self.r))
    def add(self,A,B):
        return tuple((a+b)%self.Q for a,b in zip(A,B))
    def check(self):
        expected=defaultdict(list)
        for i in range(1,self.t+1):
            d=max((a for a in self.C if a>=self.t and i<=a<=i+self.L-1),default=0)
            if d: expected[d].append(i)
        assert {a:tuple(v) for a,v in expected.items()}=={a:ids for a,(ids,_) in self.g.items()}
        assert all(len(s)==min(self.r,len(ids)) for ids,s in self.g.values())
        assert self.width()==sum(min(self.r,len(v)) for v in expected.values())
    def width(self):return sum(len(s) for ids,s in self.g.values())
    def refine(self,C):
        C=tuple(C)
        assert set(C)<=set(self.C) and all(a>=self.t for a in C)
        bin=defaultdict(list)
        for a,record in self.g.items():
            b=max((v for v in C if v<=a),default=0)
            if b: bin[b].append(record)
        new={}
        for b,old in bin.items():
            ids=tuple(i for ii,s in old for i in ii)
            p=sorted(range(len(ids)),key=lambda k:ids[k])
            sorted_ids=tuple(ids[k] for k in p)
            if len(ids)<self.r:
                raw=tuple(x for ii,ss in old for x in ss)
                new[b]=sorted_ids,tuple(raw[k] for k in p)
            else:
                total=(0,)*self.r
                for ii,ss in old: total=self.add(total,ss if len(ii)>=self.r else self.syn(ii,ss))
                new[b]=sorted_ids,total
        self.g,self.C=new,C
        self.check()
    def commit(self,x):
        t=self.t+1
        self.refine([a for a in self.C if a>=t])
        self.t=t
        v=max((a for a in self.C if t<=a<=t+self.L-1),default=0)
        if v:
            ii,s=self.g.get(v,((),()))
            ids=ii+(t,)
            if len(ids)<self.r: out=s+(x,)
            elif len(ii)<self.r: out=self.syn(ids,s+(x,))
            else: out=self.add(s,self.syn((t,),(x,)))
            self.g[v]=ids,out
        self.check()
    def restore(self,visible):
        t=self.t
        assert t in self.C
        out=dict(visible)
        for ids,s in self.g.values():
            if len(ids)<self.r:
                out.update(zip(ids,s)); continue
            known=[i for i in ids if i in visible]
            missing=[i for i in ids if i not in visible]
            rem=self.add(s,self.syn(known,[(-visible[i])%self.Q for i in known]))
            solve=[w for w in product(range(self.Q),repeat=len(missing)) if self.syn(missing,w)==rem]
            assert len(solve)==1
            out.update(zip(missing,solve[0]))
        return tuple(out[i] for i in range(max(1,t-self.L+1),t+1))

def all_masks(rec,word):
    idx=list(range(max(1,rec.t-rec.L+1),rec.t+1))
    n=0
    for r in range(min(rec.r,len(idx))+1):
        for mask in combinations(idx,r):
            assert rec.restore({i:word[i-1] for i in idx if i not in mask})==tuple(word[i-1] for i in idx)
            n+=1
    return n

def binary():
    n=0
    for x in product(range(2),repeat=3):
        for a in (2,3):
            rec=Rec(2,2,1,(2,3))
            rec.commit(x[0]);rec.commit(x[1])
            assert rec.width()==2
            rec.refine((a,))
            assert rec.width()==1
            if a==3: rec.commit(x[2])
            n+=all_masks(rec,x)
    return n

def two_stage():
    n=0
    for x in product(range(5),repeat=4):
        x+= (0,4)
        for a in (4,6):
            rec=Rec(4,5,2,(4,5,6,7))
            for z in x[:4]: rec.commit(z)
            assert rec.width()==4
            rec.refine((4,6))
            assert rec.width()==4 and all(len(ids)==2 for ids,s in rec.g.values())
            rec.refine((a,))
            assert rec.width()==2
            if a==6: rec.commit(x[4]);rec.commit(x[5])
            n+=all_masks(rec,x)
    return n

def knowledge_fixture():
    result=[]
    for L in range(1,8):
        for r in range(1,L+1):
            T=tuple(range(L,2*L))
            # Q=11 supports each fixture. Choice 0 as payload is merely a width test.
            late=Rec(L,11,r,T)
            for _ in range(L): late.commit(0)
            assert late.width()==L
            for a in T:
                early=Rec(L,11,r,(a,))
                peak=0
                for _ in range(a): early.commit(0);peak=max(peak,early.width())
                assert peak==r
            result.append([L,r])
    return len(result)

if __name__=="__main__":
    print(dumps({"binary_exact_recoveries":binary(),
        "field5_two_disclosures_exact_recoveries":two_stage(),
        "knowledge_timing_dimension_fixtures":knowledge_fixture(),
        "binary_widths_before_vs_after":[2,1],
        "field5_widths_before_and_after_two_disclosures":[4,4,2]},indent=2))
