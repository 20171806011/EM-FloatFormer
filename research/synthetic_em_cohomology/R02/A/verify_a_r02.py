#!/usr/bin/env python3
"""R02 A, frozen model: exact finite checks and asymptotic-rate illustrations."""
from itertools import combinations,product
from fractions import Fraction as Q
from collections import Counter
from decimal import Decimal as D, localcontext
import json
H=list(product((0,1),repeat=5)); C=list(product((0,1),repeat=4))
menus={'A':((1,2),(2,3),(3,1),(4,5)),'B':((1,2),(2,3),(3,4),(4,1))}
def sig(x,F):return tuple(x[i-1]^x[j-1] for i,j in F)
def dist(s,c): return sum(x!=y for x,y in zip(s,c))
def partitions(n):
    if n==0: yield ();return
    for p in partitions(n-1):
        for j in range(max(p,default=-1)+2):yield p+(j,)
def best_centers(S,domain):
    a=[];checks=0
    R=[[dist(s,d) for d in domain]for s in S]
    for m in range(1,len(S)+1):
        best=100
        for ix in combinations(range(len(domain)),m):
            best=min(best,sum(min(row[i] for i in ix) for row in R));checks+=1
        a.append(best)
    return a,checks
def partition_audit(S):
    avg=[100]*8;worst=[100]*8;counts=Counter()
    for p in partitions(8):
        m=max(p)+1;blocks=[[]for _ in range(m)]
        for s,t in zip(S,p):blocks[t].append(s)
        err=[sum(min(sum(s[j] for s in b),len(b)-sum(s[j] for s in b)) for b in blocks)for j in range(4)]
        avg[m-1]=min(avg[m-1],sum(err));worst[m-1]=min(worst[m-1],max(err));counts[m]+=1
    return avg,worst,dict(sorted(counts.items()))
def one_linear(F):
    vals=[]
    for row in H[1:]:
        g=[[0,0]for _ in range(4)];cnt=[0,0]
        for x in H:
            z=sum(a*b for a,b in zip(x,row))%2;cnt[z]+=1
            for j,y in enumerate(sig(x,F)):g[j][z]+=y
        vals.append(sum(min(v,cnt[z]-v)for row in g for z,v in enumerate(row)))
    return min(vals),len(vals)
def tie_risk(S,c0,c1):
    e=[Q(0)]*4
    for s in S:
        u,v=dist(s,c0),dist(s,c1)
        p=Q(1)if u<v else Q(0)if u>v else Q(1,2)
        for j in range(4):e[j]+=p*(s[j]!=c0[j])+(1-p)*(s[j]!=c1[j])
    return [str(x/len(S)) for x in e]
def weight_polys(S):
    p={}
    for d in C:
        n=tuple(Counter(dist(s,d)for s in S).get(j,0)for j in range(5));p[n]=p.get(n,0)+1
    return sorted(p.items())
def noise(F,S):
    p=Q(1,5)
    tbls=[{e:p**sum(e)*(1-p)**(5-sum(e)) for e in H},
          {H[0]:1-p,H[-1]:p}]
    noise=[]
    for P in tbls:
        # conditional law of true query from prior X uniform and observed Y; exact joint.
        error=Q(0);check=0
        for y in H:
            for j in range(4):
                mass=sum(P.get(tuple(a^b for a,b in zip(x,y)),0)for x in H)
                assert mass==1
                observed=sig(y,F)[j]
                flip=sum(P.get(tuple(a^b for a,b in zip(x,y)),0) for x in H if sig(x,F)[j]!=observed)
                goal=2*p*(1-p)if P is tbls[0] else 0
                assert flip==goal
                # verify risk for each deterministic output, not only Bayes answer.
                for a in (0,1):
                    wrong=sum(P.get(tuple(a^b for a,b in zip(x,y)),0)for x in H if sig(x,F)[j]!=a)
                    assert wrong==goal+(1-2*goal)*(a!=observed);check+=1
                error+=flip
        noise.append({'Bayes_floor':str(error/(len(H)*4)),'tests':check})
    return noise
def rate(coeffs,distortion):
    with localcontext() as ctx:
        ctx.prec=45
        lo,hi=D(0),D(1)
        for _ in range(150):
            x=(lo+hi)/2;Z=sum(D(c)*x**i for i,c in enumerate(coeffs))
            w=sum(D(i*c)*x**i for i,c in enumerate(coeffs))/(4*Z)
            if w<distortion:lo=x
            else:hi=x
        x=(hi+lo)/2;Z=sum(D(c)*x**i for i,c in enumerate(coeffs))
        return str(3-Z.ln()/D(2).ln()+4*distortion*x.ln()/D(2).ln())
def main():
    out={}
    for name,F in menus.items():
        a=Counter(sig(x,F)for x in H);S=sorted(a);assert len(a)==8 and set(a.values())=={4}
        vals,n=best_centers(S,C);legal,m=best_centers(S,S)
        avg,mmax,counts=partition_audit(S);assert avg==vals and sum(counts.values())==4140
        lin,k=one_linear(F);polys=weight_polys(S)
        if name=='A':
            assert vals==[16,10,7,4,3,2,1,0] and legal==vals and mmax==[4,3,2,2,1,1,1,0]
            tie=tie_risk(S,(0,0,0,0),(1,1,1,1));assert tie==['5/16']*4
            P=[1,1,3,3,0]
        else:
            assert vals==[16,8,7,6,4,3,2,0] and legal==[16,12,10,8,6,4,2,0]and mmax==[4,2,2,2,1,1,1,0]
            tie=tie_risk(S,(0,0,0,1),(1,1,1,0));assert tie==['1/4']*4
            P=[1,0,6,0,1]
        assert lin==48 and k==31
        assert (tuple(P),8) in polys
        out[name]={'signature_count':len(S),'old_assignments_per_signature':4,'free_avg_numerator_of_32':vals,
                   'joint_legal_avg_numerator_of_32':legal,'worst_fixed_question_numerator_of_8':mmax,
                   'center_sets_checked_free_legal':[n,m],'partition_counts':counts,
                   'linear_one_bit_best_numerator_of_128':lin,'linear_summaries_checked':k,
                   'private_randomized_per_question_errors':tie,
                   'ambient_center_weight_enumerators':polys,
                   'noise':noise(F,S),'asymptotic_rates_bits_per_block':{d:rate(P,D(d)) for d in ['0.125','0.25','0.3125','0.375']}}
    assert all(D(out['A']['asymptotic_rates_bits_per_block'][k])<D(v)for k,v in out['B']['asymptotic_rates_bits_per_block'].items())
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':main()

