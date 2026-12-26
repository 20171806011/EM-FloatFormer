"""B73-F1 补充有限证明。只核验同一冻结区间内候选树的解析折点，不搜索新成本或阈值。
For each s, the proposed tree is affine between consecutive certified breakpoints.
Every rival fixed tree is affine too. Endpoint dominance on each piece suffices.
"""
from exact import *
def num(x):
    return Form({0:x})
def score_at(tab,c):
    complete={};ell={};up={};loc={};myopic={};branch={}
    for d in range(2,-1,-1):
        for h in generation(d):
            bill=c*tab.m[h]
            def score(j,rec):
                return tab.gain[h,j]-bill+(sum((max(ZERO,rec[q]) for q in kids(h,j)),ZERO) if d<2 else ZERO)
            for j in pending(h):branch[h,j]=score(j,complete)
            best,i=select([(branch[h,j],j) for j in pending(h)])
            complete[h]=best
            M,k=tab.most[h]
            ell[h]=M-bill
            up[h]=min(tab.h[h],sum((tab.gain[h,z] for z in pending(h)),ZERO)+tab.tc[h])-bill if d<2 else ell[h]
            l,j=select([(score(j,ell),j) for j in pending(h)])
            u=max(score(j,up) for j in pending(h))
            assert l<=best and best<=u
            loc[h]=(l,u,j)
            myopic[h]='.' if ell[h]<=0 else L[k]
    return complete,loc,myopic,branch
def proof():
    checks=[];knees=[];fixed=[];allg=[];cs=[]
    for w in W:
        for s in S:
            t=Table(w,s); root=t.m[START]; shared=t.shared
            cuts=[(num(MIN),'low'),(num(MAX),'high')]
            if shared:
                for a in kids(START,0):
                    # Chosen lower witness is an affine read-AB rule throughout.
                    assert t.most[a][1]==1 and t.most[a][0]>MAX*t.m[a]
                    for h in kids(a,1):
                        assert t.most[h][1]==2
                        gain=t.gain[h,2]*F(1,t.m[h])
                        if gain>MIN and gain<MAX:
                            cuts.append((gain,h))
                            # Changes at a breakpoint can affect forced MAP. Check the
                            # 3/5-abstaining action directly for each possible outcome.
                            assert all(t.label(q)==t.label(h) for q in kids(h,2))
                            knees.append(dict(world=w,s=s,history=h,mass=F(t.m[h],D),cut=gain.string(),
                               lo=F(gain.lo,K),hi=F(gain.hi,K),action_at_cut='.',before=t.label(h),
                               after0=t.label(kids(h,2)[0]),after1=t.label(kids(h,2)[1]),
                               forced_before=t.label(h,True),forced_after0=t.label(kids(h,2)[0],True),
                               forced_after1=t.label(kids(h,2)[1],True)))
            # Price-aware greedy is invariant because its reachable M margins avoid the entire band.
            M,j=t.most[START];assert j==2
            if s=='v':
                assert M>MAX*root
                for q in kids(START,2):assert t.most[q][0]<MIN*t.m[q]
            else:assert M<MIN*root
            cuts.sort(key=lambda z:z[0]);assert len(cuts)==(3 if shared else 2)
            for c,where in cuts:
                value,local,g,branch=score_at(t,c)
                v=max(ZERO,value[START]);l,u,j=local[START]
                if shared:
                    assert l>0 and j==0
                    base=t.gain[START,0]+sum((t.gain[a,1] for a in kids(START,0)),ZERO)
                    assert (l-(base-c*(2*root))).identity()
                    # The candidate is ABC in that order with only the last letter optional.
                    candidate=base-c*(2*root)
                    for a in kids(START,0):
                        assert value[a]>0 and (value[a]-branch[a,1]).identity()
                        for h in kids(a,1):candidate+=max(ZERO,t.gain[h,2]-c*t.m[h])
                    want='A'
                elif s=='v':
                    candidate=t.gain[START,2]-c*root;want='C'
                    assert l>0 and j==2 and (l-candidate).identity()
                    for q in kids(START,2):assert value[q]<0
                    for z in (0,1):assert candidate>branch[START,z]
                else:
                    candidate=ZERO;want='.'
                    assert u<0 and value[START]<0
                assert (v-candidate).identity()
                assert g[START]==('C' if s=='v' else '.')
                checks.append(dict(world=w,s=s,point=where,c=c.string(),root_action=want,local_lower=l.string(root),
                   local_upper=u.string(root),oracle=v.string(root),candidate=candidate.string(root),
                   **{'margin_against_'+L[z]:(candidate-branch[START,z]).string(root) for z in pending(START)}))
            # Both labels and the policy never inspect the latent symbol or the target.
            # Direct pair information is computed separately by entropy of the four leaves.
            pair=t.h[START]-sum((t.h[x+y+'--'] for x,y in product('01',repeat=2)),ZERO)
            fixed.append(dict(world=w,s=s,prior=F(root,D),MI_AB=pair.string(root),at_low=(pair-2*root*MIN).string(root),
               at_high=(pair-2*root*MAX).string(root),row00=F(t.m['00--'],root),row01=F(t.m['01--'],root),
               row10=F(t.m['10--'],root),row11=F(t.m['11--'],root)))
            for i in range(3):
                for x,y in product('01',repeat=2):
                    h=x+y+'--'
                    cs.append(dict(world=w,s=s,t=i,ab=x+y,p_ab_given_t_s=F(t.t[h][i],t.t[START][i]),
                         p_t_given_ab_s=F(t.t[h][i],t.m[h]),p_ab_given_s=F(t.m[h],root)))
    export('continuum_checks',checks);export('switches',knees);export('pair',fixed);export('pair_rows',cs)
    print('Entire band proof:',len(checks),'analytic endpoints including',len(knees),'label-world interior knots. All candidate identities passed.')
if __name__=='__main__':proof()
