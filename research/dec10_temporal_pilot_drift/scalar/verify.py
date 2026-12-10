"""Exact finite replays of the drift envelope and two-sign strategy."""
from itertools import product
import json

def pairwise_ok(centers, eta, D):
    return all(abs(a-b)<=2*eta+D*(i-j)
               for i,a in enumerate(centers) for j,b in enumerate(centers[:i]))

def reachable_ok(centers, eta, D):
    if not centers:
        return True
    lo,hi=centers[0]-eta,centers[0]+eta
    for c in centers[1:]:
        lo=max(c-eta,lo-D)
        hi=min(c+eta,hi+D)
        if lo>hi: return False
    return True

def construct_center(centers,eta,D):
    return [max(c-eta-D*abs(i-j) for j,c in enumerate(centers))
            for i,_ in enumerate(centers)]

def exact_two_replay(eta,D,A,C,v):
    worlds=tuple(product((-1,1),repeat=2))
    counts=[0]*5
    possible=(A+2*eta+D,C+2*eta+2*D)
    first_pair=None
    reverse_cases=0
    for p in range(-possible[0],possible[0]+1):
      for q in range(-possible[1],possible[1]+1):
        cand=[]
        for x,y in worlds:
            u=p-x*A; w=q-y*C
            if abs(u)<=2*eta+D and abs(w)<=2*eta+2*D and abs(w-u)<=2*eta+D:
                cand.append((x,y))
        counts[len(cand)]+=1
        assert len(cand)<=2
        if len(cand)==2:
            i=next(j for j in range(2) if cand[0][j]!=cand[1][j])
            t=(A,C)[i]; L=(2,1)[i]
            assert t+v>2*eta+L*D
            for sign,e0,e1,delta in product((-1,1),(-eta,0,eta),(-eta,0,eta),(-L*D,0,L*D)):
                delta_y=-sign*(t+v)+delta+e1-e0
                assert delta_y != 0 and (delta_y<0)==(sign==1)
                reverse_cases+=1
            if first_pair is None: first_pair=dict(reports=(0,p,q), candidates=cand, pivot=i)
    return dict(report_pairs_by_candidate_count=counts,
                nontrivial_cutoff_example=first_pair, reverse_replays=reverse_cases,
                action=(0,A,C,-v), cost=A+C+v, fixed_infimum=2*(2*eta+D))

def fixed_six():
    eta,D=4,3
    T=2*eta+D
    prices=(3,2,1,4,5,6)
    gain_choice=prices.index(min(prices))
    n=len(prices)
    def label_cont(s,a):
        return [x*y for x,y in zip(s,a)]
    states=tuple(product((-1,1),repeat=n))
    initial=(T+1,)*n
    one_shot_each=list(initial)
    one_shot_each[gain_choice]=2*T+2
    tests=0
    for a,b in ( (a,b) for i,a in enumerate(states) for b in states[i+1:]):
        # Divide the two sign signals' difference by two, yielding exact integers.
        ds=[(x-y)//2 for x,y in zip(label_cont(a,initial),label_cont(b,initial))]
        assert not pairwise_ok([0]+ds,eta,D)
        ds=[(x-y)//2 for x,y in zip(label_cont(a,one_shot_each),label_cont(b,one_shot_each))]
        assert not pairwise_ok(ds,eta,D)
        tests+=1
    return dict(pairs=tests,optimal_gain_index=gain_choice+1,threshold=T,n=n)

def main():
    replay_count=0
    for eta,D,N in product((0,1,3),(0,1,3),range(1,6)):
        for cs in product(range(-3,4),repeat=N):
            ret=pairwise_ok(cs,eta,D)
            assert ret==reachable_ok(cs,eta,D)
            if ret:
                curve=construct_center(cs,eta,D)
                assert all(abs(c-d)<=eta for c,d in zip(cs,curve))
                assert all(abs(t-u)<=D for t,u in zip(curve,curve[1:]))
            replay_count+=1
    ex=exact_two_replay(100,20,181,161,60)
    assert ex['cost']==402<ex['fixed_infimum']==440
    return dict(envelope_support_cases=replay_count, two_sign_case=ex, fixed_six=fixed_six())

if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
