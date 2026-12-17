from fractions import Fraction as F
from collections import defaultdict
import json
D=F(1,8); pplus=F(3,8); pminus=F(1,8)
ratios={1:pminus/pplus,0:(1-pminus)/(1-pplus)}

def reverse(T,tau,P,threshold=F(1,2),start=None,forced=None):
    mass={start or ('D',P):F(1)}; regret=F(0)
    for t in range(1,T+1):
        p=forced or (pplus if t<tau else pminus)
        nexts=defaultdict(F)
        for (act,z),w in mass.items():
            regret+=w*D*((act=='H')==(p==pplus))
            if act=='D':
                nexts[('D',z-1) if z>1 else ('H',F(1))]+=w
            else:
                for e in (0,1):
                    k=z*ratios[e]; q=p if e else 1-p
                    nexts[('D',P) if k<threshold else ('H',k)]+=w*q
        assert sum(nexts.values())==1
        mass=nexts
    return regret

def forward(T,tau,L):
    mass={('H',0,0):F(1)}; regret=F(0)
    for t in range(1,T+1):
        p=pminus if t<tau else pplus
        nexts=defaultdict(F)
        for (act,k,n),w in mass.items():
            regret+=w*D*((act=='H')==(p==pplus))
            if act=='D':
                nexts[('D',0,0)]+=w
            else:
                for e in (0,1):
                    nxt=('H',k+1,n+e) if k+1<L else (
                        ('D',0,0) if F(n+e,L)>F(1,4) else ('H',0,0))
                    nexts[nxt]+=w*(p if e else 1-p)
        assert sum(nexts.values())==1
        mass=nexts
    return regret

def exit_prob(T):
    mass={F(1):F(1)}; exit=F(0)
    for _ in range(T):
        nxt=defaultdict(F)
        for z,w in mass.items():
            for e in (0,1):
                k=z*ratios[e]; q=pminus if e else 1-pminus
                if k<F(1,2):exit+=w*q
                else:nxt[k]+=w*q
        mass=nxt; assert exit+sum(mass.values())==1
    return exit

T=24
assert T*(F(3,4)-F(3,4))==0 and T*(F(3,4)+D-F(3,4))==D*T
assert pplus*ratios[1]+(1-pplus)*ratios[0]==1
assert pminus/ratios[1]+(1-pminus)/ratios[0]==1
v=exit_prob(T)
assert v<=F(1,2)
zs=[(reverse(T,t,8),forward(T,t,8)) for t in range(2,T+2)]
worst=[max(x[i] for x in zs) for i in (0,1)]
print(json.dumps(dict(change_calendars=len(zs),tick_mass_checks=2*T*len(zs),
          favorable_excursion_exit_24=str(v),worst_finite_regret=[str(x) for x in worst],
          worst_dates=[2+max(range(len(zs)),key=lambda j:zs[j][i]) for i in (0,1)]),indent=2))
