"""Tiny exact rational CPU checks. No project access, dependencies or network."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
import json

H = Q(1, 2)
M = 4
T = 6
EPS = Q(1, 8192)
GAMMA = Q(1, 65536)
MU = H
LAMBDA = Q(1, 8)
V = (Q(3, 8), Q(5, 8))
D = V[1]-V[0]
RAD = D*LAMBDA**M/2
physical_endpoints = (Q(1, 4), Q(3, 4))
GA = Q(1, 2)


def s(e):
    return 2*e-1


def d(p):
    return Q(1, 4)+GA*p


def p_update(p,e):
    # Independent hidden two-row transition formulation.
    a = (1-LAMBDA)*physical_endpoints[e]
    b = a+LAMBDA
    assert 0 < a < b < 1
    return (1-p)*a+p*b


def old_obs(e,x):
    return LAMBDA*x+(1-LAMBDA)*V[e]


def folded_obs(word, initial):
    x = initial
    for v in word:
        x = old_obs(v,x)
    return x


def option_aff(e, x, kind):
    if kind == "nominal":
        return old_obs(e,x)
    if kind == "reset":
        return old_obs(e,H)
    if kind == "swap":
        return old_obs(1-e,x)
    if kind == "drift":
        return old_obs(e,x)+s(e)*Q(1,262144)*(x-H)
    raise ValueError(kind)


def arm(nold, opt, kind):
    rows = {}
    for word in product((0,1),repeat=nold+int(opt)):
        flags = word[:nold]
        p = H
        for e in flags:
            p = p_update(p,e)
        x = d(p)
        assert x == folded_obs(flags,H)
        e = word[-1] if opt else None
        r = option_aff(e,x,kind) if opt else x
        assert Q(1,4)<r<Q(3,4)
        for y in (0,1):
            rows[flags,e,y]=(r if y else 1-r)/2**len(word)
    assert sum(rows.values()) == 1
    return rows


def mean(rows, f):
    return sum((p*f(*key) for key,p in rows.items()),Q(0))


def push(rows,f):
    out = defaultdict(Q)
    for key,p in rows.items():
        out[f(*key)] += p
    return dict(out)


def moments(kind):
    zero,one,two,late = arm(0,False,kind),arm(1,False,kind),arm(2,False,kind),arm(1,True,kind)
    mu = mean(zero,lambda old,e,y:y)
    m = mean(one,lambda old,e,y:y)
    a = mean(one,lambda old,e,y:s(old[-1])*y)
    b = mean(two,lambda old,e,y:s(old[-2])*y)
    p = tuple(mean(late,lambda old,e,y:2*(e==i)*y) for i in (0,1))
    z = tuple(mean(late,lambda old,e,y:2*(e==i)*s(old[-1])*y) for i in (0,1))
    return (mu,m,a,b,*p,*z)


def inverse(v):
    mu,m,a,b,p0,p1,z0,z1=v
    lam=b/a
    end=tuple((m+s(e)*a-lam*mu)/(1-lam) for e in (0,1))
    us=(z0/a,z1/a)
    ws=tuple(p-us[e]*m for e,p in enumerate((p0,p1)))
    return lam,end,us,ws


@dataclass(frozen=True)
class Interval:
    low: Q
    high: Q

    def __post_init__(self):
        assert self.low <= self.high

    def __add__(self,o):
        return Interval(self.low+o.low,self.high+o.high)

    def __sub__(self,o):
        return Interval(self.low-o.high,self.high-o.low)

    def __mul__(self,o):
        p=(self.low*o.low,self.low*o.high,self.high*o.low,self.high*o.high)
        return Interval(min(p),max(p))

    def __truediv__(self,o):
        assert o.low>0
        return self*Interval(1/o.high,1/o.low)

    def __pow__(self,k):
        assert self.low>=0 and k>=0
        return Interval(self.low**k,self.high**k)

    def maxabs(self):
        return max(abs(self.low),abs(self.high))


def point(q):
    return Interval(Q(q),Q(q))


def tube_box(pop):
    delta=Q(1,2**21)
    mu,a_mean,a,b,p0,p1,z0,z1=(Interval(x-delta,x+delta) for x in pop)
    l=b/a
    assert a.low>Q(1,16) and 0<l.low<l.high<Q(1,4)
    one=point(1)
    v=((a_mean-a-l*mu)/(one-l),(a_mean+a-l*mu)/(one-l))
    u=(z0/a,z1/a)
    w=(p0-u[0]*a_mean,p1-u[1]*a_mean)
    tube=max(((u[e]-l)*p+(w[e]-(one-l)*v[e])).maxabs()
             for e,p in product((0,1),v))
    center=max((v[e]-point(V[e])).maxabs() for e in (0,1))+(
        (l-point(LAMBDA)).maxabs()*D/(1-l.high))
    width=(v[1]-v[0])*(l**M)*point(Q(1,2))
    gap=(v[1]-v[0])*(one-l*point(2))*(l**(M-1))
    up=width.high+center+tube
    sep=gap.low-2*tube
    assert up < EPS and sep > 2*EPS
    return {"moment_radius":str(delta),"upper_tube":str(up),"lower_sep":str(sep),
            "upper_slack":str(EPS-up),"lower_slack":str(sep-2*EPS),"pass":True}


def intended_cut():
    verts=list(product((0,1),repeat=M-1))
    set_c={v for v in verts if 1 in v and v.index(1)%2==1}
    if (M-1)%2:
        set_c.add((0,)*(M-1))
    crossing=sum((v[1:]+(b,)) not in set_c for v in set_c for b in (0,1))
    assert (len(verts)+len(set_c),2*len(verts)-crossing)==(11,11)
    return set_c,crossing


def same_decoder(kind, shift=Q(0)):
    set_c,crossing=intended_cut()
    largest=Q(0)
    n=0
    for word in product((0,1),repeat=T):
        x=folded_obs(word,H)
        old=word[-M:]
        if old[1:] in set_c:
            forecasts=[(old,x)]
        else:
            forecasts=[(old[1:]+(e,),option_aff(e,x,kind)) for e in (0,1)]
        for suffix,value in forecasts:
            largest=max(largest,abs(value+shift-folded_obs(suffix,H)))
            n+=1
    return largest,n,crossing


def defects():
    # Uniform raw groups, with all last m old pulses active. Retain only
    # final old sign plus optional flag/outcome, lose the earlier sign pair.
    nominal=arm(M,True,"nominal")
    shift=EPS+RAD+GAMMA
    full={}
    for (old,e,y),p in nominal.items():
        full[old,e,y]=p+(1 if y else -1)*shift*s(old[0])*s(old[1])/2**(M+1)
    assert all(p>0 for p in full.values()) and sum(full.values())==1
    visible=lambda old,e,y:(old[-1],e,y)
    assert push(nominal,visible)==push(full,visible)
    assert nominal!=full
    C,_=intended_cut()
    h=next(x for x in product((0,1),repeat=M) if x[1:] not in C)
    rare=Q(1,2**(M+1))
    mass=sum(nominal[w,e,y] for w,e,y in nominal if w==h and e==0)
    assert mass==rare
    r=sum(p for (w,e,y),p in nominal.items() if w==h and e==0 and y==1)/rare
    error=old_obs(0,folded_obs(h,H))+shift-folded_obs(h[1:]+(0,),H)
    assert error>=EPS+GAMMA
    # Full joint chi-square for one deliberately invisible small-context shift.
    one_word_chi=rare*shift**2/(r*(1-r))
    updated=dict(nominal)
    for y in (0,1):
        updated[h,0,y]+=rare*shift*(1 if y else -1)
    assert sum((updated[k]-p)**2/p for k,p in nominal.items())==one_word_chi
    return {"erased_history_view_match":True,"suffix_event_probability":str(rare),
            "rare_one_word_chi_square":str(one_word_chi),"bad_one_word_error":str(error)}


def main():
    pop=moments("nominal")
    assert pop==(H,H,Q(7,64),Q(7,512),Q(25,64),Q(39,64),Q(7,512),Q(7,512))
    l,v,u,w=inverse(pop)
    assert l==LAMBDA and v==V
    assert all(u[e]*x+w[e]==option_aff(e,x,"nominal")
               for e,x in product((0,1),(Q(3,8),Q(5,8))))
    alternative=inverse(moments("drift"))
    assert all(alternative[2][e]*x+alternative[3][e]==option_aff(e,x,"drift")
               for e,x in product((0,1),(Q(3,8),Q(5,8))))
    for count in range(3):
        normal=arm(count,True,"nominal")
        reset=arm(count,True,"reset")
        swap=arm(count,True,"swap")
        assert push(normal,lambda old,e,y:(e,y))==push(reset,lambda old,e,y:(e,y))
        assert push(normal,lambda old,e,y:(old,y))==push(swap,lambda old,e,y:(old,y))
    assert moments("reset")[-2:]==(0,0)
    assert same_decoder("swap")[0]>EPS
    g=EPS-RAD-GAMMA
    bad=EPS-RAD+2*GAMMA
    assert D*LAMBDA**T <= GAMMA
    actual,n,cut=same_decoder("nominal")
    a_good,*_=same_decoder("nominal",g)
    a_bad,*_=same_decoder("nominal",bad)
    assert actual<=RAD and a_good<=EPS-GAMMA and a_bad>=EPS+GAMMA
    # Rational certificates for the illustrative safe log bounds and costs.
    # sum_{j=0}^8 6^j/j! > 320 verifies log(320)<6.
    term = partial = Q(1)
    for k in range(1,9):
        term *= Q(6,k)
        partial += term
    assert partial>320 and Q(32,27)**16<19
    info_lower = (Q(1,4)*Q(3,4)/(9*GAMMA**2))*Q(9,10)*Q(5,2)
    assert info_lower == 201326592
    plan = 48*2**42
    out={"nominal_moment_vector":[str(x) for x in pop],"nominal_m4_cut_crossings":cut,
         "labels":{"cut":[11,11],"fixed_alternatives":16,"optional_reset":[1,2]},
         "eps":str(EPS),"gamma":str(GAMMA),"paired_reset_and_swap_view_matches":6,
         "examples_only":{"hard_pair_required_resets_strictly_above":int(info_lower),
                          "safe_hoeffding_resets_per_arm":plan},
         "end_to_end_paths_each":n,"nominal_max_error":str(actual),
         "translation_good_max_error":str(a_good),"translation_bad_max_error":str(a_bad),
         "outcomes":defects(),"interval_acceptance_fixture_not_actual_measurement":tube_box(pop)}
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
