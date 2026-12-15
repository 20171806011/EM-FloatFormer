"""Exact finite-clock counterfactual. Standard library only, no RNG or inputs."""
from collections import Counter, defaultdict
import hashlib, itertools, json, math
from fractions import Fraction
from pathlib import Path

MOD=24
LATTICE=24
L=32
RIP=(1,0,-1,0)
CLOCKS=(8,12)
INDEX=(42,45,48,51,54,57,60)
def q(k):return RIP[k%4]
def marker(k,p):return (12 if (k//p)%2 else 0)
def digest(x):return hashlib.sha256(bytes(x)).hexdigest()
def cellwave(c,p):
    if LATTICE%p:raise ValueError('only congruent source clocks')
    stream=[b for b in c for _ in range(LATTICE//p)]
    return tuple((b+q(k))%MOD for b in stream for k in range(p))
def refwave(c,p):
    return tuple((marker(i,p)+q(i))%MOD for i in range(LATTICE))+cellwave(c,p)
def captured(v,phase,slope,errors):
    w=[(a+phase+slope*t)%MOD for t,a in enumerate(v)]
    assert len(errors)==len(w)//LATTICE
    for j,er in enumerate(errors):
        if er is None:continue
        k,d=er
        assert 0<=k<LATTICE and 0<d<MOD
        ix=j*LATTICE+k
        w[ix]=(w[ix]+d)%MOD
    return tuple(w)
def votes(x):
    v=Counter(x)
    z,n=v.most_common(1)[0]
    return z,n
def normalize(seq):
    return tuple((j-seq[0])%MOD for j in seq)
def parse(w,ref=False,clock_order=CLOCKS):
    # Every data cell is a constant unknown phase once its known dither and
    # a possible affine slope are removed. A scan uses no ground truth.
    a=LATTICE if ref else 0
    assert len(w)>=a+LATTICE and len(w)%LATTICE==0
    result=[]
    for f in range(MOD):
        seq=[];score=0
        for j in range(a,len(w),LATTICE):
            z,n=votes((w[t]-q(t)-f*t)%MOD for t in range(j,j+LATTICE))
            seq.append(z);score+=n
        result.append((score,f,seq))
    result.sort(reverse=True)
    top=result[0]
    assert top[0]>result[1][0]
    _,f,s=top
    clock=None
    if ref:
        ranks=[]
        for p in clock_order:
            _,n=votes((w[t]-q(t)-f*t-marker(t,p))%MOD for t in range(LATTICE))
            ranks.append((n,p))
        ranks.sort(reverse=True)
        assert ranks[0][0]>ranks[1][0]
        clock=ranks[0][1]
    return normalize(s),clock,f
def p6_distance(one_clean_cell,origin,f):
    # Profile out arbitrary per-symbol phase (even unrestricted Z24).
    spans=defaultdict(list)
    for t,b in enumerate(one_clean_cell):
        k=t-origin
        spans[k//6].append((b-q(k%6)-f*t)%MOD)
    return sum(len(a)-votes(a)[1] for a in spans.values())
def cfo_gap(n):
    # At wrong slope residues occupy a proper nontrivial cyclic progression.
    h=[]
    for f in range(1,MOD):
        a=[f*t%MOD for t in range(n)]
        h.append(n-votes(a)[1])
    return min(h)
def clock_marker_gap():
    a=[marker(t,8) for t in range(LATTICE)]
    b=[marker(t,12) for t in range(LATTICE)]
    return min(sum((x-y-g)%MOD!=0 for x,y in zip(a,b)) for g in range(MOD))
def clean_scope():
    c8=cellwave((0,),8);c12=cellwave((0,),12)
    assert c8==c12
    d={}
    # Exhausts all relative origin/slope and ALL phases in each possibly
    # clipped P6 symbol via independent cardinality maximization.
    for origin in range(6):
        d[origin]=[p6_distance(c8,origin,f) for f in range(MOD)]
    for ph in range(MOD):
        shifted=tuple((a+ph)%MOD for a in c8)
        for j in range(6):
            assert [p6_distance(shifted,j,f) for f in range(MOD)]==d[j]
    g=min(min(v) for v in d.values())
    assert g>2 # two one-error supports do not intersect
    # Continuous-phase algebraic invariant: on constant supercell,
    # four distinct local phase bins, adjacent ratio differences ±2 units.
    r=[(q(t+6)-q(t))%MOD for t in range(4)]
    invariant={((r[(i+1)%4]-r[i])%MOD) for i in range(4)}
    assert invariant=={2,MOD-2}
    # If the model were rectangular, p=6 could represent any common cell.
    assert LATTICE%6==0
    marker_gap=clock_marker_gap();assert marker_gap==12
    cfo=cfo_gap(LATTICE);assert cfo==12
    return dict(p6_hamming_gap_each_24=g,p6_distance_by_phase_slope=d,
                p6_clean_coherent_phase_increment_gap=2,
                marker_clock_hamming_gap_after_slope=marker_gap,
                wrong_slope_one_cell_gap=cfo,
                worst_channel_errors_each_cell_each_capture=1)
def cell_indices(p):
    return tuple((i*p)//LATTICE for i in INDEX)
def meaningful(c,p):
    a=normalize(c)
    return tuple(a[i] for i in cell_indices(p))
def noise(c,shift):
    # Deliberate endpoint, center, and marker substitutions. Never stochastic.
    return [((11*j+shift)%LATTICE,1+(13*j+shift)%(MOD-1)) for j in range(c)]
def fixed_values():
    s8=cell_indices(8);s12=cell_indices(12)
    assert s8==tuple(range(14,21)) and s12==(21,22,24,25,27,28,30)
    assert not set(s8)&set(s12) and max(s12)<L and 0 not in s8+s12
    # Deterministic binary and quadrature distinct sequences with near edits.
    outcomes=Counter();dig=[]
    for bases in (2,4):
        for rot in range(4):
            c=tuple((j*j+3*j//5+rot*j+rot)%bases*(MOD//bases) for j in range(L))
            assert cellwave(c,8)==cellwave(c,12)
            for mphase,mf in ((9,17),(21,7),(0,0),(23,12),(11,23)):
                main=captured(cellwave(c,8),mphase,mf,noise(L,rot+1))
                assert main==captured(cellwave(c,12),mphase,mf,noise(L,rot+1))
                main_c,mc,ff=parse(main);assert (main_c,mc,ff)==(normalize(c),None,mf)
                for p in CLOCKS:
                    dif=(1+rot*7)%L
                    other=list(c);other[dif]=(other[dif]+MOD//bases)%MOD
                    key=meaningful(c,p); near=list(key);ix=rot%len(key);near[ix]=(near[ix]+MOD//bases)%MOD
                    for mode,content in (('direct',(c,other)),('clock-indexed',((0,)+key,(0,)+tuple(near)))):
                        for yy,u in zip((1,0),content):
                            ref=captured(refwave(u,p),23-mphase,23-mf,noise(len(u)+1,rot+13))
                            read,po,rf=parse(ref,ref=True)
                            assert (read,po,rf)==parse(ref,ref=True,clock_order=CLOCKS[::-1])
                            assert (po,rf)==(p,23-mf)
                            d=(main_c==read if mode=='direct' else meaningful(main_c,po)==read[1:])
                            assert d==bool(yy)
                            assert len(ref)==LATTICE*(len(u)+1)
                            assert all(0<=q<MOD for q in main+ref) # each decodes as unit phasor
                            outcomes[f'{mode} label={yy}']+=1
                            dig.append(digest(ref))
    return dict(checked=outcomes,distinct_checked_ref_waveforms=len(set(dig)),
                coverage='2 alphabet sizes x 4 code forms x 5 phase/slope settings x 2 clocks x labels',
                sample_shape_main=L*LATTICE,direct_ref=33*LATTICE,indexed_ref=9*LATTICE,
                clock8_cell_indices=s8,clock12_cell_indices=s12)
def bayes_accuracy(counter):
    return Fraction(sum(max(a) for a in counter.values()),sum(sum(a) for a in counter.values()))
def tiny_exact_query():
    # Full enumeration, no sampling, two binary symbols per key.
    # Duplicating positives once per edit index balances classes exactly.
    tiny={name:defaultdict(lambda:[0,0]) for name in ('raw','mix','hard8','hard12','mix_no_pilot','reference_only','main_only')}
    late_marg=[Counter(),Counter()]
    main_marg=[Counter(),Counter()]
    clk={0:Counter(),1:Counter()}
    for a,b,p,y,e in itertools.product(range(4),range(4),range(2),range(2),range(2)):
        u=(a,b)[p]
        w=u if y else u^(1<<e)
        keys=dict(raw=(a,b,p,w),mix=(a,b,p,w),hard8=(a,p,w),hard12=(b,p,w),
                  mix_no_pilot=(a,b,w),reference_only=(p,w),main_only=(a,b))
        for k,kk in keys.items():tiny[k][kk][y]+=1
        late_marg[y][p,w]+=1
        main_marg[y][a,b]+=1
        clk[p][a,b]+=1
    assert late_marg[0]==late_marg[1] and main_marg[0]==main_marg[1] and clk[0]==clk[1]
    d={name:str(bayes_accuracy(v)) for name,v in tiny.items()}
    assert d==dict(raw='1',mix='1',hard8='3/4',hard12='3/4',mix_no_pilot='7/8',
                   reference_only='1/2',main_only='1/2')
    # For exact zero-error all-unequal task every two latent payload-pairs
    # have some witness making the true and false label distinct. This
    # graph is complete, proving an injective finite-state encoding.
    keys=list(itertools.product(range(4),repeat=2));edges=0
    for x,xp in itertools.combinations(keys,2):
        u=[j for j in (0,1) if x[j]!=xp[j]]
        assert u
        p=u[0];ref=x[p]
        assert (ref==x[p]) != (ref==xp[p])
        edges+=1
    assert edges==math.comb(len(keys),2)
    # Boundary counterexample: if late reveals its *own* clock only,
    # detecting P_main==P_ref is impossible while main is clock-invariant.
    neg=[Counter(),Counter()]
    for a,b,pm,pr in itertools.product(range(4),range(4),range(2),range(2)):
        neg[int(pm==pr)][a,b,pr]+=1
    assert neg[0]==neg[1]
    return dict(exact_joint_outcomes=128,optimal_accuracy=d,
                label_marginals_equal='main, ref, payload/clock alone',
                main_clock_posterior='1/2 vs 1/2',
                all_unequal_complete_confusability_edges=edges,
                all_unequal_exact_tiny_required_states=len(keys),
                all_unequal_example_required_states=2**(2*len(INDEX)),
                foreign_clock_only_task_accuracy='1/2')
def main():
    return dict(scope=clean_scope(),fixed=fixed_values(),exact=tiny_exact_query())
if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
