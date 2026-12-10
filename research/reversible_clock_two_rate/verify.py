"""Exact fixed-path two-mode certificate; Python >= 3.9, standard library."""
from fractions import Fraction as Q
import json
from math import sqrt

SHORT = list(range(1, 10)) + list(range(-8, 0))
LONG = [1,2,-1] + list(range(3,10)) + list(range(-8,-2)) + [1,-2,-1]

def audit_ops(moves):
    st, load, peak = set(), [], 0
    for m in moves:
        j=abs(m); assert j==1 or j-1 in st
        assert (j not in st) == (m>0)
        before=len(st)
        if m>0: st.add(j)
        else: st.remove(j)
        load.append(before+len(st)); peak=max(len(st),peak)
    assert st == {9}
    return load,peak

def table(us):
    least,counts,witness={}, {}, {}
    def go(i,k,s,ticks,prev,cuts,b):
        if i==len(us):
            if i+s<=36:
                counts[k]=counts.get(k,0)+1
                if k not in least or ticks<least[k]:
                    least[k]=ticks; witness[k]=(b,list(cuts),i+s)
            return
        for slow in (0,1):
            flip= (i>0 and slow!=prev)
            go(i+1,k+int(flip),s+slow,
               ticks+(9+2*us[i] if slow else 18+us[i]),slow,
               cuts+((i,) if flip else ()),slow if i==0 else b)
    go(0,0,0,0,-1,(),0)
    return least,counts,witness

def main():
    output={}
    for name,ops,eb in [('short',SHORT,(467,447,435)),('long',LONG,(485,453,433))]:
        us,peak=audit_ops(ops)
        e,counts,w=table(us)
        assert (e[0],e[1],min(v for k,v in e.items() if k>=2))==eb
        assert e[2]==eb[2] and all(x>=eb[2] for k,x in e.items() if k>2)
        shared=2*len(us)+Q(sum(us),4)
        continuous=2*sum(sqrt(u/2) for u in us)
        assert sum(counts.values())==sum(__import__('math').comb(len(us),i)
            for i in range(len(us)+1) if len(us)+i<=36)
        output[name]={'twice_load_by_step':us,'peak':peak,'legal_full_words':sum(counts.values()),
             'switch_class_sixths':dict(sorted(e.items())), 'opt_witness_all_classes':
             {k:{'initial_slow':b,'cut_indices':c,'thirds_of_time':t} for k,(b,c,t) in sorted(w.items())},
             'shared_half_energy':str(shared),'free_continuous_energy_rounded':round(continuous,7)}
    # The two lower envelopes are piecewise affine. Test every breakpoint in their
    # union, the crossing, a representative of every complementary interval,
    # and the constant tail (the Lean theorem covers all real c >= 0).
    cuts=sorted(set([Q(0),Q(2),Q(7,3),Q(10,3),Q(16,3)]))
    fees=sorted(set(cuts+[(u+v)/2 for u,v in zip(cuts,cuts[1:])]+[Q(6)]))
    order=[]
    for c in fees:
        S=min(Q(x,6)+i*c for i,x in output['short']['switch_class_sixths'].items())
        L=min(Q(x,6)+i*c for i,x in output['long']['switch_class_sixths'].items())
        assert (L<S)==(c<Q(7,3)) and (L==S)==(c==Q(7,3)) and (L>S)==(c>Q(7,3))
        order.append([str(c),str(S),str(L)])
    output['envelope_samples_c_short_long']=order
    print(json.dumps(output,indent=2,sort_keys=True))
if __name__=='__main__': main()
