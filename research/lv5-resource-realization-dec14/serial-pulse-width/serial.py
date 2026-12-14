"""Exact, bounded offline verifier for the serial-pulse manuscript, no dependencies."""
from fractions import Fraction as F
from itertools import combinations, product
import json

L, U, beta = F(1,4), F(3,4), F(1,2)
LAM = F(1,8)
C, D, E, LATE = 'C', 'D', 'E', 'L'


def words(m):
    return tuple(''.join(w) for w in product('01', repeat=m))


def shift(w, e):
    return (w+e)[-len(w):]


def posterior(w, p=F(1,2), lam=LAM):
    for e in w:
        p = lam*p+(1-lam)*(L if e=='0' else U)
    return p


def diagnostic(p):
    return F(1,4)+beta*p


def interval(w, lam=LAM):
    return diagnostic(posterior(w,L,lam)), diagnostic(posterior(w,U,lam))


def eps(m, lam=LAM):
    lo = beta*(U-L)*lam**m/2
    hi = beta*(U-L)*(1-2*lam)*lam**(m-1)/2
    assert 0 < lo < hi
    return (lo+hi)/2


def physical():
    count = 0
    for lam in (F(1,9), F(1,8), F(1,7), F(125001,1000000)):
        for x, a in product((0,1),(L,U)):
            q=lam*x+(1-lam)*a
            assert 0<q<1
        for m in range(1,8):
            W=words(m)
            ranges=sorted((a,b,w) for w in W for a,b in (interval(w,lam),))
            epsilon=eps(m,lam)
            for a,b,w in ranges:
                assert 0<a<b<1 and b-a<2*epsilon
                count += 1
            for (a,b,w),(c,d,v) in zip(ranges,ranges[1:]):
                assert c-b>2*epsilon
                count += 1
    return count


def lcs(W):
    a,*rest=sorted(set(W))
    for k in range(len(a),0,-1):
        if all(b.endswith(a[-k:]) for b in rest):
            return a[-k:]
    return ''


def alpha(points):
    return lcs(w for w,s in points),max(s for w,s in points)


def expand(t,b,m):
    return {(w,s) for w in words(m) if w.endswith(t) for s in range(b+1)}


def join(a,b):
    # Common-suffix operation also handles unequal-length annotations.
    return lcs((a[0],b[0])), max(a[1],b[1])


def image(t,b,m,e):
    return (t+e)[-m:],b+1


def subset_checks():
    n=0
    for m in range(1,4):
        W=words(m)
        full=[]
        for k in range(1,len(W)+1):
            for ws in combinations(W,k):
                pts={(w,(j*k+3*j*j+m)%3) for j,w in enumerate(ws)}
                full.append(pts)
                t,b=alpha(pts)
                assert pts <= expand(t,b,m)
                for e in '01':
                    q={(shift(w,e),s+1) for w,s in pts}
                    assert alpha(q)==image(t,b,m,e)
                    n+=1
        for j,a in enumerate(full):
            # Fixed one partner per nonempty suffix support.
            b=full[(j*73+19)%len(full)]
            assert alpha(a|b)==join(alpha(a),alpha(b))
            n+=1
    return n


def in_edges(V):
    return {a+v for v in V for a in '01'}


def out_edges(V):
    return {v+e for v in V for e in '01'}


def form(m, labels):
    """Canonical width formula; labels is one scheme per m-1 tail."""
    active_D={v[1:] for v, cfg in labels.items() if cfg[0]==D}
    for v in words(m-1):
        assert (labels[v][0]==D)==(v[1:] in active_D)
    Ctails={v for v,x in labels.items() if x[0]==C}
    Ltails={v for v,x in labels.items() if x[0]==LATE}
    Etails={v:x[1] for v,x in labels.items() if x[0]==E}
    P=Ltails|{u+e for u in active_D for e in '01'}|{
        v[1:]+e for v in Etails for e in Etails[v]}
    S=in_edges(Ctails)|{v+e for v in Etails for e in '01' if e not in Etails[v]}
    return (2**(m-1)-len(active_D)+len(Ctails),len(P)+len(S),len(S|out_edges(P))),P,S


def check_plan(m, labels, expected):
    """Simulate actual table keyed only by live label/current outcome.
    The checker (not controller) carries old history and oracle belief."""
    def start(w):
        v=w[-(m-1):]
        typ,mask=labels[v]
        return (typ,w if typ==C else v[1:] if typ==D else v)
    def first(code):
        typ,val=code
        if typ==C: return (None,('S',val))
        if typ==LATE: return (None,('P',val))
        raise ValueError('requires reply')
    def respond(code,e):
        typ,val=code
        if typ==D: return ('P',val+e)
        assert typ==E
        return ('P',val[1:]+e) if e in labels[val][1] else ('S',val+e)
    def second(code):
        typ,val=code
        if typ=='S': return [(None,val)]
        assert typ=='P'
        return [(e,val+e) for e in '01']

    layers=[set(),set(),set()]
    middle_spent={}
    actual_histories=0
    for pref,w in product(words(3),words(m)):
        code=start(w)
        layers[0].add(code)
        firstpaths=[(e,respond(code,e)) for e in '01'] if code[0] in (D,E) else [first(code)]
        for e,new in firstpaths:
            a=int(e is not None)
            middle_spent.setdefault(new,set()).add(a)
            layers[1].add(new)
            for f,out in second(new):
                layers[2].add(out)
                added=''.join(x for x in (e,f) if x is not None)
                physical_history=pref+w+added
                actual_histories+=1
                assert out==physical_history[-m:]
                a0,a1=interval(out)
                report=(a0+a1)/2
                assert abs(report-diagnostic(posterior(physical_history))) < eps(m)
                assert len(added)<=2
    widths=tuple(map(len,layers))
    assert widths==expected
    fw,P,S=form(m,labels)
    assert fw==widths and S|out_edges(P)==layers[2]
    return dict(widths=widths, rows=actual_histories,
                middle={p[0]+p[1]:sorted(s) for p,s in sorted(middle_spent.items())},
                final=sorted(layers[2]),
                max_spent=max(int(k[0]=='P')+max(v) for k,v in middle_spent.items()))


def families_two(m):
    """Typed incidence options, not all runtime policy tables."""
    entries=list(words(m-2))
    opts=((C,''),(LATE,''),(E,''),(E,'0'),(E,'1'))
    for old in product((D,*product(opts,repeat=2)),repeat=len(entries)):
        result={}
        for u,ab in zip(entries,old):
            if ab==D:
                result['0'+u]=result['1'+u]=(D,'01')
            else:
                result['0'+u],result['1'+u]=ab
        yield result


def frontier(W):
    W=set(W)
    return sorted(a for a in W if not any(a!=b and all(x<=y for x,y in zip(b,a)) for b in W))


def families_one(m):
    V=words(m-1)
    for assign in product('CEL',repeat=len(V)):
        C0={v for v,l in zip(V,assign) if l=='C'}
        E0={v for v,l in zip(V,assign) if l=='E'}
        L0={v for v,l in zip(V,assign) if l=='L'}
        S=in_edges(C0)|out_edges(E0)
        yield (len(V)+len(C0),len(S)+len(L0),len(S|out_edges(L0)))


def partitions(W):
    if not W:
        yield ()
        return
    a,*xs=W
    for P in partitions(xs):
        yield ((a,),)+P
        for j in range(len(P)):
            yield P[:j]+((a,)+P[j],)+P[j+1:]


def literal_two_bit(B):
    """Independent tiny oracle: enumerate initial partitions only at m=2.
    One first-label/outcome contributes one indivisible middle group. Choose
    legally how to handle each group, then merge only same compatible ports."""
    scores=set()
    first_tables=0
    final_tables=0
    for Pi in partitions(list(words(2))):
        for mask in product((False,True),repeat=len(Pi)):
            if any(mask) and not B: continue
            groups=[]
            for A,take in zip(Pi,mask):
                if take:
                    groups.extend((tuple(shift(w,e) for w in A),1) for e in '01')
                else:
                    groups.append((A,0))
            next_ports=[]
            for A,b in groups:
                choices=[]
                k=lcs(A)
                if len(k)==2:
                    choices.append(('S',k))
                if len(k)>=1 and b<B:
                    choices.append(('P',k[-1]))
                next_ports.append(choices)
            first_tables+=1
            for P in product(*next_ports):
                ports=set(P)
                visible={w for a,w in ports if a=='S'}|out_edges({w for a,w in ports if a=='P'})
                scores.add((len(Pi),len(ports),len(visible)))
                final_tables+=1
    return frontier(scores),first_tables,final_tables


def neck_bound(m,h):
    unseen=set(words(m))
    lengths=[]
    while unseen:
        a=min(unseen); p=a; n=0
        while p in unseen:
            unseen.remove(p)
            p=p[1:]+p[0]
            n+=1
        assert p==a
        lengths.append(n)
    return sum((n+h)//(h+1) for n in lengths),sorted(lengths)


def reachable_to(W,T,fuel):
    A=set(T)
    for k in range(fuel):
        A |= {w for w in W if all(shift(w,e) in A for e in '01')}
    return A


def terminal_oracle(m,fuel):
    W=words(m)
    Wset=set(W)
    tried=0
    for a in range(1,len(W)+1):
        for T in combinations(W,a):
            # Constant words are mandatory; prune without changing oracle.
            if W[0] not in T or W[-1] not in T: continue
            tried+=1
            if reachable_to(W,T,fuel)==Wset:
                return a,tried,' '.join(T)
    raise ValueError('unreachable')


def main():
    canonical={}
    for m in (2,3):
        for B in (1,2):
            W=list(families_one(m)) if B==1 else [form(m,plan)[0] for plan in families_two(m)]
            canonical[f'{m},{B}']=dict(layers=frontier(W),incidence_cases=len(W),
                                      common_min=min(map(max,W)))
    for B in (1,2):
        fr,initials,ends=literal_two_bit(B)
        assert fr==canonical[f'2,{B}']['layers']
        canonical[f'2,{B}']['oracle_initial']=initials
        canonical[f'2,{B}']['oracle_leaf']=ends
    joint3={v:((D,'01') if v in ('00','10') else (LATE,'') if v=='01' else (C,''))
            for v in words(2)}
    joint2={'0':(LATE,''),'1':(E,'0')}
    m4={v:defn for v,defn in zip(words(3),[(LATE,''),(D,'01'),(LATE,''),(LATE,''),
                                         (C,''),(D,'01'),(LATE,''),(E,'0')])}
    results=dict(tables=canonical, exact_interval_checks=physical(),exact_type_checks=subset_checks(),
        two_bit=check_plan(2,joint2,(2,2,3)), three_bit=check_plan(3,joint3,(4,4,5)),
        four_bit=check_plan(4,m4,(8,7,9)),
        rotation={str(m):neck_bound(m,2) for m in range(1,5)},
        terminal={str(m):terminal_oracle(m,2) for m in range(1,5)})
    for k in results['rotation']:
        assert results['rotation'][k][0]<=results['terminal'][k][0]
    assert [results['rotation'][str(m)][0] for m in range(1,5)]==[2,3,4,9]
    assert [results['terminal'][str(m)][0] for m in range(1,5)]==[2,3,5,9]
    assert results['tables']['3,1']['common_min']==6
    assert results['tables']['3,2']['common_min']==5
    assert results['three_bit']['middle']['P01']==[0,1]
    assert results['three_bit']['max_spent']==2
    # False width-only glue: standalone recoder for four suffixes has three
    # labels; actual e=1 group requires two different standalone labels.
    code=lambda w: 'P0' if w.endswith('0') else 'S'+w
    assert len({code(w) for w in words(2)})==3
    assert len({code(w) for w in ('01','11')})==2
    assert all(len({shift(w,e) for w in src})==2 for e in '01' for src in (words(2),))
    assert (1,2,4) in canonical['2,2']['layers']
    assert not any(a<=1 and b<=3 and c<=3 for a,b,c in canonical['2,2']['layers'])
    results['width_only_false_glue']={
            'standalone_stageA_receipt_labels':2,'stageB_reencoded_labels':3,
            'actual_shortest_end_width_at_first_width_one':4,'accepted_by_valid_glue':False}
    print(json.dumps(results,sort_keys=True,indent=2))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('this is an assertion verifier, not benchmark mode')
    main()
