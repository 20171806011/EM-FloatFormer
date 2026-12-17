"""Exact latent-sign and block-state replay. No recordings, ML or paid tools."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import lcm
import json

SIGNS=(-1,1)
ANS=tuple(product(SIGNS,repeat=2))
GUESS_BOOKS=tuple(product(ANS,repeat=2))
PREFIXES=tuple(product(SIGNS,repeat=2))

def mass(e,r):return (1+e*r)/2

def chance_rows(a,menu):
    """Hypothetical independent old, short, late errors with stable reliabilities."""
    for q,(p,r,g) in enumerate(menu):
        for x,b,c,e0,es,e1 in product(SIGNS,repeat=6):
            w=p*mass(e0,a)*mass(es,r)*mass(e1,g)/8
            if w:
                yield ((x,b,c,q),(b*es,x*e0*c*e1),w)

def weighted_store(book,guess,y):
    first=book[guess]
    return (sum(s==t for s,t in zip(first,y)),int(first==y))

def mask(f,x,b):
    i=PREFIXES.index((x,b))
    return (f>>i)&1

def group_rows(rows,group):
    out=defaultdict(Counter)
    for h,y,w in rows:out[group(*h)][y]+=w
    return out

def utilities(out,book):
    v=[]
    for truth_mass in out.values():
        x=[]
        for z in (0,1):
            push=[(w,weighted_store(book,z,y)) for y,w in truth_mass.items()]
            x.append((sum(w*hit[0] for w,hit in push),sum(w*hit[1] for w,hit in push)))
        v.append(x)
    return v

def max_scores(out):
    score=[F(-1),F(-1)]
    for book in GUESS_BOOKS:
        a=utilities(out,book)
        options=(sum(max(s[0][k],s[1][k]) for s in a) for k in (0,1))
        for k,z in enumerate(options):
            score[k]=max(score[k],z)
    return score[0]/2,score[1]

def check_small_explicit(a,menu):
    rows=list(chance_rows(a,menu))
    assert sum(w for _,_,w in rows)==1
    truth=group_rows(rows,lambda x,b,c,q:q)
    assert all(t[y]==menu[q][0]/4 for q,t in truth.items() for y in ANS)
    report={}
    for f in range(16):
        p=group_rows(rows,lambda x,b,c,q:(mask(f,x,b),c,q))
        cc=max_scores(p)
        u=abs(sum(x for x,b in PREFIXES if mask(f,x,b)==0))
        v=abs(sum(b for x,b in PREFIXES if mask(f,x,b)==0))
        expected=sum(w*max(r*v,a*g*u)/2 for w,r,g in menu)
        diag=utilities(p,((1,1),(-1,-1)))
        assert sum(max(z[0][0],z[1][0]) for z in diag)/2==F(1,2)+expected/4
        assert sum(max(z[0][1],z[1][1]) for z in diag)==F(1,4)+expected/4
        report[f]={'profile_absolute_old_short':[u,v], 'avg':str(cc[0]),'joint':str(cc[1])}
    sym=sum(w*max(r,a*g) for w,r,g in menu)
    route_amount=max(sum(w*r for w,r,_ in menu),sum(w*a*g for w,_,g in menu))
    static=(F(1,2)+route_amount/4,F(1,4)+route_amount/4)
    cross=(max(F(y['avg']) for y in report.values()),max(F(y['joint']) for y in report.values()))
    assert cross==static
    term=max_scores(group_rows(rows,lambda x,b,c,q:(x,b,c,q)))
    assert term==(F(1,2)+sym/4,F(1,4)+sym/4)
    return rows,report,term,cross

def late_public_decoder(rows):
    best=[F(0),F(0)]
    for f in range(16):
        # The prefix f still cannot depend on q. The per-mode final bit
        # and decoder can be chosen by separate table in this comparison.
        cols=[max_scores(group_rows([r for r in rows if r[0][3]==q],
                                  lambda x,b,c,q:(mask(f,x,b),c))) for q in (0,1)]
        total=(sum(c[0] for c in cols),sum(c[1] for c in cols))
        best=[max(best[i],total[i]) for i in (0,1)]
    return tuple(best)

def explicit_final_tables(rows):
    """Exhaust all reduced prefix, final encoder, and decoder truth tables."""
    denom=lcm(*(w.denominator for _,_,w in rows))
    best=[-1,-1]
    tested=0
    for f in range(16):
        raw=group_rows(rows,lambda x,b,c,q:(mask(f,x,b),c,q))
        obs=tuple(product((0,1),SIGNS,(0,1)))  # unused states still get lookup entries
        out={i:{t:denom*v for t,v in raw[i].items()} for i in obs}
        assert all(w.denominator==1 for vals in out.values() for w in vals.values())
        out={i:{t:int(v) for t,v in raw.items()} for i,raw in out.items()}
        for book in GUESS_BOOKS:
            a=utilities(out,book)
            for final_table in range(256):
                st=[k[(final_table>>j)&1] for j,k in enumerate(a)]
                best=[max(best[i],sum(s[i] for s in st)) for i in (0,1)]
                tested+=1
    return tested,(F(best[0],2*denom),F(best[1],denom))

def terminal(x,b,c,ell,r):
    return x*c if ell>r else b

def streaming(x,b,c,ell,r,late_preview,prefer_short):
    """On each transition only 'st' is the data-dependent state passed forward."""
    def block_x(observation): return observation
    def block_b(state,observation,preview,r,prefer_short):
        # If preview is None no future quality can affect this write.
        use_short=prefer_short if preview is None else preview<=r
        return observation if use_short else state
    def block_c(state,observation,quality,r,has_preview,prefer_short):
        use_short=prefer_short if not has_preview else quality<=r
        return state if use_short else state*observation
    state=block_x(x)
    state=block_b(state,b,ell if late_preview else None,r,prefer_short)
    return block_c(state,c,ell,r,late_preview,prefer_short)

def audit_codec(rows,a,menu,codec):
    score=[F(0),F(0)]
    for (x,b,c,q),y,w in rows:
        _,r,g=menu[q]
        z=codec(x,b,c,a*g,r)
        reward=weighted_store(((1,1),(-1,-1)),int(z==-1),y)
        score[0]+=w*reward[0]/2
        score[1]+=w*reward[1]
    return dict(avg=str(score[0]),both=str(score[1]))

def main():
    a=F(1)
    menu=((F(1,2),F(1,2),F(0)),(F(1,2),F(1,2),F(1)))
    rows,P,term,peak=check_small_explicit(a,menu)
    n0,b0=explicit_final_tables(rows)
    assert late_public_decoder(rows)==peak
    assert n0==16*16*256 and term==(F(11,16),F(7,16)) and b0==peak==(F(5,8),F(3,8))
    comp={
       'terminal_one_bit_or_two_cross_block':audit_codec(rows,a,menu,terminal),
       'one_cross_block_static_short':audit_codec(rows,a,menu,lambda *vals:streaming(*vals,False,True)),
       'one_cross_block_static_relation':audit_codec(rows,a,menu,lambda *vals:streaming(*vals,False,False)),
       'one_cross_block_with_early_quality_preview':audit_codec(rows,a,menu,lambda *vals:streaming(*vals,True,True)),
    }
    assert comp['one_cross_block_with_early_quality_preview']==comp['terminal_one_bit_or_two_cross_block']
    assert comp['one_cross_block_static_short']==comp['one_cross_block_static_relation']
    # Broader exact models, including zero priors and likelihoods, imperfect old
    # signs, nonconstant short reliability, non-straddling and equality cases.
    n=0;strict=0;nogap=0
    for a,r0,r1,g0,g1 in product((F(1,2),F(1)),(F(0),F(1,2),F(1)),(F(0),F(1,2),F(1)),
                                 (F(0),F(1,2),F(1)),(F(0),F(1,2),F(1))):
        small=((F(1,3),r0,g0),(F(2,3),r1,g1))
        held,_,tx,ox=check_small_explicit(a,small)
        assert late_public_decoder(held)==ox
        assert tx[0]-ox[0]==tx[1]-ox[1] and tx[0]>=ox[0]
        if tx[0]>ox[0]:strict+=1
        else:nogap+=1
        n+=1
    print(json.dumps({'synthetic_exact':True,'reduced_truth_tables_exhausted':n0,
      'strict_numeric_gap':'1/16','mode_reliability_grids_exact':n,'late_public_decoder_mode_grid_checks':n+1,'strict_cases':strict,'equal_cases':nogap,
      'terminal_vs_online_and_preview':comp,'all_prefix_partitions_two_mode':P},sort_keys=True))

if __name__=='__main__':main()
