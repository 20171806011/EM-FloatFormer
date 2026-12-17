"""Self-contained finite checks, Python 3.10+, no physical measurements."""
from collections import Counter
from itertools import product
from json import dumps

if not __debug__:
    raise SystemExit("enable assertions")

G=(24,13,11,10,5,9,6,7,14,17,49,33,16,32,15,48)
P={0,15,48,63}
HIT={j^24 for j in P}
AMBIENT=P|HIT
BIT=(0,1)


def parity(x):
    return x.bit_count() & 1


def reference(s, base, d):
    # Conditional posterior, multiplied by 56, for a nonconstant paired
    # query. "base" is its reliable value at the original p=0; use only s
    # actually received on the particular run in question.
    wt=[3**sum(x==p for x in s) for p in BIT]
    z=sum(wt)
    num=sum(wt[p]*(base^(p*d)) for p in BIT)
    assert 28*num%z==0
    return 14+28*num//z


def checks():
    rows=choices=0
    # Every row action, both candidate positions, every latent probe triple,
    # every pair of buy/skip statuses, and all query offsets.
    for action,u,s,active,other in product((15,48),range(64),product(BIT,repeat=3),BIT,BIT):
        A=parity(action&u)
        B=parity(24&u)
        old=s if active else s[:1]
        new=s if other else s[:1]
        turn=(sum(s)>=2)!=s[0]
        unanimous=sum(s) in (0,3)
        for base,b_i,b_24 in product(BIT,repeat=3):
            d=B^b_24
            r=A^b_i
            before=reference(old,base,d)
            after=reference(new,base^r,d)
            expected=r
            if active!=other:
                if turn:
                    expected=r^d
                elif unanimous:
                    expected=r|d
            assert (before!=after)==expected
            rows+=1
        if active:
            for base in BIT:
                ans=[]
                for c in BIT:
                    d=B^c
                    before=reference(old,base,d)
                    after=reference(new,base^A,d)
                    ans.append(int(before!=after))
                if turn:
                    assert (ans[0]^ans[1])==1-other
                    assert ans[0]==parity(u&(action^(24*(1-other))))
                else:
                    assert (ans[0]&ans[1])==A
                choices+=1
    assert rows==32768 and choices==4096
    return dict(counterfactual_posteriors=rows,decoded_row_tests=choices)


def directions():
    tables=Counter()
    for z,f,g,b in product(range(64),BIT,BIT,BIT):
        x,y=15^(24*f),48^(24*g)
        assert x and y and x!=y
        t=z^(24*b)
        answers=Counter((parity(row&t),parity(row&x),parity(row&y)) for row in range(64))
        assert len(answers) in (4,8)
        assert len(set(answers.values()))==1
        if z not in AMBIENT:
            assert len(answers)==8
            assert max(answers.values())**3==512
        else:
            assert max(answers.values())**3<=4096
        # For each one-side statement, use actual unrestricted rows.
        for w in (x,y):
            assert max(Counter(parity(row&w) for row in range(64)).values())**3==32768
        tables[('generic' if z not in AMBIENT else 'inside',len(answers)**3)]+=1
    # A fixed shifted pair can have a different span.
    assert 23 in {0,23,48,23^48} and 23 not in P
    assert 15 not in {0,23,48,23^48} and 15 in P
    return [[*k,v] for k,v in sorted(tables.items())]


def span(cols):
    out={0}
    for g in cols:
        out|={a^g for a in out}
    return out


def legal_counterexample():
    # Alternative lawful controller: defer until *after* 15 has been read.
    # Trigger on the 14-slot syndrome class AND a15=0.
    paused=0
    buy=0
    challenge=0
    moves=0
    peak=0
    states=[(0,span(G))]
    for i,g in enumerate(G[:14],1):
        H=span(G[i:])
        nxt=[]
        for q,kept in states:
            for bit in BIT:
                x=q^(g*bit)
                R=span([x,*H])
                assert R<=kept
                nxt.append((x,R))
                moves+=1
        states=nxt
        rank=len(H).bit_length()-1
        peak=max(peak,i+rank*3+3*(rank<6))
    assert peak==26 and moves==32766 and H==P
    for q,kept in states:
        for a15,a48 in product(BIT,repeat=2):
            z=q^(15*a15)^(48*a48)
            assert z in kept
            if q in HIT and not a15:
                buy+=1
                assert 24 in kept and 23 in kept
                for f in BIT:
                    assert (z^24*f) in kept
                if z==24:
                    challenge+=1
            else:
                paused+=1
    assert buy==2048 and paused+buy==65536 and challenge>0
    bounds=[2**24+2**21,2**25+2**22,(2**16*8+buy*4*64)*8]
    assert max(bounds)<2**27
    # On a15=0, all others zero, actual s=100, majority 0:
    # rows 0 and 8 have matching T and shifted action, but disagree at 15.
    t=24^24
    cells=[(parity(u&t),parity(u&23),parity(u&15)) for u in (0,8)]
    assert cells==[(0,0,0),(0,0,1)]
    # u24=1 alone is a sufficient witness, no matrix action required.
    current=reference((1,),0,1)
    stable=reference((1,0,1),0,1)
    mixed=reference((1,0,0),0,1)
    full=reference((1,1,1),0,1)
    assert [current,stable,mixed,full]==[35,35,21,41]
    # Check the matching upper-bound trigger of the main experiment.
    for z in range(64):
        for g in (0,15,48):
            assert ((z^g) in HIT)==(z in HIT)
    return dict(prefix_updates=moves,legal_buy_anchors=buy,all_other_anchors=paused,
                conservative_name_caps=bounds,action_collision=cells,
                skip_same_opposite_unanimous_times56=[current,stable,mixed,full])


def pricing():
    # For the zero class, three mixed lanes have L=3, regardless of
    # which effective column is relevant.  Charge the unanimous lane only
    # for occupying at least one genuine name.
    assert 3*8>=16
    assert 128>3*28
    assert 1*224>3*28
    return dict(strict_zero_slack='1/28',available_rounding='3/224',
                mandatory_raw_count=2**19,terminal_cap=2**27)


if __name__=='__main__':
    print(dumps(dict(probes=checks(),fibres=directions(),
                     witness=legal_counterexample(),price=pricing()),sort_keys=True,indent=2))
