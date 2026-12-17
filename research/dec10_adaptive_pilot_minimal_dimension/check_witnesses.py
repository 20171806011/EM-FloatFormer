"""Exact integer cross-check of the common-history witnesses for the five-bit lower bound."""
from itertools import combinations_with_replacement, product
from collections import Counter

def centers_fit(x, reports):
    e, a = x
    assert reports
    for i, amp in enumerate(a):
        c=[s[i]*amp+b for s,b in reports]
        assert max(c)-min(c)<=2*e, (e,a,i,reports,c)

def witness(a,e,groups,free=(),until=None):
    """In its own first-shot coordinates, monotone positive-to-negative flips."""
    p=[1]*len(a)
    b=0
    rows=[]
    for j in range(len(groups)+1):
        if j:
            g=groups[j-1]
            for u in g:
                p[u]=-1
            b+=2*max(max(a[i]-e,0) for i in g)
        active=free if until is None or j<until else ()
        for vals in product((-1,1),repeat=len(active)):
            q=p.copy()
            for i,s in zip(active,vals):
                q[i]=s
            if free and not active:
                for i in free:
                    q[i]=-1
            rows.append((q,b))
    centers_fit((e,a),rows)

def initial(e,a,n):
    S=sum(a)
    t=2*e
    if S<=2*t:
        witness(a,e,[(2,),(3,)],(0,1))
        n["initial_prism_squared"]+=1
    elif S<=3*t:
        if a[2]<=e:
            assert all(x<=e for x in a[:3])
            n["middle_cube"]+=1
        elif a[0]>e:
            witness(a,e,[(i,) for i in range(5)])
            n["middle_all_high_chain"]+=1
        elif 2*S<=9*e:
            witness(a,e,[(1,),(2,)],(0,))
            n["middle_prism"]+=1
        elif a[0]+a[1]<=2*e:
            witness(a,e,[(1,),(2,)],(0,),until=2)
            n["middle_pendant"]+=1
        else:
            witness(a,e,[(4,),(0,),(1,),(2,),(3,)])
            n["middle_chain_end_credits"]+=1
    elif S<=4*t:
        if a[0]+a[1]<=3*e:
            witness(a,e,[(0,),(1,)])
            n["high_fixed_others"]+=1
        else:
            assert a[-1]<=2*e and a[0]>e
            witness(a,e,[(0,),(1,2,3,4)])
            n["high_all_vary"]+=1
    else:
        assert a[0]<=t
        n["highest_edge"]+=1

def residual_l_cube(e,a,n):
    x,y,u,v=a
    S=sum(a)
    if S>6*e:
        assert min(a)<=2*e
        n["residual_edge"]+=1
    elif S>4*e:
        if x>2*e:
            assert u+v<2*e
        elif u>2*e:
            assert x+y<2*e
        else:
            witness(a,e,[(0,),(2,)])
        n["residual_corner"]+=1
    elif y>=v:
        triple=sorted((x,u,v))
        witness(triple,e,[(1,),(2,)],(0,))
        n["residual_eliminate_large_L_axis"]+=1
    else:
        hi,lo=max(x,u),min(x,u)
        if y+hi<=2*e:
            assert all(p+q<=2*e for p,q in [(x,y),(x,u),(y,u)])
            n["residual_quiet_prism"]+=1
        elif hi<=e or y>=e:
            triple=sorted((x,u,v))
            witness(triple,e,[(1,),(2,)],(0,))
            n["residual_prism_inside_cube"]+=1
        else:
            assert hi==u and y<e<u
            assert S>3*e and x+u<=2*e
            # Square on x and u with fixed y. Pendant changes y at an
            # available L-corner, choosing free u to compensate the change.
            for corner in (-1,1):
                for orient in (-1,1):
                    h=u-e
                    rows=[((sx,orient,su,-1),-h*su) for sx,su in product((-1,1),repeat=2)]
                    rows.append(((corner,-orient,-orient,-1),h*orient))
                    centers_fit((e,a),rows)
            n["residual_pendant"]+=1

if __name__=="__main__":
    n=Counter()
    for e in range(1,6):
        for a in combinations_with_replacement(range(10*e+1),5):
            S=sum(a)
            if 2*e<S<=10*e:
                initial(e,a,n)
        for x,y in combinations_with_replacement(range(8*e+1),2):
            if x+y>8*e:
                continue
            for u in range((8*e-x-y)//2+1):
                for v in range(u,8*e-x-y-u+1):
                    if x+y+u+v>2*e:
                        residual_l_cube(e,(x,y,u,v),n)
    for k,v in sorted(n.items()):
        print(k,v,sep="\t")
