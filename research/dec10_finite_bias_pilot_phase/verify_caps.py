"""Audit low and high B constructive witness caps using integer arithmetic."""
from itertools import combinations_with_replacement, product

def excess(z, eta):
    return max(0,z-eta)

def phase_cases(eta,m):
    T=eta+m
    counts=[0,0,0,0]
    for a,b,c,d,e in combinations_with_replacement(range(5*T+1),5):
        S=a+b+c+d+e
        if not T<S<=5*T:
            continue
        if S<=2*T:
            h=excess(c,eta)+excess(d,eta)
            assert h<=m and b+h<=eta
            counts[0]+=1
        elif S<=3*T:
            h=excess(b,eta)+excess(c,eta)
            assert h<=m and a+h<=eta
            counts[1]+=1
        elif S<=4*T:
            assert excess(a,eta)+excess(b,eta)<=m
            counts[2]+=1
        else:
            assert a<=T
            counts[3]+=1
    return counts

def prism_square_cases(eta,m):
    T=eta+m
    counts=[0,0,0,0,0]
    for x,y in combinations_with_replacement(range(4*T+1),2):
        for u in range(max(0,4*T-x-y)//2+1):
            for v in range(u,4*T-x-y-u+1):
                S=x+y+u+v
                if not T<S<=4*T: continue
                if S<=2*T:
                    if y>=v:
                        a,b,c=sorted([x,u,v])
                        h=excess(b,eta)+excess(c,eta)
                        assert h<=m and a+h<=eta
                        counts[0]+=1
                    else:
                        M,l=max(x,u),min(x,u)
                        if y+M<=T:
                            counts[1]+=1
                        elif M<=eta or y>=eta:
                            h=excess(M,eta)+excess(v,eta)
                            assert h<=m and l+h<=eta
                            counts[2]+=1
                        else:
                            assert x+u<=T and u<=T and S>T+eta
                            counts[3]+=1
                elif S<=3*T:
                    if x>T:
                        assert u+v<T
                    elif u>T:
                        assert x+y<T
                    else:
                        assert excess(x,eta)+excess(u,eta)<=m
                    counts[4]+=1
                else:
                    assert min(x,u)<=T
    return counts

def high_caps(eta):
    med=hi=0
    for a,b,c,d,e in combinations_with_replacement(range(8*eta+1),5):
        S=a+b+c+d+e
        if 9*eta<2*S<=12*eta and a<=eta and a+b>2*eta:
            H=sum(excess(x,eta) for x in [a,b,c,d,e])
            assert 2*H<=3*eta and H<=eta+a and H-excess(d,eta)<=eta
            med+=1
        if 6*eta<S<=8*eta and a+b>3*eta:
            assert eta<a and e<=2*eta
            H=excess(a,eta)+excess(e,eta)
            assert 2*H<=3*eta
            hi+=1
    return med,hi

if __name__=="__main__":
    print("eta\tB\tinitial_prism_square\tinitial_prism\tinitial_corner\tinitial_edge\tcube_prism\tquiet_prism\tother_prism\tpendant\tresidual_corner\thigh_middle_cap\thigh_strong_cap")
    for eta in range(1,7):
        med,hi=high_caps(eta)
        for m in range(2*eta//3+1):
            print(eta,m,*phase_cases(eta,m),*prism_square_cases(eta,m),med,hi,sep="\t")
