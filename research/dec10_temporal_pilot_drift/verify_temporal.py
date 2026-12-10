"""Finite replay of the two-bit adaptive scalar protocol with exact integers."""
from itertools import product

STATES=tuple(product((-1,1),repeat=2))

def fits(nominal, y, eta, drift):
    """The inferred bias intervals admit a Lipschitz trajectory iff pairwise."""
    d=[u-v for u,v in zip(y,nominal)]
    return all(abs(d[i]-d[j])<=2*eta+drift*(j-i)
               for i in range(len(d)) for j in range(i+1,len(d)))

def scalar(eta,D):
    A=(3*eta+3*D)//2+1
    C=A-D
    V=2*eta+2*D-A+1
    assert min(A,C,V)>0
    assert A+C>3*eta+2*D
    assert A+V>2*eta+2*D and C+V>2*eta+D
    assert A+C+V<4*eta+2*D
    hcount=amb=tests=0
    traces=set()
    extrema=[-eta,0,eta]
    for s in STATES:
        for e0,e1,e2 in product(extrema,repeat=3):
            for d1,d2 in product([-D,0,D],repeat=2):
                # normalize y0=0; true b0=-e0.
                y=(0,s[0]*A-e0+d1+e1,s[1]*C-e0+d1+d2+e2)
                p=[w for w in STATES if fits((0,w[0]*A,w[1]*C),y,eta,D)]
                assert s in p and 1<=len(p)<=2
                hcount+=1
                if len(p)==2:
                    amb+=1
                    traces.add(y)
                    i=next(i for i in range(2) if p[0][i]!=p[1][i])
                    for d3,e3 in product([-D,0,D],extrema):
                        new=-s[i]*V-e0+d1+d2+d3+e3
                        assert (y[i+1]-new)*s[i]>0
                        tests+=1
    assert amb and tests
    print(eta,D,A,C,V,A+C+V,4*eta+2*D,hcount,amb,len(traces),tests,sep="\t")

if __name__=="__main__":
    print("eta\tD\tfirst\tsecond\treverse\tupper\tfixed_inf\tpaths\tambiguous_paths\tambiguous_prefixes\treverse_paths")
    for D in [0,1,17,40,75,99]:
        scalar(1000,10*D)
