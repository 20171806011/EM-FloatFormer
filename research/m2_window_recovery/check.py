"""Independent rational guard geometry and noisy-score diagnostics."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import cos, exp, pi, sqrt

def check_guards():
    num=0; biggest=0
    for ni,nj in [(4,7),(19,18),(31,47)]:
        labels=defaultdict(list)
        for i,j in product(range(ni),range(nj)):
            labels[(i+j,j%2)].append((i,j))
        biggest=max(biggest,max(map(len,labels.values())))
        for t in [F(k,8) for k in range(9)]:
            h=F(3,5*ni); w=F(3,5*nj); width=w+t*h
            centre=lambda i,j: (F(j)+F(1,2))*w-t*(F(i)+F(1,2))*h
            for grp in labels.values():
                for i,j in grp:
                    y=centre(i,j)
                    for ii,jj in grp:
                        if (i,j)==(ii,jj):continue
                        z=centre(ii,jj)
                        assert (z-y)==(jj-j)*width and abs(z-y)>=2*width
                        for edge in (-1,1):
                            obs=y+edge*width*F(7,8)
                            assert abs(obs-y)<abs(obs-z)
                        num+=1
    print(f"Exact anti-diagonal guard: {num} ordered same-color pairs, max {biggest} real branches per color.")

def score_sample(h,w,sigma,n=42):
    # Integrate a bounded-contrast oscillatory source, not a Gaussian prior.
    vals=[]
    for t in (0,.125,.5,1):
        y1=-t*h-7*sigma; y2=w+7*sigma; t_score=t_cov=0.
        dy=(y2-y1)/(4*n); rows=[]
        for i,j in product(range(n),repeat=2):
            s=h*(i+.5)/n; v=w*(j+.5)/n
            weight=(1+.4*cos(39*s-23*v+5*s*v))/(n*n)
            rows.append((v-t*s,weight))
        norm=sum(wt for _,wt in rows)
        for i in range(4*n):
            y=y1+dy*(i+.5); p=noise=0.
            for x,wt in rows:
                g=(y-x)/sigma
                k=wt*exp(-g*g/2)/(sigma*sqrt(2*pi)*norm)
                p+=k; noise+=g*k
            t_score+=dy*noise**2/p
            if t>0:
                s0=min(h,max(0.,(w/2-y)/t))
                ref=-t*(exp(s0)-1-s0)
                t_cov+=dy*noise*ref
        assert 0<t_score<1 and t_cov>=-1e-13
        vals.append((t_score,t_cov))
    return vals

if __name__=="__main__":
    check_guards()
    for h,w in [(.06,.5),(.5,.06),(.24,.24)]:
        u=score_sample(h,w,.02,48)
        v=score_sample(h,w,.02,96)
        dev=max(abs(x1-x2) for pair1,pair2 in zip(u,v) for x1,x2 in zip(pair1,pair2))
        assert dev<1e-3
        print(f"Gaussian score and monotone cross moment, h={h:.2f}, w={w:.2f}; doubling diff {dev:.2e}:")
        print(" ".join(f"{a:.6f}/{b:.8f}" for a,b in v))
    print("Quadrature is illustrative, not a uniform continuum bound.")
