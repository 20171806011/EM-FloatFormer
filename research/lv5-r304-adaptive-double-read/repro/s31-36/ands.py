"""R304. Two inputs observed jointly. Python 3.10+, standard library.
Save edges.py from the Appendix 31 in the same directory.
"""
from edges import *
from itertools import combinations_with_replacement
@lru_cache(None)
def ctr(m,t,y,g,op):
    return min(proj_op(2,m,op,(t,y,g),q,r,cl)for q,r in product((ql,qh),(rl,rh)))-1
def extra_row(op,z,gs,flags,cap):
    code,*rest=op
    if code==-1:
        app,k=rest
        assert 0<=cap<90 and app in (0,1)
        if table(z[1:])!=k:return 0
        if z[0]:return 1 if not app else -1
        def error(s):
            v=(s,*z[1:])
            return sum(v[i]^value(g,v)for i,g in enumerate(gs))
        a=error(1)-error(0)
        if app:return lower(1,a+cap,0)
        return -1/lower(-1,-a+cap,0)
    raise AssertionError('unexpected extra row')
def oriented(a,b,w):
    assert 0<=a<12 and w in (0,1)
    assert 0<=b<12 if w else b in core
    m,d=forms[a];t,e=forms[b]
    return (0,1)+(1,)*(d-1)+(0,)*(e-w),[(m,*range(1,d+1)),(t,*((0,) if w else ()),*range(d+1,d+e+1-w))]
def role(root,j):
    return (1,2)[j] if root==1 else 3
def center_vals(root,conf,proof,caps,cap):
    table0={(a,b,w)for (a,b,w),row in ROWS+EXTRA}
    m=forms[root][0]
    gs=[(m,1,2)];edges0=[]
    width=3
    for j,(b,w)in enumerate(conf):
        a=role(root,j)
        cols,trees=oriented(a,b,w)
        assert ((min(a,b),max(a,b),1) if w else (a,b,0))not in table0
        coords=(0,1+j,2-j,*range(width,width+len(cols)-3))
        width+=len(cols)-3
        gs.append((trees[1][0],*(coords[i]for i in trees[1][1:])))
        bottom=subscore(a,b,w,1,trees,proof[4+j])
        local={u:sum(t*edge(h,u,cols,trees,(a,b),caps)for h,t in proof[1+j])for u in product((0,1),repeat=len(cols))}
        edges0.append((coords,cols,trees,bottom,local))
    vals={}
    for z in product((0,1),repeat=width):
        vals[z]=None
        t=z[0];y=table(z[1:3]);g=table(value(h,z)for h in gs[1:])
        loss=sum(v*ctr(m,t,y,g,tuple(op))for op,v in proof[0])
        for j,(b,w)in enumerate(conf):
            cc,cols,trees,bottom,local=edges0[j]
            v=tuple(z[i]for i in cc)
            assert value(trees[0],v)==value(gs[0],z)
            assert value(trees[1],v)==value(gs[1+j],z)
            loss+=local[v]
            key=v[1],table(v[i]for i in trees[1][1:]),value(gs[0],z)if w else -1
            loss+=bottom[key]
        loss+=sum(v*extra_row(h,z,gs,conf,cap) for h,v in proof[3])
        vals[z]=loss
    return gs,vals


def run(cases):
    caps=[[a for a,row in HULL[str(d)+"."+str(m)]]for d,m in ms]
    forb={(a,b,w)for (a,b,w),row in ROWS+EXTRA}
    def can(i):
        return [(b,1)for b in range(12)if b!=5 and (min(i,b),max(i,b),1)not in forb]+[(b,0)for b in core if b!=5 and (i,b,0)not in forb]
    def name(c):
        return ''.join(label[b]+str(w)for b,w in c)
    ex={}
    stats={}
    for (root,c,k),proof in cases:
        assert root in (1,3) and len(c)==2 and k in (0,99)
        assert root==1 or c==sorted(c)
        assert len(proof)==6 and all(type(v)==int and v>0 for row in proof for _,v in row)
        gs,val=center_vals(root,c,proof,caps,k)
        v=min(val.values())/S
        assert v>0,(root,c,k,float(v))
        key=(root,tuple(map(tuple,c)))
        assert key not in ex
        ex[key]=k
        s=stats.setdefault((root,k),[0,0,0,Q(1)])
        s[0]+=1;s[1]+=sum(map(len,proof));s[2]+=len(val);s[3]=min(s[3],v)
    for (root,k),(n,h,p,v)in sorted(stats.items()):
        print(label[root],k,n,'rows',h,'cols',p,'gap',float(v))
    assert len(can(1))==8
    assert all(ex[1,(e,(3,1))]==99 for e in can(1))
    T=can(3)
    T.remove((2,1))
    assert len(T)==13
    assert all(ex[3,tuple(sorted((e,(9,1))))]==99 for e in T)
    for t,rows in ((1,list(product(can(1),can(2)))),(3,list(combinations_with_replacement(sorted(T),2)))):
        assert len(rows)==(88 if t==1 else 91)
        for k in (99,0):
            left=[c for c in rows if ex.get((t,c),-1)<k]
            print(label[t],k,'remaining',len(left),' '.join(sorted(map(name,left))))
            if k:continue
            for p,r in left:
                if t==1:
                    assert p[1]
                    if not r[1]:assert p[0]in (1,8)
                else:
                    assert any(w and b in (3,6,10) for b,w in (p,r))
                    assert not any(w and b in (7,8)for b,w in(p,r))
                    if (11,1) in (p,r):assert p in ((6,1),(10,1))
import zlib,base64
DATA=json.loads(zlib.decompress(base64.b64decode("""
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
iaK641GfZzykkqhwKm39lMSRWhT/PrNGSYmHV/HKenmF8mz1tHXLBfVsbmkz5xNyPiPnU0o+peRTaj6l5lNqPqXlU1o+Zc2nrPmUNZ+y5VO2fM
qeT9nzKXs+pedTej7llhgpa7eX9hcKeiOhFxqiFyKiGxXlHNS+HPTloC8H/R9xUE2vCuORqNWqlU5vpQEall5nTtlsPYv347WWX931AdKM4Pb6
WiOzRw6G401kVhk4Ks8VTvPWH3kAaomsDXSL6lxXehUHebR62jqKgyTNLW3mfELOZ+R8yuBppSigEcVi1izpz+ZR9CNptrzZ02bLp7R8yrpOmR
PX/fIrqqXxGTo+sCpJVCdr0/sVGMXxGfkSze83w8sLK4oyu/7DzW9coRotZb1uIVQGY6RalV85hkGPlcX1Vn9XuPco7jY/wU9bPW0dEiBpbmkz
5xNyPiPnU47wqoJzd6WyKpGkecRXJc2WN3vabPmUlk9Z8ylrvsua77LlB9vyg+35wfZ8yp5P6fmUnk+556dM2u2l/YWC3kjohYbohYjoRkU5nz
+uL7847IvDvjjsb3DYemu8JQClHnkIJtXY3Kkp3RTjTzeikXNHSGRxTq3vGEnj0Vq3/isk56NoI5f7ePw+2ntYV4vsDv2uPyHoI9S5rXmun62e
tm5f7tnc0mbOJ+R8Rs6nHPozytZHrak1PDlpVsqbLW/2tNnyKS2fsuZT1nyXNd9lyw+25Qfb84Pt+ZQ9n9LzKT3f5ZYkMWu3l/b8bLdA5az9ZV
5+mZfXeed34hFshvZayhrkARzrYlv2o+MOLSrHOLAr/XsXHOXrD/7v+4Nreun3RVFfFPVFUX+DouTLQV8O+nLQ/4KD9MtBXw76ctD/goPut/oR
WuO19C1sbyu/EeXXWlk5qEaZDavCz6A2C/u9a1vzTzxbPW0dEW1Jc0ubOZ+Q8xk5n1LyKSWfUvMpNZ9S8yktn9LyKWs+Zc2nrPmULZ+y5VP2fM
qeT9nzKT2f0vMpt3QHWbu9tL9Q0BsJvdAQvRARvVAR8Rvlvsz7Qkj0Qkn0Qkr0Qkv0Qkz0Qk30Qk70Qk/0QlDU3lj1Zd4XmqIXoqIXqqIXsqIX
uuIXuuIXuuIXuuIXuuI32fQmnN6k0wtd8Qtd8Qtd8Qtd8Qtd8Qtd8Y2ucgXSvgrkq0C+CuSrQL4K5KtA/k6BtDymq1aKt6RHEnWp0iKZgk5R7N
HNW7coB7wGt8uoo1HX2klSTauU1/T+UeojEjz/prIfmD0eR93eeluvzb3LegVxa/Okbbt+uDe2pJGzaTibh7OJJJtIsok0m0iziTSbyLKJLJuo
PifaH1aK9KgUr8vDSmtMpba1ZChHUQ7t3Hx5WPkcoaYjtHSEno6wFd94DEGUjrHnOn0Movkglg9S80F6Poing/DLkeZnyvmhcn6qnB8r5+fK+c
FKfrCSH6zkJyj5CUp+VJIfleZnoi+Elm9e881bvkvLd2n5Li3fpeW7tHyXNd9lXXeZS+tnkCSJEutZ84IFP27d+1LMojkJ97aKcNemUVdE71l7
osxOafqr2uksHm8415ysSx5crM20PNPQncVhrER+2vI5/mN5qiVazPotKnPRFGd4SSlVrPZblmy2KLpebI3xTVo9bd1y3D+bW9rM+YScz8j5lC
NkhKPaSytzMtWWNo+QkaTZ8mZPmy2f0vIpaz5lzXdZ8122/GBbfrA9P9ieT9nzKT2f0vMpt5CRrN1e2l8o6I2EXmiIXoiIUira8jI1IDfXcstB
8Gy1rJXTEUbe3UfrePn+bE1HsHSEEIOsgTrrlcOU9kS1VqN4lCwFJpNWz1pDSCQD93w+T+dzzjvXLRc2eWFaK1I6x0NWYV0rUibN8UmyZk7Hpn
xKzqeMP1+9c32yB+POD441Chq5VTri7hWnYVEhTua3xfH817jRHI3EPWoSKNW5oKRD09XIHzu9Nw4ZEUaGLgUrG9f+oebY+QL3T0x4VRgqvVS1
n1762lQtkrtG3UR5qyoZvc/k6WDVDoJIE2BdWWA1UoRL0/bLEpQ4Ptdq9dMDaj8TszvHq22RT73Pt8IlknAVei1uMe+OomaF6pyxa09013oEfE
ItjvXCqOtU2F9S8MiZC7cTtlbe+80rtcAfQpaf7FmN0iSSEb4Wtpq3I2oqkcE263x18wKD2HovP1TLmvq9pj6MjIQgD3puI/3yYIZ4CeP6IYl9
kXg67v33dQCiWAHjQ5429lqt7ojcBRBya0UlG3miN4t8JXy+sJ8H86hyf+Rwgjas4W1+rU6q8RisNOpX7g/ac1Jq1SCUuj/vsf3xFc4SUrYcEQ
NbqpDIhAIewD9bAlff35RR036kmxs9B36AtKNmS5U2Mlfg0E2o+66yegVj9ajcdheK96RcZARMTnyWs4I4Q0OTpQovTs34VqwXjN6D2ae1hJTb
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
vJdzleEPR4AYuP5quzLx6wsqmv6eaz3p72Hu8Nnr3HM7Kkt+W9W97b094jxfWzt+W7tHyXlu/S8l3WfJc132U84QEn9nCR01qni1q8Me0yvbmJ
kPWst6e9I1F10nsk0Eh617x3S3v3kvYeyTaS3vkue77Lnu+y57v0fJee7zJuKyIRv1ad3kP5eH5p8fDRJod9vDx/dh4ZY7Lemve2vHfPe3vamz
jtHTIp613z3vkuOd8l57vkfJec7HII+VpIejX3uTRBdW+lrpUJnh1r0rFnHeOy4tEzjizpqlnXmnbtSVfOt5TtidNNcbYrTrcl2bbiLRRaILbZ
18Kez1bltLVmrVbS1nQ2S2ery2zT5UUtcWGzFVA6kyGQdfXazpdduhWMc5F6lgoa6qWY2/Aw3RBNf6SA6SVSOlCdrihZLOo3XQkP4kUlUIq6zc
CHu4wkDMtVZtxZmmxvt4+bzEh4f+Qfuy4trTTWrvU90ctUPyuKnVn5lBOGphI9V/qDyN9B/97tmMjijkOvMkOdZ+OAHS6AVrWsSIe1ibu1tiZK
eA7BlI4xUOlzjIFRkt4t752vT/L1yXggDPIBXu261uSMVMqML+zLE9isd0t7x3UeAwJTd5VbBU9vtRSpJktykGTsUdgzGbvnvT3tPd7GPlcyyo
A+V2I1793S3jXfZc13WVOSapS2Svolh1X3/JI9peCe007PaafntOM57Xi+Ps/XF59DASHMqtJqAWbN4wGSWMW/c/3yYRhCLmkvTX01AJNhhumQ
DDPswmSYwZhJ/8GZWf+XZXK2zKGupdUo8ttmzfxoI80ae/br7OeRceDZmP28ZysK7SIOg7brXFIjMkslzfur/0ezzs2TBtNRiKbspWz4yLDTjK
xERpqba+p7J/91TX1dU791TT0ud7/s8mWXL7u0JIti6slVF/zHtE1eW42MKq0uzt3Q+BEzMds4QH8iMLBugZkRGajqNyvHDH+xhwDs3l0KFFV7
pX9vFZ96gIs56d6ovOVFyoJxs64t7epZ1+GqffbdKkY9OlveuaWdPe3M6eY43x2n2+N8f5xuUPINhgWk3Z1rb6sBRLV3bkfujMt3m4xR0zFaPk
Z+HGEtPcdQSsfQ/JTChkrGsHyM/PDCskrG8HQMy8/U0jO1/EwtP1NLz9TyM7X8TGt6pjU/05qf6fAqh1XRyURXr3KNbFDWuCxiXUuUiJvje4ev
ORnD0zEaZWMMD/RzjGEkJmNYOkbNx2j5GJ6NMbzVzzGGt/o5Rpd0jPxMe36mPT3Tnp9pz8/U0zP1/Ew9P1NPzzS84B3WSxRoldUL3ijSfpKvNv
BjhOEbfw6x+cYfY2wWczKI5oNYPkjLB+n5IJ4OQumhDgd7MshwsCeDWD5IzQdp+SD5wXJ+sJwfLOcHy/nBcn6wnBzs7rz3SIgsbfYGUKPIAMZ1
9d7fe9asZ896Usm6bv77R19N+9a0b8/6cr6vdGOc7ozTrXG6N0n3JukuJF2v5keersHS2SydzdLZ6jLb7AKJpIB1v7k8nPjRELk0T4f98EI2lr
Y47FvqsOeuoLxCW/L3E5Fy1AHhNiNXnGlkTp7DEmq1qLzH209HzkdirMSLrlhWKsGc5Ld8lrR42cki7XJZHxoxc0hbthXjuouSzGmoR3JAYGzw
HfOMcZ9dW9rVs64D4z77Dsn07Gx555Z29rQzL3teMa6CtouYLRg3UoFWs2orxtXIe4zTtAXjJseWb1AGJYrGlfnkHN5ALiYz8UK3eOlITt2nzJ
WjgncyRsvH8GyMUcL7OcYGch9jbJHYjzE0H8PyMVo6Rs/H8HSMLcb7PoblZxogt0cxYeq65jKPl1nay5QP3fIj3d5PWcPntr4m5zXVyDs+vSir
+ZHW/EhreqQ15auaM1ZNCa/lhNdSzmo5Z7WUs1rOWT0VGz2XG90yNuwtZcNAkE82dErZ0NMNer5BH5lpC4R6qevFCJYh+Ie9rfDv2XvAv7S75d
3bS3dPu29egGf3EJFZd3vpPvLERU3uKLu6Iq/a8BWkaVmRFwVVVuj8smKsZFbO9jTwlDp1KFFeAh+ejVTSVk1be9bK6WSczibpbDXt29K+LV1Z
S1fW05X1dDZPZ/N0trgVaqTGRe1WeT5rrmlzHHzWrHlzPiXnU/Iy5QS3JCiRA2/dYdTXXf51l3/d5b++XXrUqo0SSAAq5Xg5CDZTobrVrHikJT
V28Ga/VUZ6thLlzZY3e9rM+YycTyn5lJJPKfmUmk+p+ZSWT2n5lJZPWfMpaz5ly6ds+ZQtn7LnU/Z8Ss+n9HxKz6fcME/W/kZALxT0RkIvNEQv
REQvVEQvZEQvdEQvhEQvlEQvpET2xjEv875QE72QE73QE70QFL1QFL2QFL3QFL0QFb1QFfmbiHiRES90xS90xS90xS90xW+y6U04vdAVv9AVv9
AVv9AVv9AVv9AVv9AV3+jq7XL1qy2+2uKrLb7a4qstvtriXVvUr7b4aouvtvhqi6+2+GqLH7WFTDXLtyitq/J4bVHzW3muvktRYtplL4hs48v/
+ydKkXu1Ws73caPEZIRwqhz1JEfC97hD81bvVaXvZaqvco40ymeyfX6Vtvfl7tSx2TlodNQ6tC6k7tMoPtWX7McDOMbnjoLVWUaAIxPzlQug1m
piXrLe06s6nCBOrMhz7mPVXtCDeKl+uVQkbr32aqzOSZdR+duLWK+sp6P++GD4ZXz4o5Rx3JuWJlT214PjW49nyk1b1AM/s6iOOJ1eqeteh9H3
ZJ7ktWrX1vXfOx31hY4G7OA4fNerCnAZRRh7M5xJX0kLBxWVSuleM5S3szo2y1gq+Mz7b4mi9C5Vk+KiR43yVopTbfci5keRcmxAamc7e1wVQ/
sATKOQeYnC8HV/vZnVQje2BoZqqnUGXXGH12urIkXnuvJxg1ca7UlktzQMpGDoOj/1IdAOzpJbPbhsXLsb9svSSjsZso3kGBRdz6CYcSFhrcf7
1KNthAZXr9KCRW8f2G+CYmN/A/k1iQ96+56u6sV14v82snNAmm/3lQdBqPXI9yA/fXqIo4YD4LnKd0mKwDYXfJBSf0kgrUGgaXsnkIgzcOHnpM
cT2NYJDDrVih37amB+MdmroT4lyvr+FvIJ0qSLzFUmqxflINB/E7m9X7jdvwc+e3wQ3oK99rq14ABswcpc3Nej6KyV7bb+CHNiiZyysBVkltto
EreyPzQ7I5g8XlRvcpW2nlEaHLxUpGWlf48jb80tAtJ+quUL2Wi0lWrODh40FvfWTA/pejBdxRK1uVb+DS3EPTpUlOobKcRrBpyY1xdBrC6gUB
FbhMnUAYKkhER2yisjX9WOPR6Xz7poVlnXAZQO9fGsnFzW2ufNCNOmXHPN2GAllvkoy5QPp6yqMqrAs9T3vnJbgrACTkAJl3Wp+5jQFtEJKKLt
5Y7fvtVNvcaiaRd0b6s+i1JbPK9X5sXo5b0OfeNCXLaSsB4hBXGJ10PPGOvyyP+JmcoWzgL40LrLLAY9nqG0Rjq9/VfRHi9j+hEjOKIiwHFFC+
uMlwhGOwc8sE+FtCd6wCm3AiWUfkWZvgbYqonQMm5f1V6EXcVSn7R1HCe21U1pLgO+6jwgpNbUqdSEHzZwY1A+Bk1xEtO/W3nzoV93roE5hTNg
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
PFiRZhPYCb7iIK0+dPW//x869JKO
""")))
if __name__=='__main__':
    projection(HULL)
    check_edges(ROWS,HULL)
    run(DATA)
