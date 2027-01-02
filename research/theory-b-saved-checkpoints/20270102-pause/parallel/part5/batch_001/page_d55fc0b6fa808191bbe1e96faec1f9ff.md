# B1399｜48 组的盲激活有理复算

承 [分支表 (2568)](https://chatgpt.com/space/page_8d630fdda0c0819193cb5859ae8b5fe3) 与 [解析核对](https://chatgpt.com/space/page_bc5a9b3c94288191ab0d2a6e30e3bd82)。
# 5338　48 个分组的有理复算
下面只用 Python 标准库。分组按 J,I,M,N、是否 K 为另一个非 C 编号，以及 K≠C 时漏 C 的指示作。共有 2·2·2·2·3=48 个正质量组。每条记录在已读列中取得相应块的编号，程序用 view 标出哪些量已知，哪些继续积分。即使在 K=C 分支上看到了最后抽样的原模和，也不用它，因该分量没有参与选择。模和可见时，除所属分段以外的细分不影响本次后验。
需要注意，未完整看到某个模和的参与列时，已见的模分量本身没有改变抽样分布，但可与后续再读到的分量配合。给一个记录补一列后，凡是新凑齐的模和，给定旧分量仍均匀。因为各个抽样使用互异分量，程序从旧组按新 view 重新划分，正好给出新后验的分布。远小于完整独立积字母数的 48 只是这种有权分组数。
全部断言按分数比较。最低余量出现在 A 取 f 后试 C，约 9.81325649·10⁻⁸。浮点数只在打印时使用。这是作者自验，未另请独立审稿。
```python
from fractions import Fraction as F
from collections import defaultdict

q=F(1,4)
p,x,a,t,dx,dy,dz,w1,w2,ux,uy,ix,iy=[
 F(i,10**8) for i in (
 57064321,18164706,42414396,59618381,-19960598,3908269,
 32104916,16104274,48791263,12125879,3811243,-5516200,19485279)]
s=1-p
h=s-q
def coin(u):
    assert 0<u<1
    return ((1,u),(0,1-u))

rows=[]
for j,P in (('f',p),('d',s)):
  for i,I in coin(t):
    r=i-t
    w=(w1 if i else w2)
    z=q+dz*r
    for m,M in coin(a):
      k=m-a
      X=x+r*dx+k*(ux+ix*r)
      Y=q-x+r*dy+k*(uy+iy*r)
      for l,U in coin(z/(p-w)):
        for n,N in coin(w/p if j=='f' else h/s):
          if n:
            for e,E in coin(X/w if j=='f' else Y/h):
              rows.append((j,i,m,l,n,e,'C' if e else 'A',P*I*M*U*N*E))
          else:
            lost=('d' if l else 'A') if j=='f' else 'f'
            rows.append((j,i,m,l,n,None,lost,P*I*M*U*N))
assert len(rows)==48 and sum(r[-1] for r in rows)==1

def view(r,S):
    j,i,m,l,n,e=r[:6]
    return (j if 'B' in S else None, i if 'f' in S else None,
        m if 'd' in S else None, l if set('Cf')<=S else None,
        n if {'B',j}<=S else None, e if set('Bfd')<=S else None)
def blocks(R,S):
    b=defaultdict(list)
    for r in R:
        b[view(r,S)].append(r)
    return list(b.values())
def mass(R):
    return sum(r[-1] for r in R)
def rate(R,o):
    return sum(r[-1] for r in R if r[-2]==o)/mass(R)
def gain(R,S,o,u):
    return sum(mass(T)*(rate(T,o)-rate(R,o))**2 for T in blocks(R,S|{u}))/mass(R)
S=set()
for g in 'ACdB':
    for R in blocks(rows,S):
        for o in set('ACdf')-S:
            assert rate(R,o)==q
    S.add(g)
cost=0
gaps=[]
for pref,o,plan in [('A','A','fCB'),('AC','C','dB'),('ACd','d','B')]:
    S=set(pref)
    part=0
    for g in plan:
        dif=[]
        for R in blocks(rows,S):
            G={i:gain(R,S,o,i) for i in sorted(set('ACdfB')-S)}
            d=G[g]-max(v for i,v in G.items() if i!=g)
            assert d>0
            dif.append(d)
            part+=mass(R)*G[g]
        gaps.extend(dif)
        print(o,g,len(dif),float(min(dif)))
        S.add(g)
    assert part==sum(mass(R)*rate(R,o)**2 for R in blocks(rows,S))-q*q
    print(o,float(part))
    cost+=part
print('total',cost,float(cost))
assert min(gaps)>F(98,10**9)
assert F(11367888673,10**11)<cost<F(11367888674,10**11)
```
