# B2397｜四个有限参数的标准库区间复核程序

承 [(5116)](https://chatgpt.com/space/page_5582409a7f5c81918d2ce6a21896338a)。下面仅用 Python 标准库。所有区间以 10¹²⁵ 为分母，整数平方根向外补一个单位。二分只选择可行 ξ，正确性由二分后对残差的直接检验给出，不依赖试验函数的全局单调性。
# 7725　完整程序与结果
四行按分界幂、倍率、组号、归一比值和相对核对中心的有符号差输出。最后两列的上下端均需乘以 10⁻¹¹。末尾断言直接使用更细的内存区间。实跑结果为
```text
2 2 0 118055555555..118055555556 -1..1
2 1/2 1 111111111111..111111111112 -1..1
3 2 1 108680555555..108680555556 -1..0
3 1/2 2 106249999999..106250000000 -1..0
```
无穷列用第 2 组求界，其余四次分别用前页列出的组。无须计算大规模浮点矩阵。
```python
# Rational intervals with fixed denominator 10**125
from fractions import Fraction as Q
D=10**125
class I:
 def __init__(self,x=0,y=None):
  if y is None:
   z=Q(x)*D
   self.l=z//1;self.u=-((-z)//1)
  else:self.l=x;self.u=y
  assert self.l<=self.u
 def __add__(self,o):
  v=iv(o);return I(self.l+v.l,self.u+v.u)
 __radd__=__add__
 def __neg__(self):return I(-self.u,-self.l)
 def __sub__(self,o):return self+-iv(o)
 def __rsub__(self,o):return iv(o)+-self
 def __mul__(self,o):
  v=iv(o);r=[x*y for x in (self.l,self.u) for y in (v.l,v.u)]
  return I(min(r)//D,-((-max(r))//D))
 __rmul__=__mul__
 def __truediv__(self,o):
  v=iv(o);assert v.l*v.u>0
  return self*I(D*D//v.u,-((-D*D)//v.l))
 def __rtruediv__(self,o):return iv(o)/self
 def __lt__(self,o):return self.u<iv(o).l
 def __gt__(self,o):return iv(o)<self
def iv(x):return x if isinstance(x,I) else I(x)
from math import isqrt
def rt(x):
 x=iv(x);assert x.l>0
 return I(isqrt(x.l*D),isqrt(x.u*D)+1)
def show(x,n=12):
 a=x.l*10**n//D;b=-((-x.u*10**n)//D)
 assert b-a<=2
 return str(a)+'..'+str(b)

d=I('1.25')
a=I('1e-16')
P=10**8
D2=[d*d,I(25)/9,I(289)/64]
def shape(j,z):
 s,f=I(0),I(0)
 if j>=1:s,f=2*z/45,z*z/45
 if j>=2:s,f=s+7*z*z/750,f+7*z*z*z/1125
 x=d-s; y=(1-f)/(D2[j]-d*d+x*x)
 return x,f,2/(1+rt(1-y))
def trial(j,t,z):
 x,f,c=shape(j,z)
 T=z/(2*x);l=1-T*c/2
 A=rt(T*(1-f)-z*z/4)
 W=1-T-t*l*l
 L=P*A/rt(W)
 F=A+P*rt(W)
 return L,l,A,F,1-f-z*x-L+L*l*t*c
def loss(j,N):
 t=I(1)/N if N else I(0)
 # bisection only to find one feasible trial
 lo,hi=10**109,4*10**109
 for _ in range(320):
  mid=(lo+hi)//2;z=I(mid,mid)
  e=trial(j,t,z)[-1]
  if e.l+e.u>0:lo=mid
  else:hi=mid
 L,l,A,F,e=trial(j,t,z)
 assert 0<z<I(1)/8 and 0<L*l<2 and A*P>I('.5')
 eps=I('1e-88')
 assert -eps<e<eps
 for k in range(3):
  x,f,c=shape(k,z)
  assert 1-f-z*x-L+L*l*t*c<eps
 J=1-t-F*F/(P*P+1)
 err=2*(2*eps+45*t*t)
 upper=I(4)/((N-4)*(N-1)) if N else I(0)
 return J+I(-err.u,upper.u)
J0=loss(2,0)
for p,k,j,r in [(2,2,0,Q(85,72)),(2,Q(1,2),1,Q(10,9)),
                (3,2,1,Q(313,288)),(3,Q(1,2),2,Q(17,16))]:
 N=int(10**(16*p)/Q(k));t=I(1)/N
 C=(J0-loss(j,N))/(a*t)
 print(p,k,j,show(C,11),show(C-r,11))
 assert I('-1e-12')<C-r<I('1e-12')
```
