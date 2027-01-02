# B794｜最小行比帽与三次修正的有理区间复算

接 [六列有理反例](https://chatgpt.com/space/page_7f84cf92ad348191a3db63cc02a65c3e)、[越帽额外项 (838)–(839)](https://chatgpt.com/space/page_b96cb95d977c819187fd941e3adc4c3f) 和 [完整行比门槛 (841)](https://chatgpt.com/space/page_913831b2cecc8191adb318cc34b037ad)。本篇给常数的严格区间，全部输入只含有理数。
# 3759　同一个先验下的门槛与严格改进系数
仍取 p=(1/5,1/3,7/15)，L=11484/7409，k=4，n=6。以 (335) 的符号判据在两个有理端点取值，可得
```math
x_0\in(0.60690267439242,0.60690267439243),\qquad
 L_*\in(6.175597083540,6.175597083541).
```
此前 (820) 给出的充分值为 16。此例给定的 L 小于 L_*，故适用严格截断区的 (838)。这里 X=2871/10280，V=1/4，t_*=1/3。U≈1.0807870548329867，U′≈0.825722762259248。对处在 t_* 的边界，额外系数为
```math
{\cal D}(1/3)\in(0.0000007959220416,0.0000007959220417).
```
对真实最坏比，式 (839) 中的下降系数为
```math
{\cal D}(1/3)/2\in(0.0000003979610208,0.0000003979610209).
```
这里下降系数乘 K^{3/2}，K↓0 之前已经令 g↓0。第 3737 节的 K 及 t 是另一组固定参数，那里的严格差额直接由构造求出，无需将本篇渐近式外推。
# 3760　有理断言
对数先用整次幂化到 [1,2]，再用 [第 3713 节](https://chatgpt.com/space/page_f51d895590b0819199f9e82240581350) 的绝对余项。平方根向外舍入。前八行整数按 10¹⁶ 放大，sign 只为显示，符号断言均在有理端点完成。Lstar 一行按 10¹² 放大。
```python
from fractions import Fraction as Q
from math import prod
def C(x):return Q(x),Q(x)
def add(*x):return tuple(map(sum,zip(*x)))
def mul(x,y):
 r=[a*b for a in x for b in y]; return min(r),max(r)
def times(a,b):return mul(C(a),b)
def inv(x):
 assert x[0]>0
 return 1/x[1],1/x[0]
def div(x,y):return mul(x,inv(y))
def lg(q):
 assert q>0
 z=(q-1)/(q+1); N=32
 v=sum(2*z**(2*i+1)/(2*i+1) for i in range(N))
 err=2*abs(z)**(2*N+1)/((2*N+1)*(1-z*z))
 return v-err,v+err
def log(q):
 a=0
 while q>2:q/=2;a+=1
 while q<1:q*=2;a-=1
 return add(lg(q),times(a,lg(Q(2))))
from math import isqrt
def sq(a):return mul(a,a)
def rt(a):
 M=10**48
 assert a[0]>0
 def lo(x):return isqrt(x.numerator*M*M//x.denominator)
 return Q(lo(a[0]),M),Q(1+lo(a[1]),M)
u=Q(1,5);L=Q(11484,7409);X=u*L/(1-u+u*L)
P=X*(1-X);V=Q(1,4);t=Q(1,3);N=4
q=log(L)
d=add(times(X,log(X/u)),times(1-X,log((1-X)/(1-u))))
J0=times(P,div(sq(q),d))
U=times(Q(1,2),add(J0,d))
S=add(C(2),times(1-2*X,q),times(-1,J0),d)
Up=times(Q(1,2),div(mul(q,S),d))
H=add(C(1/P),sq(div(q,d)))
Gamma=times(V*V,div(mul(d,sq(Up)),H))
gain=times(N*t*V,U)
D=times(N*t/(2*(N+1)),div(Gamma,mul(gain,rt(gain))))
coef=times(Q(1,2),D)
h=times(V/(N+1),div(mul(d,Up),H))
assert X==Q(2871,10280) and S[0]>0 and coef[0]>0
for name,a in [('d',d),('U',U),('Uprime',Up),('H',H),('Gamma',Gamma),
 ('h/z2',h),('D',D),('extra',coef)]:
 m=10**16
 b=a[0]*m//1;c=-((-a[1]*m)//1)
 assert c-b<=1
 print(name,b,c)
def score(x):
 d=add(times(x,log(x/u)),times(1-x,log((1-x)/(1-u))))
 q=log(x*(1-u)/((1-x)*u))
 return add(C(2),times(1-2*x,q),d,times(-1,div(times(x*(1-x),sq(q)),d)))
x=Q(60690267439242,10**14); y=x+Q(1,10**14)
print('sign',float(score(x)[0]),float(score(y)[1]))
assert score(x)[0]>0>score(y)[1]
print('Lstar',int(x*(1-u)/((1-x)*u)*10**12),int(y*(1-u)/((1-y)*u)*10**12)+1)
```
