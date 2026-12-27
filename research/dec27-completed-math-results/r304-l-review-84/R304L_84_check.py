#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""R304-L 第84号独立复核。只以有理数作断言，显示值才转浮点。
运行 python3 R304L_84_check.py 即可，无外部包、输入数据或网络读取。
"""
from fractions import Fraction as F
from math import comb
from time import process_time, perf_counter
import resource
import platform

cpu0, wall0 = process_time(), perf_counter()

def check(test, msg):
    if not test:
        raise ArithmeticError(msg)

def logcore(x):
    # 1 <= x <= 2。保留 j=0...23，几何级数上界控制余项。
    check(1 <= x <= 2, '对数自变量')
    z = (x-1)/(x+1)
    n = 24
    lo = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return lo, lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))

ell = logcore(F(2))

def neglog(x):
    m = 0
    while x < 1:
        x *= 2
        m += 1
    lo, hi = logcore(x)
    return m*ell[0]-hi, m*ell[1]-lo

def h(x):
    l, u = neglog(x)
    v, w = neglog(1-x)
    return (x*l+(1-x)*v)/ell[1], (x*u+(1-x)*w)/ell[0]

d0, d1 = F('0.1100278644383'), F('0.1100278644384')
b0, b1 = F('0.06237927333'), F('0.06237927334')
check(h(d0)[1] < F(1,2) < h(d1)[0], 'd 包围')
check(h(b0)[1]+h(b0+d1)[1] < 1 < h(b1)[0]+h(b1+d0)[0], 'b 包围')
a0, a1 = b0+d0, b1+d1
c0, c1 = 1-2*b1, 1-2*b0
m0, m1 = 1-b1, 1-b0
t0, t1 = d0/c1, d1/c0
v0, v1 = a0*(1-a0), a1*(1-a1)
T0, T1 = t0*(1-t0), t1*(1-t1)
r0, r1 = c0*c0*T0/v1, c1*c1*T1/v0
check(0 < r0 < r1 < 1 and 0 < t0 < t1 < a0 < a1 < F(1,2), '参数次序')
print('熵根包围通过。以下小数只供阅读。')
for tag,x,y in [('d',d0,d1),('b',b0,b1),('a',a0,a1),('t',t0,t1),
                ('r',r0,r1),('局部误差',2*b0*(1-a1),2*b1*(1-a0)),
                ('固定正读数间隙',b0*(1-2*a1),b1*(1-2*a0))]:
    print(f'{tag}   {float(x):.12f} 至 {float(y):.12f}')

# 以下只处理不高于四次的多项式。系数从常数项起顺排。
def plus(*qs):
    return [sum(q[i] for q in qs if i<len(q)) for i in range(max(map(len,qs)))]

def scale(a,p):
    return [a*x for x in p]

def mul(p,q):
    ans = [F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            ans[i+j] += x*y
    return ans

def bern(p, l, u):
    # 先令 x=l+(u-l)y，再把 y 的幂转换为 [0,1] 上的伯恩斯坦基。
    n = len(p)-1
    mono = [sum(p[i]*comb(i,j)*l**(i-j)*(u-l)**j for i in range(j,n+1))
            for j in range(n+1)]
    return [sum(mono[j]*F(comb(i,j),comb(n,j)) for j in range(i+1))
            for i in range(n+1)]

xmin, xmax = F('0.079'), F('0.173')
check(xmin < 2*t0-a1 and a1 < xmax, '概率区间包含')
Dmax = F('0.41')
slope = m0/2-t1
beta = m0*(t0-a1/2)
alpha = m0*(1-a1)/2-b1*t1
check(min(slope,alpha,beta)>0,'正系数')
N = [beta,slope]
V = [0,1,-1]
W = plus(scale(1/(r1*T1*(1-r0)),mul(N,N)),scale(-r1/(1-r1),V))
L = plus(W,[0,-Dmax*(1-2*a0),-1])
K = plus(mul(L,L),scale(-2,mul([0,0,1],plus(V,scale(-1,W)))))
# 固定分段，仅为连续不等式的证书，不取样检验。
cuts = list(map(F,['0.079','0.096','0.105','0.115','0.133','0.173']))
for tag,poly in [('二次式',L),('四次式',K)]:
    coeffs = [v for l,u in zip(cuts,cuts[1:]) for v in bern(poly,l,u)]
    check(min(coeffs)>0, tag)
    print(f'{tag}的 {len(coeffs)} 个伯恩斯坦系数均正，最小值约 {float(min(coeffs)):.9g}')

split = F('0.082')
Rmax = 1-Dmax
for upper, A in [(split,F('0.314')),(t1,F('0.322'))]:
    def margin(z):
        return 4*A*(alpha+(A-m1)*z)-m1*m1*r1*(1-t0-z)
    mm = min(margin(0),margin(upper))
    check(mm>0,'加入项')
    print(f'加入项，系数 {float(A):.3f}，线性余量至少约 {float(mm):.9g}')
u = beta/t1
small = max(m1*m1*r1/(4*u),
            (m1-u)*Rmax+m1*m1*r1*(1-Rmax)/(4*u))
check(small < F('0.561'),'小偏移删去项')
print(f'小偏移删去项上包络约 {float(small):.9g}')
# 大偏移。在 z=sqrt(t/e-1) 中取有理上界。开方比较由平方完成。
Zmax, Amax = F('0.731'), F('0.361')
check(Zmax*Zmax >= t1/split-1 and 4*Amax*Amax >= m1*m1*r1,'根式上界')
check(m1-u*(1+Zmax*Zmax)>0 and Amax>=2*Rmax*u*Zmax,'正性和单调')
big = Rmax*(m1-u*(1+Zmax*Zmax))+Amax*Zmax
check(big < F('0.552'),'大偏移删去项')
print(f'大偏移删去项上包络约 {float(big):.9g}')
check(max(F('0.314')+F('0.561'),F('0.322')+F('0.552')) < c0,'两段合计')
print('主比较式的常数全部通过。')

# 一般增长读数下的解析常数。根式两端用平方作有理数判定。
H0, H1 = m0-2*t1, m1-2*t0
q0, q1 = F('0.089786080'), F('0.089786081')
check(H0>0 and m1*m1*q0*q0+H1*m1*q0 < r0*T0,'增长界根式下端')
check(m0*m0*q1*q1+H0*m0*q1 > r1*T1,'增长界根式上端')
g0, g1 = c0*(t0-q1), c1*(t1-q0)
check(g0>F('0.03144336'),'增长界取整')
print(f'一般增长读数的间隙下界常数约 {float(g0):.11f} 至 {float(g1):.11f}')

# 在最小的单地址上检验二次矩的有符号恒等式，保留系数恒等。
# 二元中心 x 对应取一概率 p。四个位置按 00,01,10,11 排列。
for p in (b0,m1):
    nu = p*(1-p)
    vec0 = (1-nu,nu,nu,-nu)
    vec1 = (-nu,nu,nu,1-nu)
    mix = tuple((1-p)*u+p*v for u,v in zip(vec0,vec1))
    check(mix==((1-p)**2,nu,nu,p*p),'条件独立的双份样本')
    check(all(sum(map(abs,vec))==1+2*nu for vec in (vec0,vec1)),'符号范数')
print('单地址的双份样本恒等式和绝对值和检查通过。')
print('运行环境',platform.python_implementation(),platform.python_version(),platform.machine())
print(f'本次脚本耗时 {perf_counter()-wall0:.6f} 秒，处理器用时 {process_time()-cpu0:.6f} 秒，'
      f'进程峰值常驻内存 {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB。')

