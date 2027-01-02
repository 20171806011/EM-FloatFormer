# B1600｜三角权积分有理证书与前 413 个整数分界

承 [(3200)–(3204)](https://chatgpt.com/space/page_e213aee61dd08191ad14f5ae2ef2bdbb)。复算为作者自测，所有证明断言使用整数或有理数。
# 5891　积分证书及整数阈值
下方 Y 数组给第 5890 节的 fⱼ。令 N=128。把 gⱼ 在 [j/N,(j+1)/N] 的弦线乘 2t 积分恰为
```math
\frac{(3j+1)g_j(j/N)+(3j+2)g_j((j+1)/N)}{3N^2}.
```
函数 core 在 [1,2] 把 atanh 前 38 项以分母 10²⁶ 向下计算。对变量 w∈[0,1/3]，精确多项式导数≤2/(1−w²)≤9/4；换成向下格点的损失≤3 个末位。每层递推的两次下取整经 w²≤1/9 折算合计≤3 个末位。几何尾小于一个末位。故二进归一至多 40 次后 10000 末位的余量足够，Phi_hi 的 50000 末位也足够。J 的偶次 22 阶和向上计作上界，理由同 [第 5886 节](https://chatgpt.com/space/page_a0b9517e70088191ba9478a81df07169)。K 取向上以得 gⱼ 下界。结果中每行三个整数依次为 q、⌊M(q)⌋ 的下界与上界。范围指均匀二元、(3175) 的 m≥q 普遍保证。m 更小按 [(3179)](https://chatgpt.com/space/page_75a80c420e8c8191aeda37c35a0faf49) 另判。
前 413 个整数均由同一证明判定，不涉及 413 轮联合表搜索。第 28 个为 467。第 72 个为 1187，若把第 5880 节的端点上界直接取整当答案，会得到 1188。第 414 个是本窄界首次仍跨整数的位置。
```text
integral above 63264629031325865587843/102400000000000000000000
1 24 24
2 40 40
3 57 57
4 73 73
5 90 90
10 172 172
28 467 467
41 680 680
72 1187 1187
100 1646 1646
128 2105 2105
200 3285 3285
400 6562 6562
413 6775 6775
first unsettled [414, 471, 743, 800, 857, 914, 971, 1028, 1129, 1186, 1243, 1300]
```
```python
from fractions import Fraction as F
Y=[7,7,8,8,8,9,9,10,11,11,12,12,13,14,15,15,16,17,18,19,20,21,22,24,25,26,28,29,31,33,34,36,38,40,42,44,47,49,52,55,57,60,64,67,70,74,78,82,86,91,96,101,106,112,117,124,130,137,144,152,160,168,177,187,197,207,218,230,243,256,270,285,301,317,335,354,374,395,418,442,468,496,525,557,590,626,665,706,750,798,849,904,964,1027,1096,1171,1251,1338,1432,1534,1645,1765,1895,2036,2190,2357,2538,2735,2950,3183,3436,3712,4012,4338,4692,5077,5495,5947,6439,6971,7547,8169,8843,9569,10353,11198,12108,13086]
assert len(Y)==128 and min(Y)>0 and max(Y)<=14000
D=10**26
def ceildiv(p,q):return -(-p//q)
def core(p,q):
    # D times log(p/q) from below, 1<=p/q<=2
    assert q<=p<=2*q
    w=D*(p-q)//(p+q)
    r=0
    for i in range(37,-1,-1):
        r=(2*w)//(2*i+1)+r*w*w//D**2
    return r
h=core(2,1)
def nlog(p,q):
    # D times log(q/p), outward
    k=q.bit_length()-p.bit_length()
    if p<<k>q:k-=1
    assert 0<=k<=40
    r=k*h+core(q,p<<k)
    return r,r+10000
def Phi_hi(e):
    # Upper bound F(1-e), with parameter e/D.
    l,u=nlog(e,2*D)
    m,n=nlog(2*D-e,2*D)
    return h+10000-(e*l+(2*D-e)*m)//(2*D)
A=610276*D//10**7
K=ceildiv(D**3,2*h*h)
assert D*1040684490//10**9<K<D*1040684491//10**9
X=750*D//10**9
def G(j,y):
    f=y*D//10**9
    u=X+f-X*f//D
    z=nlog(u,D)[1]
    assert Phi_hi(X)-50000>693*D//1000 and Phi_hi(f)-50000>693*D//1000
    a=A*j//128
    assert a*128==A*j and X*f%D==0 and a*z<D*D
    r=D
    for n in range(22,0,-1):
        p=a*z*r
        q=(n+1)*D**2
        r=D-(p//q if n%2 else ceildiv(p,q))
    J=ceildiv(z*r,D)
    P=D-ceildiv(u*(D+J),D)
    assert P>0
    return 10**6*(P*D*D//(2*Phi_hi(X)*Phi_hi(f))-K)
R=sum((3*j+1)*G(j,y)+(3*j+2)*G(j+1,y) for j,y in enumerate(Y))
R=F(R,3*128**2*D)
print("integral above",R)
assert R>F(6178,10000)
hi=F(105,100)
a=F(62,1000)
assert hi*2*F(693,1000)**2>1
assert nlog(15,10**6)[1]<F(112,10)*D
assert hi*15*a*F(112,10)**2/2<62
assert hi*15*a**2*F(112,10)**3/3<30
assert R-F(92,4*72*73)>F(61,100)
assert R-F(92,4*128*129)>F(616,1000)

# Enclose M(q). K-1 in (a0L,a0U).
def floors(q):
    a0L=F(40684490,10**9)
    a0U=F(40684491,10**9)
    k=0 if q<72 else (610 if q<128 else 616)
    return tuple(F(2*q+1,3)//a for a in (a0U+F(650,10**9),a0L+F(k,10**9)))
for q in [1,2,3,4,5,10,28,41,72,100,128,200,400,413]:
    print(q,*floors(q))
diff=[q for q in range(1,2001) if len(set(floors(q)))>1]
assert diff[0]==414
print("first unsettled",diff[:12])
```
