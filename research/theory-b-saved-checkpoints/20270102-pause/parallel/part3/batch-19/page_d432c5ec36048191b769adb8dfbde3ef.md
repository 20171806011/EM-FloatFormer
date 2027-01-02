# B2793｜四分之一先验两种重复方向与有向比的整数证书

复算 [(5735)](https://chatgpt.com/space/page_5705b3ef43e88191a8d4bf8afe4997de) 与 [方向公式](https://chatgpt.com/space/page_e6619fedb7dc8191a219b8278aef33b4)。接 [整数区间前缀](https://chatgpt.com/space/page_284986d828e0819192abc0b75930779f)，输出整数端点乘 10⁻¹⁶。人工表验证两种重复方向与 KL 比，未将具体 b 认证为存在性定理给出的统一半径以内。
# 8469　先验四分之一，行比帽三
取 p=1/4，L=3，l=1/10，u=1/2，w=499/1000。W 与 B 的支撑分别为 [l,w]、[v,u]，各按原先验配平。v 是使 B 同根的唯一解，在 (1/10,1/5) 由二分得到。严格单调由二元熵的严格凹性。一般 [x,y] 型列报高字母的两行概率分别为 ry/p、r(1−y)/(1−p)，r=(p−x)/(y−x)。给定目标独立生成 B,W,W。
v 约为 0.1004328042600666。g* 约为 0.0992280935391737，g 约为 0.0988829204126369。固定对价值 P 约为 0.1780588312756224。重复 B 的正差 D_l 约为 0.0000127579894452，重复 W 的正差 D_u 约为 0.0000308887492949。因此在所给 B,W,W 表上，真实最差比在 [0.9998265551246270,0.9998265551246271]。程序还用两个固定读序核对 P。c_u−c_l 约为 0.0528973539673118，有限 b 的 (D_u−D_l)/b 约为 0.0525265684254369。
```python
p,l,u,w=map(I,("1/4","1/10","1/2","499/1000"))
def h(x): return -x*lg(x)-(1-x)*lg(1-x)
def core(x,y):
 r=(p-x)/(y-x)
 return h(p)-r*h(y)-(1-r)*h(x)
def cond(x,y,s):
 r=(p-x)/(y-x)
 a=r*y/p; b=r*(1-y)/(1-p)
 return h(s*a+(1-s)*b)-s*h(a)-(1-s)*h(b)
g=core(l,w);g0=core(l,u); b0=g0-g
a=Q(1,10);z=Q(1,5)
assert core(I(a),u)>g>core(I(z),u)
for i in range(140):
 t=(a+z)/2
 R=core(I(t),u)
 if R>g:a=t
 else:
  assert R<g
  z=t
v=I(I(a).l,I(z).u)
def fw(x):return cond(l,w,x)
def fb(x):return cond(v,u,x)
dw=(p-l)/(w-l); dv=(u-p)/(u-v)
P=g+dv*fw(v)+(1-dv)*fw(u)
P2=g+dw*fb(w)+(1-dw)*fb(l)
assert not (P<P2 or P2<P)
Dl=dv*(fb(v)-fw(v));Du=dw*(fw(w)-fb(w))
assert Du>Dl>0
def kl(s,t):return s*lg(s/t)+(1-s)*lg((1-s)/(1-t))
def f(s):return (1+2*s)/4
dc=kl(f(l),f(u))/kl(l,u)-kl(f(u),f(l))/kl(u,l)
assert dc>0
for x in (v,g0,g,b0,P,Dl,Du,P/(P+Du),dc,(Du-Dl)/b0):
 print(show(x,16))
```
