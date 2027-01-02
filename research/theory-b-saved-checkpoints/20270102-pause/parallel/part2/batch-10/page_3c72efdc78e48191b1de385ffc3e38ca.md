# B3712｜给定总相关比例的整条前沿也有一致一次展开

回到 [(7555)](https://chatgpt.com/space/page_6647c05b19148191ab4e06706c9c79fe) 的两读归一边界 F^*(s)，即在 L>0、δ/L≤s 下 u/L 的共同下确界。令 𝓕 为 [(7750)–(7751)](https://chatgpt.com/space/page_d8050229b6f8819181e0a9ed7564de1e) 的极限函数。取 a=a(s) 为 d(a)=K(a)+(1−a)K′(a)=s 在 0<s<1 的唯一解。
# 10260　定理 3712 · 不取凸包的实际预算
定义
```math
B_F(s,\rho)=\frac{B(a(s),\rho)}{1-a(s)}
       \quad(0<s<1),\qquad B_F(0,\rho)=B_F(s,\rho)=0\quad(s\ge1).
\tag{7831}
```
其中 B 见 [(7770)](https://chatgpt.com/space/page_33c31cd5f6608191860813be559e5aef) 及 [(7771)](https://chatgpt.com/space/page_978df1f4bd308191bc0131820d2c157f)，r=min ρ。则
```math
\boxed{\displaystyle F^*_{\rho,1+h,n}(s)=
     \mathcal F(s)-h B_F(s,\rho)+o(h).}
\tag{7832}
```
误差对所有正先验、目标数、列数 n≥3、实数 s≥0 一致。特别地，四种规则均可按给定预算逼近，a(s)≤a₀ 时第一阶系数只用最小原子，分界以上须用订正后的总变差公式。对 0<s<1 另有
```math
0\le\mathcal F(s)-F^*(s)\le C a(s)(1-a(s)) h.
\tag{7833}
```
# 10261　支持线给出一侧和所有端点
依 [定理 3682](https://chatgpt.com/space/page_d8050229b6f8819181e0a9ed7564de1e) 已有 F^*≤𝓕。任一预算内的表都满足 u/L≥(C^*_a−as)/(1−a)，取 a=a(s)，用 [(7827)](https://chatgpt.com/space/page_c76e83af32cc8191addf03be5d8fb4be) 得 (7833)。B_F 在两个端点都连续趋零，故 s→0 或一时已证，s=0 与 s≥1 两侧恰相等。其余序列可取 a→a′∈(0,1)、r→r′，由 [(7768)](https://chatgpt.com/space/page_33c31cd5f6608191860813be559e5aef) 得所需下界。
反向还要避免某张联合表恰在预算右侧。以下只连续地扰动第一侧列在两个首字母时的幅度，保持其单列行不变，并按上文方案重新配第二列的总权。
