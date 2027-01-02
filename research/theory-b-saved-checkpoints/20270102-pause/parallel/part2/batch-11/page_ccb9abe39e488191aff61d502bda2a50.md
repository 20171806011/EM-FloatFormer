# B3638｜保留试读后验的线性变化，得到两分支共用的有界检验量

承 [(7645)–(7648)](https://chatgpt.com/space/page_ab0cd7df01d08191b7092b45c5e3d76f)。令 Z_i 含基础字母与全部标签，Y_{Ai}=(Z_A,Z_i)，i=B,C。记
```math
b_i(P;J)=E_P{\bf1}_J\log\frac{P(T|Y_{Ai})}{Q(T|Y_{Ai})},
 \qquad L_i^t=\log\frac{Q_t(T|Y_{Ai})}{Q(T|Y_{Ai})},
```
其中 J 只需依赖 Z_A。v 有界给 ‖L_i^t‖∞≤Ct。由后验相对熵分解
```math
b_i(P;J)=b_i(Q_t;J)+(E_P-E_{Q_t}){\bf1}_J L_i^t+e_i,
                   \qquad 0\le e_i\le\kappa .
\tag{7649}
```
事实上 e_i 是 P 的后验相对 Q_t 后验的 KL 按 P 在 J 上积分，不超过全部记录和目标的联合 KL。这个恒等式把二阶量的线性误差保留在内。
# 10135　普通分支必须由换路事件补回
在 Eᶜ 上实际选 B，故 (7593) 给
```math
0\ge (E_P-E_Q){\bf1}_{E^c} F+
                b_C(P;E^c)-b_B(P;E^c).
```
这里 F 用 [(7643)](https://chatgpt.com/space/page_9ba13dd428508191b180718b706c98b9)，其条件 Q 均值给定 Z_A 为零。全体上的线性积分由各单列不变为零。E 上的线性积分又可把 F 换成 F₀，因 (T,Z_A) 不变，并可把 Q 换成 Q_t，因 E[vF₀|Z_A]=0。由 (7644) 和一致有界泰勒展开，
```math
b_C(Q_t;E^c)-b_B(Q_t;E^c)
          =(1-u)t^2q+O(t^3).
```
为核对二阶系数，可将每次试读的后验 KL 写成 (T,Y_{Ai}) 联合 KL 减 Y_{Ai} 边缘 KL，在 Eᶜ 限制积分，两个密度分别为 1+tE[v|T,Y_{Ai}] 和 1+tE[v|Y_{Ai}]。一次项相消，平方差即 (7644)。所以令
```math
X={\bf1}_E F_0-{\bf1}_{E^c}(L_C^t-L_B^t)
```
便有
```math
(E_P-E_{Q_t})X\ge t^2q-O(t^{5/2}).
\tag{7650}
```
上式只用了 (7648) 和 (7649)。在普通分支把 L 的差留在 X 内，可以避免把 t√κ 单独估计所造成的下一阶损失。
