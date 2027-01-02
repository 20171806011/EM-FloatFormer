# B3160｜三倍范围的最大坐标不等式与平方积分证明

续 [(6453)](https://chatgpt.com/space/page_985536c0e274819197be5a8d08c506c8)。n 是坐标上的正概率向量。写 ⟨u,v⟩=Σnⱼuⱼvⱼ，s(x)=Σnⱼ(xⱼ)₊。以下取值 x 均满足 Σnⱼxⱼ=0。s(x) 是加权绝对值之和的一半。
# 9196　定理 3160 · 三倍范围上的独立向量不等式
设随机向量 X 的正部均值 s(X) 的所有非零取值，最大者不超过最小者的三倍。允许另有零向量。对独立同分布 X,X′，
```math
\mathbb E\max_j(X_j+X'_j)
        \ge 2\mathbb E s(X).
\tag{6457}
```
证明先作点态估计。给 x,y，记 s=s(x)，t=s(y)，d=|s−t|，M=maxⱼ(xⱼ+yⱼ)，u=x₊，v=y₊。因为 s≤Eₙ(x+y)₊+t≤M+t，及对称式，故 M≥d。若 s,t>0 且 s+t≥2d，则
```math
M(s+t)\ge d^2+4\langle u,v\rangle .
\tag{6458}
```
逐坐标截断 U=min(u,M)，V=min(v,M)。有 UV=uv 且 U+V≤M，因为两者都正时原和至多 M。置 e=Eₙ(u−U)，f=Eₙ(v−V)，Z=e+f，则 Z≥s+t−M。由平方的 Jensen 不等式，
```math
\begin{split}
 M(s+t)-4\langle u,v\rangle
 &\ge M Z+\mathbb E_n(U-V)^2\\
 &\ge M Z+(d-Z)_+^2 .
 \end{split}
\tag{6459}
```
Z≥d 时第一项已够，Z≤d 时右端减 d² 等于 Z(M+Z−2d)，因 M+Z≥s+t≥2d 非负。即得 (6458)。s,t 之一为零时 (6458) 由 M≥d 直接成立。
# 9197　积分核使逐对余项的均值非负
当 s+t>0 时，(6458) 等价于
```math
M\ge s+t+
 \frac{4\langle u-s{\bf1},v-t{\bf1}\rangle}{s+t}.
\tag{6460}
```
s=t=0 时余项定为零。对 X,X′ 独立取平均，余项恰为
```math
4\int_0^\infty\left\|
       \mathbb E[(X_+-s(X){\bf1})e^{-z s(X)}]\right\|_{L^2(n)}^2 dz
 \ge0
\tag{6461}
```
由正分母的倒数表示及独立性，有限支撑可逐项积分，零向量没有贡献。于是 (6457) 成立。此处三倍条件只保障逐对 (6458)，没有把它当作原 (6453) 的必要条件。
