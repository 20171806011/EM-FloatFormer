# B2769｜四原子容量端点的整条价格曲线与最坏比跳变

求 [(5708)](https://chatgpt.com/space/page_b4060ce814088191b6eb9c2a2a23b6d7) 的全部价格。令
```math
J(t)=\tfrac12[(1+t)\log(1+t)+(1-t)\log(1-t)],\quad c=J(1/9).
```
# 8420　定理 2769 · 三列达到全部价格，最坏比严格跳变
若 τ≠0，所有表均有 O=G=2g−c。若 τ=0 且 λ≥0，
```math
\begin{split}
 S_n(\lambda)&=2g(1-\lambda)+c
     \begin{cases}
        \lambda^2/4,&0\le\lambda\le2,\\
        \lambda-1,&\lambda\ge2,
     \end{cases}\\
 \max(O-G)&=c/4,\qquad
 \min G/O=\frac{1+\sqrt{1-c/(2g)}}2 .
 \end{split}                                                       \tag{5710}
```
证明。τ≠0 时每列同型，读到任何符号，下一符号相对等权的偏移幅度为 (2/3−1/3)²=1/9，故下一步损失 c。τ=0 时不同划分对应独立均匀二元量，同划分才损失 c。写第 i 列的选划分概率为 wᵢ，给定第一列的划分 D 和符号后，列 j 的收益恰为 g−cwⱼ(D)。故
```math
V_i=2g-c\sum_D w_i(D)\min_{j\ne i}w_j(D).
```
# 8421　逐划分上界与同表达到
取不同起步 A,X。固定一划分，记 A,X 概率为 u,v，其余列概率最小值为 z。对 V_X−λV_A 超过 2g(1−λ) 的部分，除以 c 后该项为
```math
\lambda u\min(v,z)-v\min(u,z)
 \le v[\lambda u-\min(u,v)]_+.
```
若 v>0，利用 min(u,z)≥min(u,v)min(v,z)/v。若 v=0 两边为零。固定所有 v，右端关于 u 是三个仿射函数的最大值，故求和后在 A 的概率单纯形上为凸函数。上界只需取 A 为纯划分，此时仅该坐标可能有贡献，为 v(λ−v)₊。对 0≤v≤1 最大化即为 (5710) 的分段系数。相同起步时直接由 2g−c≤V_A≤2g 得同样上界。
取 A 只选第一种划分，所有别列均以 s=min{λ/2,1} 选第一种、1−s 选第二种。则 V_A=2g−cs，V_X=2g−cs²，逐项取等。由真实贪心的根并列，任意 n≥3 皆达到。按第 8403 节取 λ=1 和正零点即得余式，0<c<g。
