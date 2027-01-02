# B3145｜固定二元首列对异质普通列的精确份额规划

接 [第 9166 节](https://chatgpt.com/space/page_4d2771b34dd48191a7e5269eaae2d1e1)。本页和随后几页限二元目标，p=P(T=1)≤1/2，q=1−p。指定首列 X，基础字母质量 μₓ，后验 Qₓ。其余各列 i 的行比上限为 1+sᵢ。sᵢ=0 时该列可以直接略去，若全部 sᵢ=0 则问题自动成立。
# 9167　定理 3145 · 允许按首字母自适应分配的充要条件
定义
```math
v_i=\frac{1+p s_i}{2+s_i},\quad
 \gamma_i=\frac{v_i}{1-v_i}=\frac{1+p s_i}{1+q s_i},\quad
 D_i=\frac{q s_i}{1+q s_i},\qquad
 F_i(z)=\min\{z,\gamma_i(1-z)\}.
\tag{6413}
```
对所有允许的普通列行，一律能使 Γ_X=0，当且仅当有
```math
b_{xi}\ge0,\qquad\sum_i b_{xi}=\mu_x,\qquad
          \sum_x b_{xi}F_i(Q_x)\ge p D_i\quad(\forall i).
\tag{6414}
```
也等价于对所有非负权重 λᵢ 有
```math
\sum_x\mu_x\max_i\{\lambda_i F_i(Q_x)\}
                         \ge p\sum_i\lambda_i D_i .
\tag{6415}
```
证明。由 [第 8756 节](https://chatgpt.com/space/page_b0531c24c0d08191a8da36b766fa7821) 和 [普通列随机后处理](https://chatgpt.com/space/page_80750c9e2a4c8191b84b04184320d610)，对每列同时给定帽时只需检验各自的二元随机响应。该列正字母概率为 vᵢ，所需正交质量偏差为 pq sᵢ/(2+sᵢ)。在 (x,i) 分支，给定后验 Qₓ 和正字母概率 vᵢ，最大正交偏差是 min(Qₓ,vᵢ)−Qₓvᵢ=(1−vᵢ)Fᵢ(Qₓ)。和独立分配插值能达到零至这个值之间的任意数。逐列相加并除以 1−vᵢ，便得 (6414)。
在全部 b 下相应的各列左端向量连同其逐坐标下方形成凸闭集，非负方向的支撑函数正是 (6415) 左侧，其他方向无有限上界。分离定理给出等价性。整个判据只用单列信息与分配概率。
