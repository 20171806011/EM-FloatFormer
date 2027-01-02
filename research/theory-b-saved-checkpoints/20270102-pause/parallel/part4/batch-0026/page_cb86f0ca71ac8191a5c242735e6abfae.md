# B2136｜外列的选择收益和剩余费用共同受限

续 [(4677)](https://chatgpt.com/space/page_da6d5ae7c1bc8191bc04a360d8072840)。令预算 D′ 属于 [𝒟,D₀)。对任一费用≤D′ 的有限模型，记 λ 为 (4675) 的截断价格坐标，Z★=Z★(λ)。在本组，O 常数均对相应区间内的 D′ 一致。
# 7256　余费与外列形状不能同时最大
(4677) 和 Q≥−1/B 首先给
```math
\mathcal D\ge D_0-\frac{H^2\epsilon^2}{2v}\{1/B+O(\epsilon)\}.
```
记 f(Z)=Z²/2−(2−Z/2)²/(4B)。在 Z≥0 上 f′(Z)=(1−1/(8B))Z+1/(2B)>0，且 Q(X,Z)≥f(Z) 对任意实 X 成立。(4677) 还给
```math
\frac{2v F}{H^2\epsilon^2}
      \le f(Z_\star)-f(Z)+C\epsilon.
```
因为 Z 一致有界，故存在固定正 C₁、C₂ 使
```math
\tau= Z_\star-Z+C_1\epsilon\ge0,\qquad F\le C_2\epsilon^2\tau.
                                                                 \tag{4679}
```
这一步保留 F，若只代入 (4668) 的 F=O(ε²)，以下计算一般只能给 O(ε^{3/2}) 的分数误差界。
# 7257　比较分数的一致上界
按 [第 7248 节](https://chatgpt.com/space/page_65bdae3960288191a4327d18771afefa)，比较树首列 1、2 均不能产生正差。以 0 开始时，q 表第二步取 1 或 2 的概率。A 的普通能量比例至少 a²≥(1−ε)²，故 x_A=χ+O(ε)。两许可 xᵢ=O(ε)，外列普通能量 e₀/2≤Hε Z/χ。因此 (4652) 的选择项≤(χ+Cε)√(Hε Z/χ)√q。交叉项仍由第 7248 节得 O(ε^{3/2}√q)，而 (4669) 和 (4679) 给剩余增量 O(ε√(τq))。于是
```math
p_1-g_1\le -d q+
       [\sqrt{\chi H\epsilon Z}+C(\epsilon^{3/2}
                                  +\epsilon\sqrt{\tau})]\sqrt q .
```
在 √q 上极大，d=H(1−ε)，Z、τ 有界，故右端至多
```math
\frac{\chi}4\epsilon Z+C'(\epsilon^{3/2}\sqrt\tau+\epsilon^2)
      \le\frac{\chi}4\epsilon Z_\star+O(\epsilon^2).             \tag{4680}
```
最后用 C′ ε^{3/2}√τ≤(χ/4)ετ+(C′)²ε²/χ。固定 ε 和 D′<D₀ 的闭包点使用费用≤D′+o(1) 的有限模型，先固定 ε 让费用误差归零即可，λ 和 Z★ 随预算连续。由此上界也适用 Γ(𝒟) 及左极限。
