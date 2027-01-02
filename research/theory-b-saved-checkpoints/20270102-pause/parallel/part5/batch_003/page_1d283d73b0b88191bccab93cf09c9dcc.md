# B1214｜无最小模式概率时逐目标归一的二阶费用

承 [(2102)–(2105)](https://chatgpt.com/space/page_c86f7b9db6e48191ab3cdc61db2780b9)。本页在每一个乘子下修正行归一。下一页再用极小极大定理。记 η=C¹⁶√g，θ 指一个正概率模式。所有均方限均对一个固定模式成立。
# 4888　允许同时修正的条件
对一个 i 省去下标，固定所有 bθ∈[η,2]。令 Yθ 是 (2102) 的解，假定每个 θ 都满足 (2105)。写
```math
d_\theta=\int Y_\theta\,d\mu-\mathbf1,\qquad
                \bar d_\theta=E_p d_\theta .
```
由于 E_qY=r 且原表对各目标归一，E_qd=0。从 (2104) 第一式按字母积分，记 a=∫(v−1)dμ 为与模式无关的向量，得
```math
\|a-\bar d_\theta-b_\theta(d_\theta-\bar d_\theta)\|
                       \le C^5g .                             \tag{2110}
```
先对 p 平均，再用 ∑qθ d̄θ=0 得 |d̄θ|≤2C⁵g。代回可取 ‖a−bθdθ‖≤C⁶g。因此 ‖a‖≤C⁶g，因为对每一坐标，dθ 平均为零而 bθ>0，不能全部严格同号。得到
```math
|\bar d_\theta|\le C^6g,\quad b_\theta\|d_\theta\|\le C^7g,
 \qquad \|d_\theta\|\le C^{-9}\sqrt g .                        \tag{2111}
```
这说明为何只从 (2105) 直接取 Cauchy 的 O(√g) 还差一步。这里可把最后的常数做到远小于 1，并且带 b 的偏差是 O(g)。
# 4889　同一批字母作加法校正
取好字母集 E={z 对所有正模式 θ，‖Yθ(z)−1‖≤1/4}。由 (2105)，μ(E)≥1−16J₀C⁴g≥1/2。对所有 θ 同时作
```math
Z_\theta=Y_\theta-1_E\, d_\theta/\mu(E).
                                                                 \tag{2112}
```
于是 ∫Zθ dμ=1 逐目标成立，∑qθZθ=r 逐字母成立，Z 非负且好集上各值在 [1/2,3/2]。由 (2105)、(2111) 和 J 的梯度 log(yₜ/Eₚy)，在好集上用均值定理，
```math
\int\|Z_\theta-1\|^2d\mu\le C^5g,\qquad
 \left|\int(J_p(Z_\theta)-J_p(Y_\theta))d\mu\right|
                                                    \le C^{-5}g. \tag{2113}
```
例如后者至多 20‖dθ‖(C²√g+2‖dθ‖)。坏集原样不动，因此零目标坐标不需对数扰动。
(2099) 中固定当前 b，Z 相对于 Y 的一阶项**合起来为零**，因为在每个好字母上梯度对 p 的内积系数都是同一个 log v，且 (2112) 逐字母保持均值。二阶余项中 Φ(Eₚy) 只计入 d̄²，bJ 的上界可丢去负的平均曲率项。于是对单列有
```math
\begin{aligned}
 &\sum_\theta q_\theta\int [F_{p,b_\theta}(Z_\theta)
                            -F_{p,b_\theta}(Y_\theta)]\,d\mu\\
 &\hspace{10mm}\le 4\sum_\theta q_\theta
                 [\bar d_\theta^2+b_\theta\|d_\theta\|^2]
                               \le C^{13}g^{3/2}.              \tag{2114}
 \end{aligned}
```
用 (2111) 的后两个界相乘即可控制第二项。对某个乘子得到 (2114)，并不自动说明最大正部按这一误差保持。还须使所有候选乘子都有适用的行，才能回到原始需求。
