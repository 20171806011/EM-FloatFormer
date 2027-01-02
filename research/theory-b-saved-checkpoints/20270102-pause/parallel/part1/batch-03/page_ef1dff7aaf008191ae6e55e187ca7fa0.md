# B4246｜两个精确交点的分离和三次系数

完成 [定理 4237](https://chatgpt.com/space/page_514fea7dfe1c8191a8c430ce8e442f85)。以下上标 S 表示子空间条件，P 表示字母条件。D=D_K、β=β_K，见 [(9131)](https://chatgpt.com/space/page_f704b5e0bc688191a86141073e0eaccf)。B⁺ 是 [(9196)](https://chatgpt.com/space/page_79231c4b12748191974c20fd8c85cf6f) 在 θ_* 处的 B₁⁺=B₂⁺，A_K=2q_*m_*(p_*+q_*m_*)，见 [(9165)](https://chatgpt.com/space/page_f7f6b5b17ef881919534b3e9185420a0)。
# 11213　从价格差到费用差
在对称面、同一 (q,r) 上，两种 J_z 的差恰为 (1−K)(a₁(z)+a₂(z))，由 (9200) 和 (9204)。对两种局部极小值分别代入另一种的极小参数，即可上下夹逼，因两组参数均为 θ_*+O(z)，得
```math
F_K^S(z)-F_K^P(z)
     =2(1-K)B^+z^3+O((1-K)z^4).
 \tag{9208}
```
在小 z 区间，两种 F_K(z)−(1/z−1)h² 均在 (9174) 取最大值。确实 −z²F_K′(z) 从零严格递增，导数为 2D²z+O(z²)。分别代入两处最优 z=h/D+O(h²) 再夹逼，得
```math
{\cal C}_K^P(h)-{\cal C}_K^S(h)
   =\frac{2(1-K)B^+}{D^3}h^3+O((1-K)h^4).
 \tag{9209}
```
B⁺ 一致正，故 K<1 时两种第二支严格分离。
# 11214　每条解析支的前三项
对称面用两个局部参数 ξ。令 m_n=⟨Y,TⁿY⟩，在 z=0 的最优参数处取 Hessian H=∇²m₁、向量 G=∇m₂。二者在本节是导数记号。令
```math
L=m_3-m_2-G^\top H^{-1}G/2,\qquad
 \tau_K=\frac{-D^2\beta^2-L}{D^3}.
 \tag{9210}
```
由 (9172) 的驻点，参数的一阶位移为 −zH⁻¹G。代回 (9173)，注意 m₂=m₁−D²β，得
```math
F_K(z)=1-D^2z-D^2\beta z^2+L z^3+O(z^4),
\quad z=h/D-\beta h^2/D^2+O(h^3).
```
由 (9174)，
```math
{\cal C}_K(h)=3+2Dh+\beta h^2+\tau_K h^3+O(h^4).
 \tag{9211}
```
第一支同样计算。把 (8914) 的 η 写成 (1−z)/z，得到两个权重 1−p,p，对应的 m_n 为 (1−p)^{n+1}+p/2ⁿ。n=1 的唯一极小点 p=3/4，H=2，G=1/16，L=−109/1024。故
```math
{\cal B}(h^2)=3+\tfrac32 h+\tfrac5{12}h^2+
                            \tfrac1{48}h^3+O(h^4).
 \tag{9212}
```
# 11215　精确右端取等
两支差除 h 后解析延拓，在 h=0 对 K 的导数为 2D′=A_K/D，紧区间上一致正。其值在 K=K_c 为零，h>0 小时在该点严格负，因为 β_{K_c}<5/12。在 K=1 严格正。故有唯一解析交点并且取等到右端本身，证明 (9170)。其二次系数满足
```math
K_{\rm eq}(h^2)=K_c+\lambda_0 h+\lambda_1 h^2+O(h^3),
 \qquad \lambda_1=
   \left.\frac{1/48-\tau_K-\beta'_K\lambda_0-D''_K\lambda_0^2}
                       {2D'_K}\right|_{K=K_c}.
 \tag{9213}
```
导数在第二支解析延拓上取。于是两种临界值之差为
```math
K_{\rm eq}^S(h^2)-K_{\rm eq}^P(h^2)
 =\left.\frac{2(1-K)B^+}{D^2 A_K}\right|_{K=K_c} h^2+O(h^3).
 \tag{9214}
```
各项是同一约束类的比较。若要求字母条件而目标空间维数只有三，(9205) 可能需要额外维数，不能引用该方向的达到式。
