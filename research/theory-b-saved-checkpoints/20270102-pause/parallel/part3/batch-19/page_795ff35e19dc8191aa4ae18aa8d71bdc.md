# B2788｜最优树换列的逐项损失与带折角积分的相对余项

沿 [竞争序列的 l 方向](https://chatgpt.com/space/page_cac695ae332c81918d7dfcf1bd8aedae)，记 e_A=e_W(A)、e_X=e_B(X)，均为 o(b)。令 e=min_{j≠X} e_B(j)，包括 A。
# 8458　第一步换列的精确代价
由 (5744) 与 [第 8457 节](https://chatgpt.com/space/page_aee3816b06ec8191a727f1db820b7259)，每个 y>p，A 必优于所有 j≠A,X，因 W 到 A 的差≤C(y−p)e_A，W 到这些 j 的差≥c(y−p)b。在负侧，B 是允许根上限内历来最优的列，W 是同根列中最差者。因此对每个 y<p 有恒等式
```math
(F_B-F_W)(y)-[\max_{j\ne X}F_j(y)-F_A(y)]
    =(F_A-F_W)(y)+[F_B(y)-\max_{j\ne X}F_j(y)].
```
右侧非负，在 l 的固定邻域内≥c(e_A+e)。测度 X 在该邻域内的质量有严格正下界，因为 X 距满根列 O(b)。故
```math
B_{X|A}\le\int (F_B-F_W)_+\,d X-c(e_A+e).                         \tag{5747}
```
其中 B_{X|A} 为第 8376 节的换列奖金。
# 8459　后验分布改动只付 b 倍单点差
设 f=(F_B−F_W)₊。由 (5740)，f 在全区间为 O(b)，在左右两个端点的固定邻域连同前两阶导数为 O(b)。v 靠近 l，u 与 v 有固定间距。取 α=Hᵥ f(u)，则 |α|≤Cb，且
```math
|T_v f(t)-\alpha T_v d(t)|\le Cb(t-v)^2(u-t).
```
在 l 的邻域用 v 处二次零点，在 u 邻域用一次零点，余下区间用有界性。无需在 p 处取导数。用 (5746) 积分，得到
```math
\left|\int f\,d X-\int f\,d B\right|
       \le Cb\,e_X,\qquad \int f\,d B=D_l.                         \tag{5748}
```
这一步保留的是相对于极端列的误差。仅估计成 O(b²) 不能推出正区间精确取等。
