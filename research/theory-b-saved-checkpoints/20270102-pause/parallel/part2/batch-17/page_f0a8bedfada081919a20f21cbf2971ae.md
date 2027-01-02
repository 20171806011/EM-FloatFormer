# B3023｜二阶动作张量、后续偏导和末端边缘充要方程

写出 [任意预算端点](https://chatgpt.com/space/page_6ae6043ce5008191a78ace2282fc9777) 的全部方程。选定最优流的正支撑，深度从二计起。记 I(h) 为已读的列号集合，X 为首列。用 [第 8890 节](https://chatgpt.com/space/page_88401c2e2be48191a22c4ee9a5601111) 的 V、Ω，π:V→Ω，以及 ℛ=ℝ⊗_ℚℝ、μ(a⊗b)=ab。为避免同字母混淆，首列边缘仍写 πₓ。
# 8928　定理 3023 · 不给标签数目设上限的充要方程
变量除 ℱ 中的流外，对每个深度二的 h 和动作 e 取一个 Zₕₑ∈ℛ，对每个深度至少二的 h、动作 e 及 i∈I(h) 取一个 vₕₑᵢ∈V。所有 wₕₑ=0 的动作，其对应变量必须为零。定义有理线性映射
```math
\lambda_1(a\otimes b)=b[a],\qquad
 \lambda_2(a\otimes b)=a[b].
```
以下系统可行，当且仅当有有限标签表从 X 起步在 Dfull 达到 H。
**深度二。** 对每个 h=((X,x),(ℓ,y))，要求
```math
\sum_e Z_{he}=s_{x\ell}\otimes1,\quad
 \mu Z_{he}=w_{he},\quad
 v_{heX}=\lambda_1 Z_{he},\quad
 v_{he\ell}=\lambda_2 Z_{he}.
\tag{6178}
```
**更深节点。** 对 h 从 h′ 经选列 j 和字母 y 得到的情形，|h|≥3，要求
```math
\begin{split}
 \sum_e v_{hei}&=
  \begin{cases}
    v_{h'ji}&i\in I(h'),\\0&i=j ,
  \end{cases}\\
 \sum_{i\in I(h)}\pi(v_{hei})&={\rm d}w_{he}.
 \end{split}
\tag{6179}
```
**首列和其余列的条件边缘。** 两式均只对深度 k 的终点求和，Dₕ 见 [第 8927 节](https://chatgpt.com/space/page_be28acbaa1bc8191b6b177425d006c7c)。要求
```math
\begin{split}
  \sum_{h:\,(x,\ell)}D_h v_{htX}&=q_x(t)[s_{x\ell}],\\
  \sum_{h:\,(i,y)\ {\rm read}}D_h v_{hti}&=0
                           \quad(i\ne X).
 \end{split}
\tag{6180}
```
上式第一行按给定首字母 x 和第二列号 ℓ 求和。这是对未归一化的首标签质量求形式偏导，因此右边有 [sₓℓ]，不能在 s 是无理数时直接删掉它。第二行按给定普通列号 i 及其基础字母 y 求和。若 k=2，(6179) 不出现。
