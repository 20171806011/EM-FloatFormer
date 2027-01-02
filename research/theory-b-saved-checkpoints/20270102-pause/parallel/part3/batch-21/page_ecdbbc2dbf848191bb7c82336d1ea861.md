# B2601｜二元形状核的积分表示及两个分母导数界

续 [第 8091 节](https://chatgpt.com/space/page_a3c18900c3948191adbedbaf9053fc55)。把二元第一组质量记 p，q=1−p，不固定哪组较轻。R,S 是两列的第一组对第二组之比，暂取有限正数，允许为 1。记 r=R−1，s=S−1，Z_r=1+pr，Z_s=1+ps。
# 8092　消去四个二重零后的积分形式
有
```math
{\cal N}_p(R,S)=\frac{A(p)}{B_r(p)B_s(p)},\qquad
 \begin{split}
 A(p)&=\int_0^1\frac{1-t}{Z_rZ_s+t p q r s}\,dt,\\
 B_r(p)&=\int_0^1\frac{1-t}{(1+tr)(1+tpr)}\,dt .
 \end{split}                                                      \tag{5417}
```
证明。Jₚ(R) 的分子 ZᵣJₚ(R)=pR log R−Zᵣ log Zᵣ，对 R 求二阶导数为 pq/(RZᵣ)，故 Jₚ(R)=pq r²Bᵣ/Zᵣ。两列内积减一是 pqrs/(ZᵣZₛ)，用 Φ(1+x)=x²∫₀¹(1−t)/(1+tx)dt 即得。各积分在 r=0 或 s=0 仍连续有定义，分母为正。
# 8093　单个分母因子的两个导数界
记 a=r/Zᵣ，按 Bᵣ 的积分核归一为概率。作变量代换 h=tZᵣ/(1+tpr)，h∈[0,1]。对 p 的导数始终先在原变量 t 下计算。则
```math
(\log B_r)'=-a Eh,\qquad
  (\log B_r)''=a^2[2Eh^2-(Eh)^2]\le \tfrac5{12}a^2,
                       \qquad Eh<1/2 .                          \tag{5418}
```
确实，微分给前两式。代换后 h 的密度正比于
```math
\frac{1-h}{(1+qah)(1-pah)} .
```
a≥0 时 (1−h)/(1−pah) 严格递减，另一个倒数不增；a<0 时交换因子。因此密度严格递减。对均匀测度用递减与递增函数的反向协方差得 Eh<1/2。再对密度 2h 的概率与同一个递减权使用此法得 Eh²/Eh≤2/3。因此括号≤(4/3)Eh−(Eh)²≤5/12。这些估计与 p 是否接近端点无关。
