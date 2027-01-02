# B3169｜半正定与逐格非负的分开证明及不等宽度耦合

接 [(6485)–(6486)](https://chatgpt.com/space/page_0a220d3bb6b88191b1d76ef56af20ba7)。任意有限正先验，u=minρ，v=1−u。第二列高集合均为真子集且指示量 y 为零一。
# 9216　引理 3169 · 余下容量自动非负且半正定
对任意 Σρₜ fₜ=0 的实向量，记 ⟨·,·⟩ 按 ρ 加权。写 Dⱼ=1−Bⱼ，则
```math
\begin{split}
 \sum_{tl}\rho_t\rho_l f_t Q_j(t,l)f_l
 &=\langle f,y_j\rangle^2+D_j\langle f^2,y_j\rangle\\
 &\le D_j\langle f^2,1-y_j\rangle+D_j\langle f^2,y_j\rangle
 =D_j\|f\|^2 .
 \end{split}
\tag{6487}
```
不等式用 ⟨f,yⱼ⟩=−⟨f,1−yⱼ⟩ 和 Cauchy。按 ν 平均，λd=δ，故 K 在居中方向半正定。K 有常行均值 k≥0，完成半正定性，特别有非负对角。
对 t≠l，记 m=Σνⱼ(1−yⱼₜ)(1−yⱼₗ)。每个高集合都漏掉质量至少 u，两者同时漏掉时至少 2u，故 d≥u(1+m)。从而
```math
\sum_j\nu_j y_{jt}y_{jl}=1-2d+m\le d(1/u-2),
 \quad
 K_{tl}\ge 1-\delta-\delta(1/u-2)=1-\delta v/u\ge0 .
\tag{6488}
```
这一步不能单凭半正定性代替。它同时处理两个目标在第二列所有字母上有完全相同的高低模式。
# 9217　定理 3169 · 允许一侧超过一的异宽度结论
若第二列的全部高集合有同一先验质量 Bⱼ=c，则 [(6483)](https://chatgpt.com/space/page_0a220d3bb6b88191b1d76ef56af20ba7) 足以保证独立耦合。实际上 (6485) 扣除后的 Wₜⱼ=1−βc+k yⱼₜ，每行极差至多 k。由 [定理 3167](https://chatgpt.com/space/page_658734ffba748191889a404c5d0986e6) 以 P=K 得到所需分配，再由第 9214 节完成证明。允许第二列由若干此类通道带独立编号混合，再经任意局部随机后处理。若 y 分数但仍有同一 B，(6487) 仍成立；只要另验 (6485) 逐格非负及 k≥0 就可照用。
Bⱼ 不同时仍可保留独立的局部检查。任取正颜色权 nⱼ，令
```math
W'_{tj}=\frac{\nu_j}{n_j}(1-\beta B_j+k y_{jt}).
\tag{6489}
```
若 W′ 各行极差≤k，则用 n 分配，再把第 j 色乘 nⱼ/νⱼ 换回。此处 n 总和一。没有把 (6489) 的可调性当作任意不等质量的证明。
