# B2713｜三列表的根分配、打平区和共同上界

承 [(5621)–(5623)](https://chatgpt.com/space/page_f1bd5595346c8191a468ec2039038144)。仍以 i 指贪心首列的方向。记 vᵢᵇ=vᵢ(aᵢᵇ,λᵢᵇ)。
# 8309　允许第三列根改变的实际三列表
对 0≤λ≤2，定义
```math
H_i(\lambda)=
 \begin{cases}
 S_i(g,\lambda),&0\le\lambda\le\lambda_i^s,\\
 S_i(a,\lambda),\quad S_{i,a}(a,\lambda)=0,
                    &\lambda_i^s<\lambda<\lambda_i^b,\\
 v_i^b-\lambda B^0,&\lambda\ge\lambda_i^b .
 \end{cases}                                                       \tag{5624}
```
中间段 a 随 λ 从 g 严格下降到 aᵢᵇ，因为 a′=−Sᵢ,aλ/Sᵢ,aa<0，量级为 √g。bᵢ(a,λ) 沿此段也严格下降，因为 bᵢ,a→1，bᵢ,λ=O(g³)。故在前两段有 bᵢ≥B⁰，首段由 (5620) 在 a=g 的正差 Tᵢg² 保证。末段始终用 (5622) 的同一 μ，bᵢ=B⁰。于是 Wᵢ 起步的真贪心值分别恰为这些 bᵢ，而 X 起步的比较树取 vᵢ。补列时仍只复制 Wⱼ 的条件独立副本。这些表给出 (5616) 至少 Hᵢ。
# 8310　同一公式的上界形式
置 β=min(λ,λᵢᵇ)。在 |a/g−1|≤η、a≤g 内，η 固定充分小。由 (5621) 的严格凹性及 (5622)，有
```math
\begin{split}
 H_i(\lambda)
   &=\max_a S_i(a,\beta)-(\lambda-\beta)B^0\\
   &\ge V_a(\mu)-\beta B_i(\mu)-(\lambda-\beta) B^0 .
 \end{split}                                                       \tag{5625}
```
这是用两个可实现的贪心备选对同一不等式加权。在 λ>λᵢᵇ 时必须保留正权重 λ−β，若只按始终读 X 计价，会允许错误的第二步。实际取到 (5624) 的表在该段同时使两个备选同值。
