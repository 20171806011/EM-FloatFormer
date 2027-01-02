# B3699｜两列都常被选到时的一次下界与共同权重

证明 [(7795) 第一行](https://chatgpt.com/space/page_c672f0cb016c8191bf16bdb069bd335e) 极限下的下界，a′>a₀，p′=(1−a′)/(2K(a′))。在当前 p,a 下取 [(7738) 的 β₋](https://chatgpt.com/space/page_0366d1534da081918a53164b45cfed16)，再加 hΔ。以下 A₁,A₂,C₁,C₂,C₃,p₀,q₀ 在当前价格 a 按最优频率 p₀=(1−a)/(2K)，q₀=1−p₀ 以及 (7771)、 [(7772)](https://chatgpt.com/space/page_978df1f4bd308191bc0131820d2c157f) 取值，频率与实际之差趋零。
# 10244　两笔损失的相反变化率
极限的 β₋=β₊ 严格介于零与 a′。不加 hΔ 时 T₁=K，T₂(x)≥K。第二侧列及以后，若 x 的极限严格小于 q′=1−p′，则有严格余量，因为 (a+K−Kx)(1−x+x/(a−β)) 在 0≤x≤q 上严格增。仅当 x→q′ 才需一次项。按 [(7787)](https://chatgpt.com/space/page_85802d0c1c4c81919aa4227ba1f8bb27)，
```math
\partial_\beta T_1=(k_1/(1+\beta))^2\to A_1,\quad
 \partial_\beta T_2(x)=-\frac{x}{1-x}(k_2(x)/(a-\beta))^2\to-A_2 .
\tag{7796}
```
令 u 是第一侧列漏读时 u_x 的条件均值。在最优频率代写 p₀,q₀ 为 p,q。第一列 R=K/a，k₁R−K=K²q/a=C₃/p。第二列 R=(1−k₂)/q。原稿将 Kq 与 Kp 混用，下式已订正。
```math
k_2 R-K=\frac{k_2(1-k_2)-Kq}{q}
               =\frac{(1-a)^2}{4a q}>0 .
\tag{7797}
```
若第二列选中概率 x→q′，选中事件与第一列漏读事件相差概率 o(1)。其漏读偏置便是 −(q/p)u+o(1)，误差在每个目标坐标上一致。用 (7771) 的记号，定义 D₁ 为 [C₁S(v)−C₃ E_{ν_v}u]/p 的最大值，D₂ 为 [C₂S(v)+C₃ E_{ν_v}u]/q 的最大值。两者均取当前 ρ 上的方向，翻转和缩放允许限于振幅一。于是 (7789) 的两个方括号分别至少为 −D₁−o(1)、−D₂−o(1)。因 osc u≤1，有 pD₁+qD₂≤B(a,ρ)。
取
```math
\Delta=\frac{D_1-D_2}{A_1+A_2}.
\tag{7798}
```
则 A₁Δ−D₁=−A₂Δ−D₂=−pD₁−qD₂≥−B(a,ρ)。各列用 [(7789)](https://chatgpt.com/space/page_85802d0c1c4c81919aa4227ba1f8bb27) 共同得 N_z≥[K−h B(a,ρ)−o(h)]L_z，按边缘加权即可。
