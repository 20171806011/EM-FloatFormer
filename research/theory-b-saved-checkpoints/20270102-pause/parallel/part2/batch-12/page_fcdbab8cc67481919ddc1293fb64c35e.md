# B3477｜共同子分布使费用超额保持线性

分析 [(7297)](https://chatgpt.com/space/page_667d4dd33af081919fde09f63260b9fb) 的实际表，记为 P′。令 λ 为 ν 与伯努利 α 的乘积，包含新标签。写 δ′ 为实际条件总相关，O′ 为最优值，H=H(T)。仍用 (7296) 及 v=H−S−Δ。
# 9849　一次共同子分布给双向熵界
以 λ(z,U)f(z) 为辅助联合律 P_f，在其中 f 规则的叶后验恰为 f(z)。由 (7296)，逐格 p₀≥(1−α)f，所以两张表有同一个质量为 (1−α)² 的子分布，即 U=0 上取 (1−α)²ν(z)f(z)。令
```math
\epsilon=1-(1-\alpha)^2\le2Ds,\qquad
 b_s=s^2+s\log m .
\tag{7305}
```
由删标签前后换测度及 (7286)，|E_ν H(f)−v|≤b_s。P′ 作为上述公共部分和另一张表的混合，先告知混合编号会减少条件熵。由此
```math
\begin{split}
 H_{P'}(T\mid Z,U)&\ge(1-\epsilon)E_\nu H(f),\\
 H_{P'}(T\mid V_f)&\le(1-\epsilon)E_\nu H(f)
                                   +h_2(\epsilon)+\epsilon\log m .
 \end{split}
\tag{7306}
```
V_f 为忽略 U 的比较规则记录。第二行由先给混合编号再给目标格的熵上界。这一对不等式允许辅助律的先验不精确。
# 9850　费用超额只按线性估计
由于输出密度分别为 1−α+αw 和 w，KL 凸性给出
```math
D(P'_{Z,U}\Vert\lambda)
 \le (2\alpha-\alpha^2)D(\nu w\Vert\nu)
 \le\epsilon\log B_q .
\tag{7307}
```
因此由 [全表恒等式](https://chatgpt.com/space/page_668989feb9648191b257376e916ae84b) 和 (7306) 得
```math
\begin{split}
 \delta'&\le\Delta+t_s,\qquad
        t_s=b_s+\epsilon(\log m+\log B_q),\\
 O'&\ge S+\Delta-l_s,\qquad
        l_s=b_s+h_2(\epsilon)+\epsilon\log m .
 \end{split}
\tag{7308}
```
第一行用剩余熵下界，所以无需二元熵误差。第二行用比较规则，允许 O′ 更高。这就分清了修复费用 O(s) 与比较信息可能损失的 O(s log(1/s))。
