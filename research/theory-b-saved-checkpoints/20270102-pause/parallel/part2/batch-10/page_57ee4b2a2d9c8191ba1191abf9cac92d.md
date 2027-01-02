# B3755｜控制任意后验分布的三次矩偏差，保留二阶矩端点差

证明 a>a_s 区域的精确下界，尤其 Y 接近零的情形。该区域 q_* 严格正。第一组 e 仍取常数 −qm/p。第二组分布 ν 任意，均值 m，二阶矩 U。写
```math
R_0=U(d^2-U),\qquad
 |E_\nu e^3|\le d^2 |m|+d\sqrt{R_0}.
\tag{7939}
```
确实 E e³=Um+Cov(e²,e)，两因子的方差至多 U(d²−U) 及 d²。取 [(7933) 的平衡 W](https://chatgpt.com/space/page_290c80d01f648191b331b6d616dfb5ea)，以后允许在此基础上加一个小的常数位移 ΔW。记 ξ₁=v、ξ₂=z，λ₁=p_*、λ₂=q_*。下文 X,N_i,D′_i 按基准 [(7914)](https://chatgpt.com/space/page_1c89873ca95081919aa6e01b59fa75f6)。
# 10315　只对方向变量作配方
先不加位移。任意给定的小 ε>0，在充分小的邻域中有
```math
\begin{split}
 R_i^\nu(\xi_i)\ge E_b(a,p,U)+
       (F_i-\epsilon)m^2-C_\epsilon d^2 R_0,\qquad
 F_i=\frac{X\,{\bf1}_{i=1}-N_i^2/(4D'_i)}{\lambda_i}.
\end{split}
\tag{7940}
```
证明。在 ξ_i=0，[(7912)](https://chatgpt.com/space/page_e3417d43526881918dcbb55edf859ce1) 的第一行精确依赖两组二阶矩。与 E_b 比较，第二栏因第一组权一而无差，第一栏多出 [X/p_*+o(1)]m²。这里从当前 p 到 p_* 只改变 m² 的系数，禁止把 E_b 的全部余项粗略丢弃。
再考察 ξ_i 的一次导数。由 P 的三阶导数公式，除去 [(7910)](https://chatgpt.com/space/page_e3417d43526881918dcbb55edf859ce1) 的 (N_i/λ_i)m 以及系数连续改变的 o(|m|)，只剩各组 e³ 的有界倍数。这个断言也可直接由 L‴(0)=E[(3/w−2/w²)e+(1−3/w+2/w²)e³] 和 (7892) 的分母看出。故由 (7939) 导数误差为 o(|m|)+O(d√R₀)。二次 Taylor 系数为 D′_i/λ_i+o(1)>0。配方并用 2|m|d√R₀≤ε′m²+d²R₀/ε′，即可取得 (7940)。即使无约束极小方向越过幅度帽，配方仍给下界。
