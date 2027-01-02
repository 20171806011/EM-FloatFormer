# B1810｜一般输入的一致支撑定理 · 精确吸收非对称性与罕见根

承 [四组引理 (3890)](https://chatgpt.com/space/page_47e9ec286bac81918e53e15150d41a2d)。本页解决非均匀输入的一致性问题。重点是先减去被截掉的真实损失，再对剩下的律作两次不等权变换。只保留 O(η) 的误差将不足以给出精确界。
# 6438　定理 1810 · 一致支撑不等式与偏离公平两点的代价
模型与 [第 6409 节](https://chatgpt.com/space/page_78cf6b92f9cc8191a94fab790bb8e272) 相同。设有限普通候选的两个强根为 u(X),v(Y)，分别中心、二阶矩一，协方差 S₁,S₂。记 χ=‖S₁^{1/2}S₂^{1/2}‖，并设
```math
\begin{aligned}
 \mathcal D(u)&=\min_{\|d\|=1} E\min_{\epsilon\in\{-1,1\}}
                    \|u-\epsilon d\|^2
     =2-2\max_{\|d\|=1}E|\langle u,d\rangle|,\\
 \Psi(x,c)&=\frac12\left[W(x,2+2c)-
                        \frac{x(4-2c)}{1-x}\right].
\end{aligned}
```
W 是 [(3878)](https://chatgpt.com/space/page_0f97572b6ae08191b3e422847a47ff8f) 的正向反函数。存在两个绝对常数 x₀>0、b₀>0，对所有维数、所有有限输入、所有合法脚本，当 χ≥2/3 时，同时对 0≤x≤x₀ 成立
```math
\boxed{\ \eta\ \ge\ \Psi(x,\chi)+
       b_0 x[\mathcal D(u)+\mathcal D(v)]+\tfrac18\Pr(L_0).\ } \tag{3895}
```
L₀ 是漏第四位或四位都读的事件。该定理直接面对有限表的变分候选，证明中序列只用于得到一个统一邻域。x₀、b₀ 未给最佳数值。
# 6439　以真实损失支付截断
若不存在这两个常数，可取 x₀=b₀=1/j 的失败序列，实际 x∈(0,1/j]，χ≥2/3。(3882) 给 Pr(L₀)≤η，故 η→0。下文只讨论这条序列。按 [第 6416–6418 节](https://chatgpt.com/space/page_5ac77f51772c81918a2fc580e59b59bd)，χ→2/3，且
```math
\|u\|^2\le K(1+E[\|R\|^2\mid X]),\qquad
 \|v\|^2\le K(1+E[\|R\|^2\mid Y]).
```
这里与下文的 K 可逐步增大，沿全序列有界，或先取子列。分别只保留 E[‖R‖²|X]≤1、E[‖R‖²|Y]≤1 的输入。保留的长方形记为 B，π=Pr(B)，截断乘积律平均记为 E′。定义
```math
\delta=E\,\mathbf1_{B^c}\ell,\qquad
 1-\pi\le\delta,\qquad \eta=\delta+\pi E'\ell .                \tag{3896}
```
由 (3882) 和截断定义，每个根被丢弃的边缘质量及二阶矩分别至多 Kδ，均值移动也为 O(δ)。令 T₁,T₂ 是截断后再中心化的协方差。其迹范数改变量各为 O(δ)，χ′=‖T₁^{1/2}T₂^{1/2}‖=χ+O(δ)，后式先比较平方并一次只改一个矩阵，利用 χ 远离零。
# 6440　选取符号及真正的密度
在两个截断协方差椭球内取 U₀,V₀ 最大化内积，故内积为 χ′，T₁V₀=χ′U₀，T₂U₀=χ′V₀。记
```math
a=\langle u-E'u,V_0\rangle/\chi',\qquad
 b=\langle v-E'v,U_0\rangle/\chi',\qquad
 \alpha=E'|a|,\quad\beta=E'|b|.
```
则 a,b 分别中心、方差一，有界，E′au=U₀、E′bv=V₀。由 [第 6417–6418 节](https://chatgpt.com/space/page_5ac77f51772c81918a2fc580e59b59bd)，‖U₀‖,‖V₀‖,α,β 都趋一。该处只用乘积范数接近 2/3 及 η→0。现改用密度
```math
\frac{d\mu_\pm}{d\mu'}=\frac{2(\pm a)_+}{\alpha},\qquad
 \frac{d\nu_\pm}{d\nu'}=\frac{2(\pm b)_+}{\beta},\qquad
 p=p_1p_2=\frac{|a|}{\alpha}\frac{|b|}{\beta}.                 \tag{3897}
```
它们都不是先验目标律。符号由抽到的输入确定，混合律 Ē 的密度正是 p。在该律下 p>0，p=0 的格未被抽到，故 E′ℓ≥Ē(ℓ/p)。根均值的两个半差为 U=U₀/α、V=V₀/β。写
```math
\widehat c=\chi'/(\alpha\beta),\qquad
 T=\|U\|^2+\|V\|^2,\qquad z_\pm=T\pm2\widehat c .
```
有 z₊→10/3。记
```math
A_0=2-\alpha-\beta,\qquad
 B_0=\operatorname{tr}T_1+\operatorname{tr}T_2
                             -\|U_0\|^2-\|V_0\|^2 .
```
二者非负且趋零。对全部充分靠后的项，
```math
\begin{aligned}
 |\widehat c-\chi|+|T-2|&\le K(A_0+B_0+\delta),\\
 3(\widehat c-\chi)-(T-2)/2
     &\ge (A_0+B_0)/3-K\delta .                              \tag{3898}
\end{aligned}
```
确实 1/(αβ)−1≥A₀，3χ≥2，而 T−2≤(2+o(1))A₀−B₀+O(δ)，由对 α⁻²,β⁻² 展开直接得到。
# 6441　消去权重的一次偏差
在 Ē 下两根独立、符号各自等权。由密度有界及 E′p₁²=α⁻²、E′p₂²=β⁻²，得
```math
\widetilde E(p-1)^2\le K A_0,\qquad
 |\widetilde E_\pm(p-1)|\le K A_0 .                          \tag{3899}
```
第一式用 Ē(p−1)²≤K E′(p−1)²。第二式若只用 Cauchy 会多出平方根。注意 Ēp−1=α⁻²β⁻²−1，以及
```math
\widetilde E\,\sigma\tau(p-1)=
    [\widetilde E\,\sigma(p_1-1)]
    [\widetilde E\,\tau(p_2-1)] .
```
两因子分别为 O(√(1−α))、O(√(1−β))。再用同、异号分别对应密度 1±στ 即得。
代入 (3890)。其中 W(xp,z₊)/p 在 p=0 处按连续延拓，因 W(0,z)=0，且 W 在此解析。两个标量项关于 p 的一、二阶导数均为 O(x²)，在上述有界范围一致。按 p=1 展开，用 (3899)，得到
```math
E'\ell\ge
 \frac12\left[W(x,z_+)-\frac{x(z_-+2)}{1-x}\right]
   -Kx^2 A_0+\frac14 E'[\mathbf1_{p>0} l].                   \tag{3900}
```
在 p=0 的格 ℓ 仍不小于 l，故末项可直接改为 E′l/4。对括号内的式子与 2Ψ(x,χ) 作差，沿 z 的一阶导数分别由 W_z=x/2+O(x²) 和 −x/(1−x) 给出，差为
```math
x[3(\widehat c-\chi)-(T-2)/2]+O(x^2(A_0+B_0+\delta)).
```
因此由 (3896)、(3898) 及 |Ψ|≤Kx，对所有充分靠后的项有
```math
\eta\ge\Psi(x,\chi)+\tfrac1{12}x(A_0+B_0)
                         +\delta/2+\tfrac18\Pr(L_0).         \tag{3901}
```
丢弃区上的例外概率≤δ，故最后一项也包括它。此处必须扣的是 O(xδ)，不是 O(η)。
# 6442　回到原始普通输入
E′‖u−E′u−aU₀‖²=tr T₁−‖U₀‖²，且 E′(|a|−1)²=2(1−α)。用单位向量 U₀/‖U₀‖ 及 a 的符号估计 𝓓(u)，a=0 时任取符号。由 ‖U₀‖²=1−(tr T₁−‖U₀‖²)+O(δ) 及丢弃二阶矩界，得
```math
\mathcal D(u)+\mathcal D(v)\le K(A_0+B_0+\delta).
```
与 (3901) 合并后，对充分大的 j 会给出强于 b₀=1/j 的不等式，矛盾。由此 (3895) 对全部有限候选一致成立。
