## 18D　余项的区间与最优性问题

令 $R_n=n\Lambda\inf_M g_n-\ln n$。全长度的两界是 FT 与 FW。将 FK 的静态份额改为随本侧字重及优先级阈值变化，可得 KC，再经第 18F 章 KCO 的相匹配有界微相位时钟优化压低上界。下极限用带联合槽约束的相位估计 FQ 及其逐单元加强 KZ，再合用 KD 的互易条件方差与 KI 的逆存活计价，并经第 18F 章 KLO 联合优化提升下界。合起来，
\[
 \boxed{-2.1477265<\liminf_{n\to\infty}R_n
                 \le\limsup_{n\to\infty}R_n\le-1.4963138436.}
\]
其中区间宽度严格小于 $0.6514126564$。以下的 FQ、KZ、KD、KI 证明按依赖顺序分在下列数学附录，不需外部稿件；KCO 与 KLO 的联合加强见第 18F 章。为避免把已被后式替代的数值优化重印多遍，下面给出使用范围。只看本文第 16–18C 章而不读附录，得到的是全长区间和 FK 上界，不包括 FQ、KZ、KD、KI 的数值加强、第 18E 章的 KC 或第 18F 章的 KCO/KLO。

1. 从 [有限翻转和负尾](stages/finite_audit_rank.md) 及 [三态处方、条带和反向抽样](stages/finite_audit_strips.md) 取得命中类和同距两方向换测度。按 [互易秩价格](stages/finite_audit_reciprocal.md) 的 FX2、FX3 做双向消项，保留未给定分支的完整相位分布。
2. 依 [密格分摊](stages/finite_audit_flow.md) 把允许的密格增量拆成留在当前端的部分和非负的转移部分；使用 [格点精度](stages/finite_audit_shifted.md) FL1。再应用 [硬格投影窗口](stages/finite_audit_aperture.md) 和 [三色槽谱](stages/finite_audit_spectrum.md)。类容量 $Q$、可用槽数 $m$ 时，高于比例 $z$ 的槽数是 $(m-\lfloor zQ\rfloor)_+$。不能把每类的舍入余量写成该类概率除以 $Q$；使用附录 FV §4 的修正式。
3. [联合槽尾与折扣](stages/finite_audit_joint.md) FQ1–FQ4 同时处理硬、密分支，在硬支保留条件正部的 Jensen 差，密支仅对零价档分摊。逐相位线性规划的周期均值上界为 $4.282$。令 $Z=(1+(A/B)^2v/w)^{-1/2}$；代入 FX2 的 $t=-\ln(4.282 Z)$ 后得到 $\liminf R_n\ge-1-\ln(4.282 Z)>-2.156$。附录 [真源的额外约束](stages/finite_audit_profile.md) 不是该证明的代入项；它用的不是相位比较边际。
4. FK3 得到平移不变的是一个**已归一化、已指定判决族**的积分核。共有优先级积分消掉一个相位；另两个相位作有限误差比较。没有建立任意最优档案约化到 FK2 的定理；也没有构造两个通用下界和可行上界相互分离的字长子列。因此此区间不判别最优余项是否收敛。


### 逐单元与逐档案的缺口

本节以下 $v=a(1-a),\ w=b(1-b)$；仅在本节和相关附录中，$z$ 是单元的对数体积偏移，非时钟步长。
