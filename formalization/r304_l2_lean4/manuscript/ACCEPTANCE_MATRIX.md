# R304–L2 验收矩阵

**版本**：第二阶段，以本地 BQ16、原二元稿、84 号主报告及补记为界。  
**范围**：数学证明与复算，未声称通过新的外部盲审。正文见 [双库联合封存的逐位可读性](R304_L2_FINAL_CLOSURE.md)，M0–M5 现状以 [进度表](STATUS.json) 为准。

状态说明：**证成**表示已有独立证明；**限定**表示有明示额外假设或只证到给定精度；**原档**表示仅复算其配套见证、定位依赖或保留原结论，不宣称重新证明该旁支的全部细节；**未决**表示未交付相应的证明或反例。正文 T 号对应 constant_audit 的 C 号；正文 C 号对应 scalar_audit 的 C 号。总控 PASS 只表示覆盖到的算术、样例及回归检查通过。

## 一、原始三目标

| 条目 | 结论 | 判定、依据和缺口 |
|---|---|---|
| T1.1a 一读平台 | $0<\varepsilon\le10^{-5}$，$E_1^*=2(1-P)u$；展开至二次小量 $\varepsilon$ | **证成**。§1 E1–E4，有限长反向及正熵余量下的实现；不把 $e_*$ 错作正松弛的精确值 |
| T1.1b (I3) | S1–S2 下 $G\ge-o(1)$ | **证成**。§2 S0–S7，独立重建；84 号的固定读深和乘积中心比较并非所需假设 |
| T1.1c 等号与定量 | 记录熵率 $\le10^{14}G_+\ln(e/G_+)+o(1)$、失配率 $\le10^{14}G_++o(1)$，等号时重数尾部消失 | **证成**。S3、S7、S8，§3 短边刚性，§19A 原字双表。定量的是极限损失，未声称校准误差有显式幂率 |
| T1.1d 无条件非临界 | $K^*=\Theta_\gamma(\varepsilon^{-1}\ln(1/\varepsilon))$ 对 $0\le\tau\le\delta_*-\gamma$，任意重叠和自适应 | **证成**。§4–8 的 N、Q、AF、T、R3；亦见 §19A |
| T1.2a 分块基准 | $\tau\to0$ 含零，$2z_\tau K^*/\ln(1/\varepsilon)\to1$ 对等长联合分块及任意预定表 | **证成**。§8–10 R5、T18。额外的先路由 $g=k^{o(1)}$ 再选表见 [路由补册](stages/constant_audit_routing.md) |
| T1.2b 不限树首项 | 同一归一化下已证下极限 $>0.00005835$，上极限 $\le1$，$z_\tau=A\varepsilon+B\min(\varepsilon,\tau)$ | **未决**。§11 T81（`0.00005784`）由 §11J TN4 推进至 $>0.00005835$；§11A T99–110 支持 §11B T111–113 低载荷充分条件与 §11C T114–119 双向低熵前缀。§11E (PF4) 是有界首项列必须满足的邻端失配集中。§11F (GT1)–(GT5) 以可由各侧分别估计的配对表将目标噪声换为局部错位。§11I (IB1)–(IB9) 与 §11J (IW1)–(IW11)、(TN5)–(TN8) 建立公开重放变分余额、正式观察半数测试及条件关闭门槛，同时以 (TN8) 三重结构障碍确认尚无一般树的无条件关闭。§19 只否定一种证明 |
| T1.2c 可变长度的分层主段 | 每段长度在 $[\delta k,k]$ 内，给历史后选址；段标签满足 (T118)，尾部可任意补读 | **证成（受限类）**。T119 单向半对数，双向须符合 §11C 条件。低载荷校准 (T113) 则只是一般问题的充分条件 |
| T1.2d 整批自适应判决 | 批数满足 (BA1)，允许全深度自适应、任意重叠，另有超载覆盖判据 | **证成（受限类）**。§11D BA1–7。特别地，每批至少 $(1-o(1))k$ 个目标时无附加覆盖要求。不是所有逐行查询都已有这种表示 |
| T1.2e 有界首项的枢轴结构 | 无附加条件时必须有 $s=\Omega(k/\ln k)$。若两列共访有固定幂节省，且有 (IR1) 的附加验证树与 (IR2) 的灵敏度矩，连有界首项亦不可能 | **证成（必要条件与受限排除）**。§11G–H；[固定阶延伸](stages/F1q_plateau.md) 及[独立复审](stages/M4_pass11_pivots.md)。$s$ 是在所有输入与正概率背景上取的单行枢轴数最大值；(IG8) 指辅助律 |
| T2.1a 全带一般树 | $H_0+\eta[1+\eta\ln(1/\varepsilon)]/\varepsilon\lesssim K^*\lesssim\mathcal U$，$\mathcal U$ 见 §0.2 | **证成**。Q5、R2、AF1；已给全部幂指数、极稀有端及固定差端的精确阶 |
| T2.1b 同时解去配对和列次数 | 一般树临界中带仍有缺口 | **未决**。有 [GP](stages/M2_envelope.md)、[GX](stages/M2_exponential.md) 的无列次数单向比较及 [KT](stages/M2_stationary.md)，并由 §15G [RB](stages/F2p_robust.md)（RB1–RB6）与 [HY](stages/F2p_hybrid.md)（HY1–HY10）锐化至精确常数 $K_*$、极限指数 $\delta\to 1/3$、广义尾部扩展及宏观活跃尺度 $\mu B\gg e^{-4h}$ 下的无小背景流混合下界；但 HY8–HY10 三元定量障碍证实单向/静态路线不足以闭合无限制临界带 |
| T2.2a 消去 $nt_*=o(B)$ | 无需在全体位置上支付 Hamming 或换回 $b$ 的成本 | **证成**。§4 N1–N5，按小事件双端付费；仍须从实际查询过程取得 N1 或其四端版本 |
| T2.2b 无配对且每字每列 $\le C_0 k$ | 对所有 $\eta>0,\tau\ge0$ 及固定 $C_0\ge1$ 匹配 AF1 | **证成**。§12–15 C0、C1–C5、W1–W9、四端不动点。全二元输入字的上界，非只在真律支撑内。已覆盖 $\eta<k^{-1/2}$、全部拉伸指数和 $\eta\sim e^{-cH_0}$ |
| T2.2c 完全无结构全带 | 未给匹配于 $\mathcal U$ 的一般反向或更好的构造 | **未决**，与 T2.1b 同一缺口（受 §15G HY8–HY10 三元障碍所限），非仅少一个取极限步骤 |
| T2.2d 取消部分列限制 | 保留全带及无预定配对。三个参照之一满足 (OF1)，或高复用位允许短访问，其余位满足 (SH2)；菜单须符合 (SH1) | **证成（受限类）**。§15A–15B；每组固定参数下允许 $E_W\sup_x N(x)=o(n)$，短访问不要求是路由前缀 |
| T2.2e 任意树条件方差 | 每向从真字经重抽核得 $Z$，按两向合计两倍的输出条件方差减原字条件方差。$B+q_0\le C[K/t+\Delta(t)_+]$ | **证成（必要条件）**。§15C (BR1)–(BR8)。用的是原边际下的条件方差；一般树未证明有适当时刻使差额足够小。另见 [HJ](stages/F2p_hjb.md)：有符号删行仅传递加权得分，HJ9 表明未抽中候选本位校准不足以排除带权得分 |
| T2.2f 静态分离 | 任意有限实验在 (ET1) 的小参量范围内，存在隐藏双射分布使带符号得分的热端点对数矩有正比例损失 | **证成（必要条件）**。§15D 及 [EO](stages/F2p_pulse.md)。多周期脉冲只排除任意固定条件表的普适估计，边际费用不小，不是更快的档案 |
| T2.2g 隐掩码端点 | 给定联合公标及 (NM1) 或 (MH2) 的转移和控制，得到双向矛盾所需的严格性 | **限定**。§15E–F，[逐行复审](stages/M4_pass10_critical.md)。[HX](stages/F2p_hx.md) 可换报告，未对所有自适应查询树证明投影损失界或冲突相关差界 |
| T2.2h 原律带权本位 | 单向后验试验，不限总激活上包络。在 (PX1) 下，$m=O(k)$ 得 $kK/B\gtrsim 1+u^{2/3}$，$m=O(k/(1+u))$ 得普通对数；一般 $m$ 见 (PX2) | **限定**。[GM](stages/F2p_geometric.md)、[PX](stages/F2p_progressive.md)、[独立逐行复审](stages/M4_pass11_critical.md)。本位及测试要可用，且须控制原律上本位过载行的激活质量；不推出任意双库结论 |
| T3.1 旧稿逐项及首项 | F1、Y1–25、Z1、D6；$n\Lambda\inf_M g_n=\ln n+O(1)$ | **证成**。§16–18 独立证明；[逐式审查](stages/finite_audit_review.md) 区分原论证、补全处与独立替代证明 |
| T3.2a 数值界 | $-9\le n\Lambda\inf_M g_n-\ln n\le2.7$ 对每个 $n\ge1$ | **证成**。FP、FT、FW，附定向区间覆盖。更窄的渐近区间见下表 |
| T3.2b 极限或振荡 | 原双库最优值的极限判别 | **未决**。§18C 的 FK2 泛函上确界不是原问题下确界；§18F 的 [KLO](stages/F3p_lower_opt.md) 下界（$>-2.1477265$）不匹配 [KCO](stages/F3p_clock_opt.md) 上界（$\le-1.4963138436$），且 KCO6 阐明尚无一般档案向连续核族的约化定理。单库问题及指定窄带构造存在可分离相位，但都不是原双库下确界的两个聚点 |

**验收总判定：未全部闭合。** 精确到本表各行的假设及量词，无从脚本数量推出一般定理的步骤。

## 二、对照第 121 章「逐项验收」

| 旧条目 | 当前判定 |
|---|---|
| 1 母问题、归一、极限次序 | **证成**。§0、FP1 给 $g_n>0$；固定 $k$ 先趋零时差为 $\delta_*$，反序为零。固定正松弛时可在独立源段重复同一档案；若端点无严格余量，与 FT 的严格可行长档案按任意小正比例拼接即可。每一问题上只用同一索引 |
| 2 双翻转、一至三读 | **证成**。E2 令 $t\to0$，两态概率为 $2\theta$ 和 $1-2\theta$；第一态为公平对的一次 $b$ 翻转，第二态为两独立偏置 $b$ 位，复制错率 $e_*<2b(1-b)$。内标志由幸存字自行识别。固定有限读深无改善由 Q5 而非旧稿猜想 |
| 3 AX14、一般访问 | **证成所求结论**，用 R3 替代，扩大至 $\delta_*-\gamma$。AR21、AW11 的附加条件未用。BO10/11 及原字等号见 SP，BO12 的较弱门槛随之成立，BO13 两项的阶分别达到。先在每对参数取字长子列再作对角线 |
| 4 临界：$\eta\le0$、U17、AF1、AH1 | **证成**。一读分界 E1；Q5 与 AF1 的幂夹逼；分区下界为逐字次数界的特例，故覆盖全部正改善量 |
| 4 AV2、AY5、AZ2 | **证成相应的阶或更强**。R2 对一般树涵盖前两项，W 覆盖全输入列限次；若只在真路径上限次，仍保留原 AZ2 窄区，不作假设偷换 |
| 4 BA1、BC1、BD1、BF1 | **原档**。对应预定表的窄幂带、表外至多 $k^\rho$ 的穿插、逐字限次区与预定区混合。未将一般树固定差定理错误用于趋零的差 |
| 4 BH1、BH5、BI12、BJ1 | **原档**。保留中心、批次覆盖和局部费用等限制，物理宽度不等于实际访问长度 |
| 4 BK26、BL16、BM19 | 对全字列限次的表和树，**证成更强的无配对结论**；不以此覆盖 BL16 的任意列次数情形 |
| 4 BN22、BP6 | **原档**。预定表无列限次仍需指定配对与 $z=\rho_0-6r_{\rm off}>0$；可变表仍需表号代价和加权次数。算法宽度不能单独替代上述假设 |
| 4 BQ2、BQ16 | **证成更强的全带版本**，以 C/W 取代 BQ6 的幂约束和 BQ16 末端选择。不再需要指定配对；没有从逐字限次推出无限次情形 |
| 5 Y18、位制及有限长度 | **证成**。用 $\log_2 n$ 归一时首项系数 $\ln2/\Lambda$；近优档案边际 KL、尺度熵、条件 KL 矩见 Y17–19 复核。$k=o(n)$ 无固定差由 SP3，覆盖 C3。Z12、Z18 的不等长阶梯余项为**原档**；R4–5 只需等块。分别封存可按单段 Y18 计，不能拿联合索引的半对数作孤立段的损失 |
| 5 N7、N8 | **限定**。指定构造及固定次序、幂阶和固定缺口的相位表示见 [NS](stages/M3_suffix.md)。不把 $3/2$ 次幂阶改写成已知的幂内首系数 |
| 6 同树中断 | **证成**。见 [IR](stages/M1_interrupt.md)，倍率 4 的上界和下界，后者含嵌入趋优档案。比较的是同一档案各预算单独最佳判决 |
| 7 合成接收 | **不适用**。本次不增加设备、信号、训练或采集任务，不推断外部评审通过 |

## 三、第 121 章「最窄的剩余任务」及反例边界

1. **一般常数。** $\tau=0$ 的分母 $2A\varepsilon$，$\tau\ge\varepsilon$ 时为 $2\Lambda\varepsilon$；中间随 $\tau/\varepsilon$ 变动。区分表、短路由、一般树。对固定正 $\tau$ 离临界端有阶定理，不报尖系数。
2. **一般临界。** Q4 排除 $kK=o(B)$；W 在逐字列界下排除 $kK=o(B\ln R)$。不对含高复用废查询的路径使用 AZ4 的小初值假设；不把 AG2 的全段、AH6 的不交记录或 BA6 的可换序性直接套到一般重叠。BB1、BB2、BD2、BG1、BI1 的配套见证仅否定指定推法，另见正文 T31–32。BK24、BN22 已覆盖的指定配对部分与任意档案分开列账。
3. **首项以后。** Y17 的尺度熵为 $o(1)$。在 FW、FT 的全长度区间以外，已交叉核查的渐近加强为
\[
 -2.1477265<\liminf R_n\le\limsup R_n\le-1.4963138436,\qquad R_n=n\Lambda\inf_M g_n-\ln n .
\]
这条补册加强的依据依次是 [有限翻转](stages/finite_audit_rank.md)、[处方及条带](stages/finite_audit_strips.md)、[互易定价](stages/finite_audit_reciprocal.md)、[密格分摊](stages/finite_audit_flow.md)、[相位平移](stages/finite_audit_shifted.md)、[投影窗口](stages/finite_audit_aperture.md)、[修订槽谱](stages/finite_audit_spectrum.md)、[联合槽尾 FQ](stages/finite_audit_joint.md)、[逐单元缺口 KZ](stages/F3p_cell.md)、[近置换 KR](stages/F3p_rigid.md)、[多对数加强 KG](stages/F3p_bootstrap.md)、[分别估计 KH](stages/F3p_template.md)、[互易条件方差 KD](stages/F3p_variance.md)、[逆存活计价 KI](stages/F3p_inverse.md)（[与 KD 的合用复核](stages/M4_pass10_finite.md)）及第 18F 章 [联合精细下界 KLO](stages/F3p_lower_opt.md)，以及上侧的 [基础构造](stages/finite_audit_upper.md)、[互补](stages/finite_audit_complement.md)、[混合优先级](stages/finite_audit_mixed.md)、[平移激活族 FK](stages/finite_audit_kernel.md)、[钟深重排 KC](stages/F3p_clock.md) 及第 18F 章 [一般有界微相位时钟优化 KCO](stages/F3p_clock_opt.md)。新上界严格越过原 FK 及 KC 的构造值。区间宽度严格小于 $0.6514126564$。[强度](stages/F3p_kernel.md)、[成对相位](stages/F3p_lattice.md)、[下包络](stages/F3p_envelope.md) 与 [Bayes 实现](stages/F3p_bayes.md) 只在指定族内处理相位。[独立锚计数 KE](stages/F3p_energy.md)、[删邻 KQ](stages/F3p_touch.md) 和 [有根簇 KA](stages/F3p_rooted.md) 仍限于单库极限场；KQ2 是附加条件。与 [单库严格振荡](stages/finite_audit_single.md) 及 [固定缺口相位](stages/M3_suffix.md) 不同。N8 的一个固定参数族中某些固定缺口无普通极限，未判定所有参数的幂内系数。

## 四、原子见证、CPU 复算、来源和优先权

* [M0](stages/M0.md) 及 [首次回执](records/M0_baseline.json) 固定归档边界。原 51 项由同一 Windows Python 运行，原输出按 LF 对照；不用 POSIX resource，不重建 PDF。原章从 price 到 anchors 的各程序逐例对照状态以 [现行回执](records/closure_verification.json) 的 baseline 数组为准，包含摘要和退出状态。旧运行机器的 CPU 记录不当成本次计时。
* 新证书按正文 §20 与各补册逐项配对；closure 数组及同名日志为准。数值常数的区间覆盖与仅核验有限实例的证书严格区别。不得把零退出解释为 Lean 证明或盲审。重建和复算命令见正文 §20。
* [第五轮复审](stages/M4_pass5.md) 分列 [常数](stages/M4_pass5_constant.md)、[临界](stages/M4_pass5_critical.md) 和 [有限长度](stages/M4_pass5_finite.md)。明确记录了未准入的取整估计、限定条件和替代式。
* [第六轮](stages/M4_pass6.md)：[整批与测率](stages/M4_pass6_batch.md)、[删边与单向比较](stages/M4_pass6_critical.md)、[有限长强度及单元](stages/M4_pass6_finite.md)。[第七轮](stages/M4_pass7.md)：[返还、针及方差](stages/M4_pass7_critical.md) 与 [同步及平滑](stages/M4_pass7_finite.md)。[第八轮](stages/M4_pass8.md)：[近置换、模板及方差](stages/M4_pass8_finite.md)、[有符号删行](stages/M4_pass8_critical.md)。[第九轮](stages/M4_pass9.md)：[独立锚和删邻](stages/M4_pass9_finite.md)、[静态分离和脉冲](stages/M4_pass9_critical.md)。[第十轮](stages/M4_pass10.md)：[有限与配对](stages/M4_pass10_finite.md)、[掩码与区间](stages/M4_pass10_critical.md)。[第十一轮](stages/M4_pass11.md)：[枢轴结构](stages/M4_pass11_pivots.md)、[逐行临界](stages/M4_pass11_critical.md)。[第十二轮总审](stages/M4_pass12.md)：[前沿 1（IB/IW/TN）](stages/M4_pass12_frontier1.md)、[前沿 2（RB/HY）](stages/M4_pass12_frontier2.md)、[前沿 3（KCO/KLO）](stages/M4_pass12_frontier3.md)。每一分册区分复核通过的结论、计算见证与不可推出之处。
* 来源为题供冻结档案，文献对照见正文 §21。不因有限检索主张全球优先，也未把原母稿周边的其他任务重新发起。
