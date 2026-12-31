## 20　如何复核结论

### 20.1　精确验证矩阵

在工作区根目录按以下顺序运行。脚本只用 Python 标准库，所有计算证书启用断言。首行从各章源稿重建本册；若只作只读比对，在其后加 `--check`。第二行会把验证输出写入工作目录下的 records，原档不变。

```powershell
python -B -S -X utf8 closure_work/repro/build_monograph.py
python -B -S -X utf8 closure_work/repro/run_all_closure.py
```

下表中脚本省略 `repro/check_` 及 `.py`。T 编号与补册常数核查中的 C 同号，区别于正文第 13–15 章的 C 编号。正文用的精确系数、有限代数和通式的低维见证分别列出；后两类不是任意维度或极限交换的机器证明。

| 对象 | 脚本 | 检验性质 |
|---|---|---|
| 第 0 章 | primer | 熵根包围、投影与链式乘积、细分奇偶和中央二项递推 |
| E | scalar_curve | 根、二阶系数、变分价格及两向恒等式 |
| S | scalar_constants, scalar_projection, scalar_recovery | 单点全区间不等式、颜色、投影、选列与二值差分 |
| B、N | scalar_u11, transfer | 小批次、相反方向和同侧重抽的区别、改判与双射 |
| Q | clock | 整数停时、条件核、末端路径 |
| AF、R | scalar_af, bridge | 对称倾斜、后验重加权、格点和指数尺度 |
| T1–T10 | constant_flow, constant_sequential, constant_chain, constant_thin | 带标记流、交错揭示、针的熵及共同记录 |
| T11–T18 | constant_tables | 删除势、费用、链权与重复选表 |
| T75–T81 | constant_numeric | 坏列的连续价格、分离试验与有理区间余量 |
| T99–T110 | constant_screen, constant_static, constant_needle, constant_return | 重放柱、互信息针、逐位投影、同箱逆核和访问互斥 |
| T111–T119 | constant_screened, constant_list | 低载荷筛选、抽签、可变长度标签和候选计数 |
| BA、PC、PF | batch, f1p_concentration, f1p_full, a6b_cross | 整批门、过载覆盖、条件投影流与邻端失配 |
| GT | template_scale, a10t_cross | 双向条件费用、分侧估计与带符号访问 |
| IQ、IP | f1q_inverse, a11p_inverse, f1q_plateau, a11p_plateau | 翻转逆算、强制币、槽平均和真实预读 |
| IG、IR | f1q_gibbs, a11p_gibbs, f1q_private, a11p_private | 边差压力、重新分配、私有枢轴、逐行费用 |
| IB、IW、TN | f1q_bellman, a12p_bellman, f1q_weak, a12p_weak, f1q_numeric_push, a12p_numeric | 变分余额重放、正式观察半数测试、动态全实轴网格及 > 0.00005835 区间推进 |
| C、W | scalar_critical_flow, scalar_critical_full, scalar_critical_pair, scalar_projection | 路径、抽样、代理、四端加权、不动点所需有限关系和指数余量 |
| OF、SH、BR | f2p_overflow, f2p_short, f2p_bridge, a6c_cross, a7c_cross | 删边、菜单信息、双臂独立返还及条件方差 |
| ET、EO | f2p_endpoint, f2p_pulse, a9c_endpoint, a9c_pulse | 反排、热核对数矩与分块脉冲的常数及网格 |
| NM、MH 与 HX | f2p_masked, a10c_masked, f2p_mh, a10c_mh, f2p_hx, a10c_hx | 末端投影、公标、冲突项与小稀有系数 |
| RB、HY | f2p_robust, a12c_robust, f2p_hybrid, a12c_hybrid | 后选抽签投影锐常数、特征线极限指数、KT–RB6 配对及三元定量障碍 |
| GM、PX 单向附录 | f2p_gm, a11c_gm, f2p_progressive, a11c_progressive | 几何标记、重列反删、预读、齐次逼近、红蓝净压 |
| 单向及后选附录 | envelope, exponential, stationary, palette, f2p_greedy, f2p_empirical, f2p_cap, f2p_cap_entropy, pins, f2p_doob | 正权重放、名单、钉位互信息及条件流 |
| FP、FT、FW | finite_atoms, finite_constants, finite_successive, finite_uniform | 后验、同距链、短长度全列举、连续矩形覆盖、正部压力 |
| FU、FC、FM1、FL1、FK | finite_upper, finite_complement, finite_mixed, finite_shifted, finite_kernel | 双格换测度、相位组、时钟、核平移、欧拉常数与区间判定 |
| FQ 及数学附录 | finite_rank, finite_strips, finite_reciprocal, finite_flow, finite_shifted, finite_aperture, finite_spectrum, f3p_round, finite_joint | 处方、秩价、重排、三色槽尾、舍入修正及逐相位线性规划 |
| KX、KL、KO、KB、KC | f3p_kernel, f3p_lattice, f3p_envelope, f3p_bayes, f3p_clock, a6f_cross | 一致强度、两奇偶层、相位、真实判决及钟深谐波 |
| KZ、KV、KP | f3p_cell, f3p_sync, f3p_probe, a6f_cross, a7f_cross | 平移基准、计数消元、截断及平滑测试 |
| 单库附录 KE、KQ、KA | finite_single, finite_anchor, finite_palm, finite_balanced, f3p_energy, f3p_touch, a9f_energy, a9f_touch, f3p_rooted, a10f_rooted | 独立锚、固定身份路径、删邻和有根簇 |
| KI 与 KD | f3p_inverse, a10f_inverse, inverse_mix | 联合倾斜、逆存活与条件折扣合用 |
| KCO 与 KLO | f3p_clock_opt, a12f_clock_opt, f3p_lower_opt, a12f_lower_opt | 相匹配微相位时钟优化、精细扫描线与分段凹包络联合界 (-2.1477265, -1.4963138436] |
| KR、KG、KH、KD | f3p_rigid, f3p_bootstrap, f3p_template, f3p_variance, a8f_cross, a8f_variance | 有符号配对、条件投影消元、全域多项式包围 |
| HJ | f2p_hjb, a8c_hjb | 删行方程、重放和不能直接去权的例子 |
| T31、T32 | constant_antichain | 奇偶律、交集和强制删除反例 |
| SP1–SP5 | sparse | 隐藏短树与冻结标签的边、首次访问与双位逆矩阵 |
| 版本与复算 | review84, monograph, run_all_closure（总控） | 旧 84 号核验点、归档清单、命令顺序与逐例记录 |

原 51 项按归档的作业序列单独运行。原始清单的逐文件核验在复算前、后各做一次；新证书按文件名自动发现。每份日志对照时只统一换行，不对数值取容差。旧脚本中个别诊断自身使用浮点容差；原样复现不等于证明其为精确算术。正文未以这些诊断代替不等式证明。汇总包括各程序和输出的 SHA-256、解释器版本、逐项返回值及基线比对结果，见 [总回执](records/closure_verification.json)。逐项证明范围、补册和余下问题见 [验收矩阵](ACCEPTANCE_MATRIX.md)。

### 20.2　边界和补册

* 首项下界中的预定表不能换成实际经过的一条路径。第 19 章给出失效的具体漂移估计；它不是严格节省查询预算的档案。
* 第 14 章对消息取符号条件均值，对低后验行取平方，再把未钉位上的逆流投影回全部位置。其中逐字上界用于负荷、方差和路径重放，不能删除而沿用同一估计。见另附的 [不限制列次数但有总激活上界的单向试验](stages/M2_envelope.md) 和 [指数矩放宽](stages/M2_exponential.md)；此处不以相应附加条件主张一般档案的结论。
* 第 15A、15B 章给出两类满足更弱条件的双库结论，第 15C、15D 章的必要条件对任意树成立。第 15E、15F 章保留投影损失或带符号冲突项。[小稀有系数](stages/F2p_hx.md) 允许另选 B2 的有限报告，不能强加给任一预先选定的报告。[稀疏针](stages/P2_pins.md) 是 W 论证的内部加强；[有条件的返还流](stages/F2p_doob.md)、[单向平稳检验](stages/M2_stationary.md)、[正名单](stages/P2_palette.md)、[经验选择](stages/F2p_empirical.md)、[逐步选择](stages/F2p_greedy.md)、[上限势](stages/F2p_cap.md)及[熵修正](stages/F2p_cap_entropy.md)各有适用条件。[几何标记](stages/F2p_geometric.md) 的正激活有费用；把奇数奖励缩放后调用引理时取 $0<\alpha\le 2$ 并重选标记率。[渐进预读](stages/F2p_progressive.md) 给出不要求总激活上包络的单向下界。记 $B$ 为原律平均总幅度、$K$ 为两张表的费用和、$N_i$ 为原路径中访问本位 $i$ 的行数。若原律得分至少 $\alpha B$，且 $N_i>m$ 的本位上平均总幅度不超过 $\alpha B/4$，令 $\beta=m/k,\ u=\ln_+(k/(1+\ln(n/B)))$，则
\[
 \frac{kK}B\gtrsim_{\nu,\alpha}1+
 \min\{u,(u^2/\beta)^{1/3},u^2/[\beta\ln^2(e+\beta)]\}.
\]
特别地，$m=O(k)$ 给对数的三分之二幂，$m=O(k/(1+u))$ 给一次对数。该结论仍需已知本位和对应的单向后验得分。

* [有符号删行](stages/F2p_hjb.md) HJ 把加权得分传递到 $kt_f\to\infty,\ kt_f=o(\ln R)$ 的尺度；即使所有未抽中候选本位精确校准，带权得分也可能保留正比例。
* [旧稿有限长度逐项核查](stages/finite_audit_review.md) 对应 F、Y、Z、D 的原式；第 16–18 章给出独立主证明。[指定窄带档案的末段](stages/M3_suffix.md) 与 [同一树可中断问题](stages/M1_interrupt.md) 另列，避免把指定档案结论与遍历任意档案的最优值混淆。
* 另一个易混淆的层次是[单库](stages/finite_audit_single.md)的极限场：[可逆路径](stages/finite_audit_anchor.md)、[独立锚](stages/finite_audit_palm.md)和[平衡比较](stages/finite_audit_balanced.md)是[计数恒等式 KE](stages/F3p_energy.md)、[删邻比较 KQ](stages/F3p_touch.md)与[有根簇 KA](stages/F3p_rooted.md)的前件。独立锚不代表所有不同标签元组。KQ2 是附加假设，并非双库收敛性定理。
* 第 11B 章的低载荷条件并非对所有档案都成立的已知事实。第 11C 章不要求末端补读使用预定表，但要求仅由本段产生的双向低剩余熵标签，不能在补读后才产生这张标签。第 11D 章不要求分段，但须有整批表示及覆盖；仅有总访问量上界不能保证这一点。第 11E 章的失配见证可以在相邻字，其前一版抽稀形式见 [PC](stages/F1p_concentration.md)。第 11F 章两张估计不同，给隐藏端的处方只供证明，不能作为原判决程序的免费输入。第 11G 章的翻转试验还可推至[任意固定阶](stages/F1q_plateau.md)；其中列数均按期望计，不允许把扰动阶数直接换成随长度增加。第 11H 章的负得分估计在辅助分布上，不是原字结论。第 11I 章的变分余额 `IB` 仅强制平均常数级单行散度（`(IB9)`），且多行依次运行时须逐次更新背景并重置比较律；第 11J 章的 `IW` 要求按给定背景全校准小阶且依赖 `Y` 之屏蔽会触发非零 `(IW11)` 协方差余项，而 `(TN4)`（`> 0.00005835`）及 `(TN8)` 三重障碍表明 `T1.2b` 仍未闭合。
* 第 15G 章的鲁棒投影与静态开机 `RB` 在小 $\beta$ 精度及 $\zeta=1$ 时仍须控制 $\beta\ln 2$ 与末端小背景费 $M_{t_f}$；`HY1–HY6` 给出无条件锐常数 $K_*$ 与极限指数 $\delta\to 1/3$，而 `HY7` 联合下界须满足广义尾部与宏观活跃尺度 $\mu B\gg e^{-4h}$，且 `HY8–HY10` 三元定量障碍证实无列次数上限的临界中带（`T2.1b / T2.2c`）必须结合双库边际与两臂对称性，当前仍未闭合。
* 第 18F 章的 `KCO` 与 `KLO` 仅将双库渐近聚点区间严格收紧至 $(-2.1477265, -1.4963138436]$（宽度 $0.6514126564$），未建立一般档案向连续核族的约化，亦未判定最优余项 $\lim_{n\to\infty} R_n$ 收敛或振荡（`T3.2b` 仍未决）。
* 此处列出的首项、上下界和反例不等于三个开放问题都已解决。具体仍欠的证明是：任意树的首项比较、无列约束的全临界精确阶、以及双库最优余项的收敛性判别。
