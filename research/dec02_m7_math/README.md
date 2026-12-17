# M7 · 共享缓存选窗的最坏收益与单窗验证

训练时冻结编码器、每个缓存值和题号的选窗表，以及逐题预选的固定窗。每条记录只有一个缓存，题号在编码后给出，两策略每次都只读一个未来窗。文中的增益是路由相对训练冻结预选多答对的**净题数**，准确率差等于净题数除以记录数与题数的乘积。所有交换都移动整条记录上的潜在结果，保留同一包内各题的关联。

## 实录结果

Stage 8A 的结果文件和 Stage 9A 的输入清单给出了同一个 OFDM 文件的 SHA-256。用 Stage 9A 固定版本的读取器、训练和编码规则，从原始记录恢复每包的缓存位和六个潜在正确位。OFDM 的训练段为 [0,340)，测试段为 [502,742)，相邻两个 TTI 组成一条记录。120 包共 360 题，一位路由答对 332 题，训练预选答对 326 题，测评集逐题事后择优固定窗答对 335 题。交换优化的比较对象始终是训练预选。

每折先核对冻结码本、各题各动作的全部六格计数以及正确数，再按稳定 ID 对照公开的 32 条缓存与裁判记录。每个半径都保存最小和最大净题数。第一个使下端点非正的半径表示严格正优势首次可能消失。第一个使下端点为负的半径表示已有严格反转见证。若原配对增益为负，保持负号应看**上端点**。分母、两个方向的阈值、所有整数半径及对偶价格均可从同一份证书读取，并已全部编入 Lean 内核定理证书（11 个完整折与 11 个 32 条子面板，共 22 份面板、66 条 `counts` / `primal` / `dual` 定理）。[完整证书](full_joint.json) · [重放与证书生成程序](check_full120_joint.py) · [面板审计引理](PanelAudit.lean) · [全 22 面板内核证书](PanelCertificates.lean)

**完整 OFDM 面板的严格正优势可以承受两对整体交换。** 第三对可以打平，第四对可以使预选领先。下表各格为净答对题数区间。两对交换时，逐题边际端点相加会给出 −1，而真实共同交换的最低值是 +2。

| 至多交换对数 | 全 120 包，三题整体 / 360 | 归档 32 包，三题整体 / 96 |
|---:|---:|---:|
| 0 | [6, 6] | [3, 3] |
| 1 | [4, 9] | [2, 4] |
| 2 | [2, 11] | [1, 4] |
| 3 | [0, 13] | [0, 4] |
| 4 | [−2, 14] | [0, 4] |
| 5 | [−4, 15] | [0, 4] |
| 6 | [−6, 16] | [0, 4] |
| 充分大的半径 | [−7, 16] | [0, 4] |

其余完整折沿用相同评分规则。表中“首次可打破原符号”对正增益取首个 $L_k\le0$，对负增益取首个 $U_k\ge0$；原始平局分别报告首个能离开零的半径或“始终平局”。净题数分母均为 $3N$。部分 32 条子面板甚至与所属全折的初始符号不同，证书分别保存两者。

| 完整折 | 包数 | 路由 / 预选正确数 | 初始净题数 | 首次可打破原符号 | 饱和区间 |
|---|---:|---:|---:|---|---:|
| OFDM | 120 | 332 / 326 | +6 | 3 | [−7, 16] |
| Pluto | 560 | 1680 / 1680 | 0 | 始终平局 | [0, 0] |
| CTTC 2450，SNR 0 | 472 | 1008 / 1020 | −12 | 2 | [−142, 116] |
| CTTC 2450，SNR 10 | 472 | 1188 / 1193 | −5 | 3 | [−35, 21] |
| CTTC 2450，SNR 20 | 472 | 1191 / 1190 | +1 | 1 | [−11, 9] |
| CTTC 433，SNR 0 | 531 | 1383 / 1389 | −6 | 2 | [−74, 76] |
| CTTC 433，SNR 10 | 472 | 1409 / 1406 | +3 | 2 | [−4, 9] |
| CTTC 433，SNR 20 | 531 | 1593 / 1593 | 0 | 始终平局 | [0, 0] |
| CTTC 708，SNR 0 | 472 | 862 / 862 | 0 | 1 | [−130, 161] |
| CTTC 708，SNR 10 | 472 | 1372 / 1368 | +4 | 1 | [−21, 19] |
| CTTC 708，SNR 20 | 472 | 1416 / 1416 | 0 | 始终平局 | [0, 0] |

## 一般多箱的精确优化

设第 $i$ 条记录的原箱为 $o_i$，目的箱为 $d_i\in\{0,\ldots,m-1\}$。每条记录的权重 $w_i(d)$ 是在**同一个**目的箱上计入所有题的路由减固定窗效用。目的箱容量必须等于原箱容量。对切口 $j$，向右越过它的记录数为 $c_j=\sum_i{\bf1}\{o_i\le j<d_i\}$。容量守恒给出相同的向左跨越数。一对相邻箱记录交换消耗一个单位，跨越多个切口的移动按其经过的切口计费。

定义 $\tau_i(d)=\sum_j{\bf1}\{o_i\le j<d\}$。设 $v$ 为剩余容量，$b$ 为剩余预算。最小值满足

$$
F(i,v,b)=\min_{d:\,v_d>0,\ \tau_i(d)\le b}
\{w_i(d)+F(i+1,v-e_d,b-\tau_i(d))\}.
$$

最大值将 min 换为 max。空尾且容量清零时值为零，无解的分支跳过。Lean 以可用箱位的列表表示容量，每步取出一个位置，证明切口守恒（`total_crossings`、`balanced_cuts`）及动态规划返回的两个端点均可达且包住每个完整可行运输方案（`bellman_exact`）。实现给出纯函数递推，相同状态可以缓存。层状状态图上的下界势满足每条可行边的 Bellman 不等式，上界势满足反向不等式，最优后缀值本身就是取等的势，从而在一般多箱共享缓存情形下建立精确强对偶（`optimal_dual`、`strong_duality`）。三箱三题例子在预算 0、1、2 时最大净题数分别为 0、1、3，最后一个由三条记录循环换箱达到（`three_bin_cycle`）。[MultiShared.lean](MultiShared.lean)

### 二箱的可核验证书

记 $W_i=w_i(1)-w_i(0)$，原净题数为 $g$。将箱 1 的权重降序排列为 $h_j$，箱 0 的权重升序排列为 $l_j$。至多交换 $k$ 对的最坏下降量为 $\sum_{j\le \min(k,n_0,n_1)}(h_j-l_j)_+$。按上述次序取正差就是达到该端点的匹配。将权重取负得到最大升幅，超过较小箱容量后端点保持不变。

对于任意整数价格 $a\ge b$，任意合法匹配的下降量均不超过

$$
k(a-b)+\sum_{h\in H}(h-a)_+ + \sum_{l\in L}(b-l)_+ .
$$

每个半径的原始匹配与对偶价格给出相同值（`curve_get`、`loss_le_dual`、`frontier_exact`）。JSON 的价格行按“起始半径、$a$、$b$”记录，沿用至下一行之前，上端使用取负后的权重。为使全 11 折大面板在内核中无 `native_decide` 可归约核验，`PanelAudit.lean` 证明线性扫描快速曲线与排序前沿全等（`fastCurve_eq_curve`）以及分段对偶的仿射一致性（`dual_affine`），`PanelCertificates.lean` 据此逐面板机械证明全部 11 个完整折与 11 个 32 条子面板的计数、原始边界与对偶价格完全闭合。每一折的完整记录用十六进制字节按原序保存，第六位（从零数）为缓存位，第 $2q+a$ 位为题 $q$ 取动作 $a$ 的正确位。因此可以从文件重建具体达到端点的包编号，同分按原序破平局。旧的单题六格结果和 32 条 OFDM 对照仍单独复算。[Shared.lean](Shared.lean) · [PanelAudit.lean](PanelAudit.lean) · [PanelCertificates.lean](PanelCertificates.lean) · [单题六格](panel.json) · [原 32 条面板](shared_panel.json)

## 重数偏移与导频长尾

设校准重数为 $a_t$，测试分配 $x$ 的重数为 $h_t(x)$，两批总大小均为 $N$。留下同类型可以配对的副本后，需替换的副本数精确为

$$
N-\sum_t\min(a_t,h_t(x))=\tfrac12\sum_t|a_t-h_t(x)|.
$$

约束此数至多 $\Delta$ 等价于经验 TV 至多 $\Delta/N$（$N>0$）。允许未见类型时，把其完整效用向量加入允许集合，对应的校准重数取零；需要事先规定其可取效用。保持测试端观测到的每行缓存不变。

给定 $x$，允许的局部边取跨界费用 $v_i(x)$，有界噪声下不可能的边赋费用 $k+1$。从全部费用之和中减去最大的至多 $r$ 项，剩余费用至多 $k$ 是精确可行条件（`trim_exact`）。它等价于存在至多 $r$ 条豁免行，其余行全部满足相容边条件与局部预算（`clean_iff`、`mem_worlds`）。尾部行可以从任意距离进入，不能把一条长距离移动当成一次相邻交换。令 $\mathcal W$ 为同时满足重数偏移（`multiplicity_identity`、`shift_iff`）及此截尾局部条件（`mem_worlds`）的完整分配集合。非空时精确下界是 $\min_{x\in\mathcal W}\sum_i w_i(x_i)$，最坏下降量是参考得分减去该值，且有单个完整分配达到（`sharp_drop`、`shifted_sharp_drop`）。两个预算作用于同一分配，避免把分别来自不同分配的极端下降量相加。空集合表示观测与规定模型冲突。[ShiftAndSubGaussian.lean](ShiftAndSubGaussian.lean)

若局部指派已经固定，而且每个被替换行的得分下限 $l_i$ 可以彼此独立地达到，还有一个闭式。记局部得分为 $u_i$，至多 $\Delta$ 行替换、另有至多 $r$ 行尾部干扰时，精确下降量为最大的至多 $\Delta+r$ 个 $u_i-l_i$ 之和（`split_edit_budget`、`sharp_free_edits`）。取出相应记录并分给两个预算即得到见证。带固定重数或联合响应约束的面板应使用上面的完整分配优化。

若每个导频误差均满足以零为中心的次高斯 MGF 界，参数为 $\sigma_p^2>0$，给定 $\eta\ge0$，设 $p=\min\{1,2e^{-\eta^2/(2\sigma_p^2)}\}$，$B=\#\{i:|e_i|>\eta\}$。单行两侧尾概率至多 $p$（`two_sided`）。对独立导频和任意 $t\ge0$（`flag_mgf`、`pilot_count`），

$$
\Pr(B>r)\le e^{-t(r+1)}[1+p(e^t-1)]^N .
$$

这里允许不同的边际分布。任意相关的导频仍有 $\Pr(B>r)\le Np/(r+1)$（`pilot_count_arbitrary`）。选定使适用的右端至多 $\alpha$ 的参数，当重数、干净行相容性和局部费用假设成立时，揭晓前算出的下界以至少 $1-\alpha$ 的概率覆盖整批实际收益（`gain_confidence`）。覆盖概率是对导频批次取的。要对特定观察到的缓存条件化，需要另行建立条件噪声模型。

## 单窗部署、置信区间与停止

在路由与预选分歧时，独立公平掷币决定执行哪一臂。路由被执行且答对，或预选被执行且答错，记 $W=1$。令 $D$ 表示策略分歧，日志得分 $U=D(2W-1)$。一致例得零，每个分歧例得 $+1$ 或 $-1$，即使两个潜在动作恰好同对或同错。评分只需所选窗的真实标签。设 $s=\Pr(D=1)$，则 $G=E[U]$ 是真实策略差，$E[U^2]=s$。对 $N>0$ 个独立同分布记录，

$$
\operatorname{Var}(\bar U)=\frac{s-G^2}{N}
=\frac{s(1-\gamma^2)+s(1-s)\gamma^2}{N},\qquad G=s\gamma .
$$

对只满足 $|U|\le1$ 及 $E[U^2]\le s$ 的评分，第一式的分子改为 $E[U^2]-G^2$，方差相应有上界（`recorded_score`、`variance_decomposition`、`variance_mean`、`logged_variance`）。经典的两世界例子保留了相同的历史、每臂正确率及未标注日志分布，但实际增益分别为 $+1/4$ 和 $-1/4$。现场结论需要随机执行记录及评分端标签。[OneWindow.lean](OneWindow.lean) · [OneWindowStats.lean](OneWindowStats.lean)

令 $S_N=\sum_iU_i$，$V_N=\sum_iU_i^2$ 即观测到的分歧数。对预先选定的 $0<t\le1/2$，以至少 $1-\alpha$ 的概率（`bernstein`、`empirical_bernstein`），

$$
G\ \ge\ S_N/N-\{2tV_N+\log(1/\alpha)/t\}/N .
$$

将 $U$ 取负给出另一端。双侧区间可给每侧分配 $\alpha/2$。乘法过程每项为 $\exp(t(U_i-G)-2t^2U_i^2)$，独立记录下其条件期望因子至多一（`empirical_betting_factor`）。任意预设有限观察期限内，乘积从一开始，任一时刻首次达到 $1/\alpha$ 的概率至多 $\alpha$（`stopping_bound`、`anytime_empirical`），因此可根据日志提前停止。若利用数据挑选多个 $t$，需要给各值分配错误概率或预先混合。

当 $G=s\gamma>0$ 时，用经验均值符号判断，错判概率至多 $\exp(-Ns\gamma^2/4)$（`sign_error`、`sign_sample_budget`）。反向用同一结论。对分歧率均为 $s$、条件优势分别为 $\pm\gamma$ 的两个三点分布（`ternary_moments`），任何随机化判决（`ancillary_test`）若在两世界的错误率都至多 $\alpha$，则在 $0<\gamma\le1/2$ 时必须满足（`two_point_minimax`、`minimax_sample_budget`）

$$
N\ \ge\ \frac{\log((1-\alpha)^2/\alpha)}{8s\gamma^2}.
$$

这给出小 $\alpha$ 下匹配的 $\log(1/\alpha)/(s\gamma^2)$ 量级（精确 $1/s$ 极小极大逆界）。$s=0$ 时两策略一致，$G=0$。若只有会话之间独立同分布，允许会话内所有记录任意相关。对同一会话内固定凸权的均值，绝对值仍至多一，二阶矩仍至多会话内各项的共同上界 $s$，可把集中界中的 $N$ 换为独立会话数（`block_concentration`）。相同会话长度和等权时，该目标也就是逐记录平均。

## 复现与形式化边界

固定版本为 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。Ubuntu 24.04 工作流取回所有归档分支，按实际 import 获得预编译依赖，按拓扑顺序以 `--trust=0 -DwarningAsError=true` 编译全部 11 个本地 Lean 模块，并由 `leanchecker -v` 逐模块内核回放。严格模式同时核对全部 11 份公理输出文件（全部 155 条定理严格落于标准公理子集 `{propext, Classical.choice, Quot.sound}`，零 `sorry` / `admit` / `native_decide` / `implemented_by` / `sorryAx` / 自定义 `axiom`）、4 个数值验证程序以及 `verification.txt`。[工作流](../../.github/workflows/dec03-m7-lean-ci.yml) · [跨平台验证器](verify_all.py) · [内核与数值核验记录](verification.txt)

| 模块 | 覆盖内容 | 公理审计定理数 | 源码 / 公理记录 |
|---|---|---:|---|
| `Assignment` | 原始指派枚举、精确上下界与漂移鲁棒正性 | 8 | [Assignment.lean](Assignment.lean) · [axioms](Assignment.axioms.txt) |
| `Pilot` | 切口流恒等式、双向跨越平衡与可观测导频预算 | 6 | [Pilot.lean](Pilot.lean) · [axioms](Pilot.axioms.txt) |
| `Quantized` | 量化噪声相容性与 2 / 5 单位旧案例 | 3 | [Quantized.lean](Quantized.lean) · [axioms](Quantized.axioms.txt) |
| `Exchange` | 有标配对交换、边际守恒、最优/最坏前沿与事后固定窗 | 15 | [Exchange.lean](Exchange.lean) · [axioms](Exchange.axioms.txt) |
| `Shared` | 二箱共享缓存交换恒等式与 32 包 OFDM 精确区间 | 8 | [Shared.lean](Shared.lean) · [axioms](Shared.axioms.txt) |
| `MultiShared` | 一般多箱切口守恒、Bellman 精确前沿、强对偶、三箱循环与二箱对偶价 | 9 | [MultiShared.lean](MultiShared.lean) · [axioms](MultiShared.axioms.txt) |
| `PanelAudit` | 线性扫描前沿等价性（`fastCurve_eq_curve`）与分段对偶仿射性（`dual_affine`） | 2 | [PanelAudit.lean](PanelAudit.lean) · [axioms](PanelAudit.axioms.txt) |
| `PanelCertificates` | 全部 11 个完整折 + 11 个 32 条子面板的计数、原始与对偶证书 | 66 | [PanelCertificates.lean](PanelCertificates.lean) · [axioms](PanelCertificates.axioms.txt) |
| `ShiftAndSubGaussian` | 经验 TV / 重数偏移、截尾可行集精确下界、次高斯导频尾与整批置信界 | 15 | [ShiftAndSubGaussian.lean](ShiftAndSubGaussian.lean) · [axioms](ShiftAndSubGaussian.axioms.txt) |
| `OneWindow` | 单窗随机化无偏性与同日志异增益两世界不可辨识例 | 7 | [OneWindow.lean](OneWindow.lean) · [axioms](OneWindow.axioms.txt) |
| `OneWindowStats` | 方差分解、经验 Bernstein、任意时刻停时置信界、会话块集中与 $1/s$ 极小极大逆界 | 16 | [OneWindowStats.lean](OneWindowStats.lean) · [axioms](OneWindowStats.axioms.txt) |

分支推送会自动在严格核验模式下编译回放全部 11 个 Lean 模块（155 条定理），从原始 OFDM 网格重放全部 120 包，从证书中重算其余各折，并核对全部旧算例。云端全量内核闭环与公理记录已通过 GitHub Actions 验证，全录制重放（`raw_replay=true`）读取 OFDM、Pluto 与 CTTC 公开文件并校验固定 SHA-256。[云端内核闭环通过运行 (Run 47004964062)](https://github.com/20171806011/EM-FloatFormer/actions/runs/47004964062) · [全录制重放日志 (Run 47000443391)](https://github.com/20171806011/EM-FloatFormer/actions/runs/47000443391/job/143891285760)

在工作流的仓库检出目录中，以下命令分别执行离散证书核验和完整内核回放。后一条使用工作流导出的 `MATHLIB_LP`。要从已准备好的原始数据根目录重新生成两个证书文件，可执行 `python3 -B check_full120_joint.py --regenerate --data-root "$DATA_ROOT"`。

```sh
git fetch --no-tags origin '+refs/heads/*:refs/remotes/origin/*'
cd research/dec02_m7_math
python3 -B check_full120_joint.py --check
./verify.sh
```

数据档案与证明之间的接口分为三部分。公开字节的 SHA-256、原始信号处理、码本复算和逐 ID 对照由 Python 完成。Lean 的具体算例覆盖进入证书的离散数据、整行原始端点与对偶端点。概率定理需要各自写明的移位半径、误差模型或会话独立性；一次录制本身不能估计新采集的这些参数。旧六模板案例仍可复现，导频半径 2 时净题数区间为 [1,3]，半径 5 时为 [−1,3]。[Assignment](Assignment.lean) · [Pilot](Pilot.lean) · [Quantized](Quantized.lean) · [Exchange](Exchange.lean)
