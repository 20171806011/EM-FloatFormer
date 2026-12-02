# M8 · 从有限观测辨识记忆首次失效的位置

**在一个有限面板上，能否确定记忆的有效期，取决于不同年龄的错误能否来自同一组物理采集。** 我们证明了一个可计算的充要条件。在四次采集、三次后续观测、至多一条采集谱系的代理真值有误时，两份面板每个年龄都分别有 4、2、2 次代理成功。一份允许记忆在三个年龄全部达标，另一份已经能排除这种可能。只保存逐年龄准确率，会丢掉作出这一区分所需的证据。

这里的有效期是**指定任务在预先登记的离散观测网格上第一次跌破门槛的位置**。以下分别给出其精确可达集合、点估计的最优误差，以及补充哪些独立真值可以消除歧义。定理针对有限面板，无需假设状态单调老化或接收噪声为高斯分布。

## 与远端已有证据的关系

2026-12-02 开工时用 Git fetch 取得原仓全部 79 个远端分支头，核对分支名、相关提交标题和下列内容。独立分支从当时的 `main`（`26174d0`）建立。

| 已有材料 | 本题沿用的结论与边界 |
|---|---|
| [固定 M8（e2a7a42），定理 4、5](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M8_MEMORY_TRADEOFF.md) · [总索引](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md) | 在给定有效相关曲线和预算时已有归档策略交叉点，指数衰减给出相应时间表达式。高斯信号与参考噪声可混淆，特定附加坐标或星座假设可以恢复来源辨识。 |
| [独立 P3（ba41132），定理 2](https://github.com/20171806011/EM-FloatFormer/blob/ba4113269fd99ec1b9e9b62990af301597d69f64/research/postconflict_and_lifetime/THEORY.md#L125-L226) | 已有配对高斯块的有限样本门控、未知信号功率的双点反例、匹配噪声保护带的校正，也已区分振荡条件下的多个可用时段。本轮新增的是跨年龄共享错误来源时的联合可达集与最小真值审计。 |
| [Stage 8A 构造（8171911）](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/results/results_8a1.json#L2102-L2112) · [Stage 9A 保留面板（ec55c0e）](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/REFERENCES.md#L37-L59) | Pluto 与 CTTC 的受控参考构造中，四阶与协方差 AUC 分别为 0.9583、0.5186。天然保留面板的 341 个四联来自 9 次采集，多个配对共享锚。综合读出“紧邻对远时”的双向 AUC 为 0.4898、0.5120。时间标签没有给出逐窗传播状态真值。 |
| [AGY2 会话层级（e5f63b5）](https://github.com/20171806011/EM-FloatFormer/blob/e5f63b5de7bc89be6b58672ea5d52919f3617019/research/calibration_and_attribution/THEORY.md) · [观测写入算子（330c452）](https://github.com/20171806011/EM-FloatFormer/blob/330c452f9d0c7e4f237b981796f853c7df2bf5af/research/observation_to_operator/README.md) | 会话内重复与跨会话误差已有层级分析。真实 Wi-Fi 算子回放含一次录制的三种模式，其留出频点与包可以检验该录制内的预测。 |

## 被辨识的量与观测接口

固定写入器、冻结的每条录制记忆、稍后才揭示的题目或题目评分协议，以及成功门槛。例如，先从旧录制写入记忆，后给出预测问题。将预测与外部记录的接收状态比较，误差在规定容差内记 1。同一条录制的各年龄和题目共用写入结果。换任务、评分准则或门槛时要重新定义目标。

- 取 $S$ 条有来源标识、等权的物理采集谱系，行号从 0 开始。每行按相同的 $T$ 个预定年龄评分，年龄顺序已知，间距可以不等。同一原始采集的切窗、数字回放、重复载荷或共享锚派生项应保留其来源关系。每个谱系每个年龄按事先规定的规则得到一个二值评分。
- $Y_{ij}$ 是可见的代理评分，可能用了来源不明的参考或邻窗信息。$X_{ij}$ 是同一问题用外部真值裁决时的成功位。独立真值指真值的取得途径独立于造成代理错误的过程。例如，要验证设备是否切换模式，可以用与接收端代理独立产生的带时标状态日志裁决同一事件。盲目替换为另一场次的数据会改变被评分的事件。
- 无法信任的整行集合 $B$ 属于已声明的集合族 $\mathcal B$。只要求 $i\notin B$ 时 $X_{ij}=Y_{ij}$ 对所有 $j$ 成立。在 $B$ 内允许任意参考混合、邻窗污染和时间相关性。主要情形是 $|B|\le k$，即**在任一年龄发生过评分错误的谱系，取并集后至多有 $k$ 条**。每个年龄各自至多错 $k$ 行并不能推出此条件。若一个泄漏源可影响多行，应在 $\mathcal B$ 中允许整个受影响行集。它的范围需要物理接线、来源日志或审计支持。
- 取门槛 $1\le q\le S$，定义 $H(X)=\min\bigl(\{j:\sum_i X_{ij}<q\}\cup\{T\}\bigr)$。$H=0$ 表示首个测试点已经失效，$H=T$ 表示所有测试点通过、观测在此截止。门槛取等时通过。轨迹可以失效后恢复。

目标是这些**已指定谱系**上的任务寿命。下界中的观察者持有 $Y$、行身份、年龄与所声明的限制。若完整 I/Q、来源分离模型或独立传感器能进一步限制 $X$，应将这种证据纳入可行世界。网格点之间也可以失效后恢复，因此仅凭这张表连相邻两个测试时间之间的连续首次失效都无法定位。

## 定理一 · 可达寿命的充要条件

对给定来源集合 $B$，令

```math
L_j(B)=\sum_{i\notin B}Y_{ij},\qquad U_j(B)=L_j(B)+|B|.
```

对任意 $0\le h\le T$，有

```math
h\in\mathcal H(Y)\ \Longleftrightarrow
\exists B\in\mathcal B:
\left(\forall j<h,\ U_j(B)\ge q\right)
\ \land
\left(\forall j<T,\ j=h\Rightarrow L_j(B)<q\right).
```

其中 $j$ 遍历面板列。右端最后一项只在 $h<T$ 时读取第 $h$ 列。必要性来自每列真实成功数都在 $[L_j,U_j]$ 内。充分性给出一张具体真值表。沿用同一个 $B$，在它的行内把 $h$ 之前的位设为 1，从 $h$ 起设为 0，行外复制 $Y$。这张表实现所有要求，因而每个保留的 $h$ 都有见证，每个排除的 $h$ 都不可能。对 $|B|\le k$ 的可执行求解器枚举有限掩码并过滤，成员关系已与定理逐项证明等价。[形式化判据](Sharp.lean) · [可执行求解器](Solver.lean)

只剩一个候选值时可以统一精确回答。若 $k=S$ 且 $1\le q\le S$，同一个代理面板允许 $0,\ldots,T$ 中的每个值。重复读取同一个面板不会区分这些世界。若必须返回点估计，设可达集合两端为 $l,u$，按相差的网格位置数评分。报告 $l+\lfloor(u-l)/2\rfloor$ 的最坏绝对误差恰为 $\lceil(u-l)/2\rceil$。对任何整数报告，两个可达端点中总有一个至少离它这么远。点估计允许落在集合的空隙，报告完整集合可保留这一信息。[无限制反例](TruthDesign.lean) · [点估计上下界](Estimate.lean)

### 三个可复核的四行反例

每个三位串是一条采集在三个年龄的代理评分。以下均取 $q=3,k=1$。

| 观测到的四行 | 逐列成功数 | 精确可达 $H$ |
|---|---|---|
| `100, 100, 111, 111` | (4, 2, 2) | {1, 2, 3} |
| `101, 101, 110, 110` | (4, 2, 2) | {1, 2} |
| `000, 011, 101, 111` | (2, 2, 3) | {0, 1, 3} |

第一组只需纠正第 0 行即可同时补足后两个年龄。第二组在后两列投 0 的行互不相交，要同时补足至少得改两行。第三组若想让前两列均通过，只能改第 0 行。它在第三列本来就为 0，无法把已有的三个成功降到门槛以下。这排除了 $H=2$。三个集合均由 Lean 的 `by decide` 直接归约，并由独立 Python 枚举所有潜在真值表复核。[内核实例](Solver.lean) · [穷举输出](CHECKS.txt)

## 定理二 · 独立真值应该测在哪些行

假设一次审计返回选中谱系各年龄的准确成功位。对一般 $k$，预选行集 $A$ 足以对**所有可能的审计答复**精确恢复 $H$，当且仅当每对寿命不同的可行世界，都在 $A$ 内至少一行的某个年龄给出不同的真值。若存在未分开的两个世界，代理和全部已选观测均相同，任何统一读出都得给出同一答复。反向取任一与审计结果一致的可行世界，它的寿命即为统一答复。[判别与读出等价性](TruthDesign.lean)

**当 $k=1$ 时，唯一的最小预选审计集有显式公式。** 令 $h_0=H(Y)$，$c_j=\sum_i Y_{ij}$。取以下两类行的并集 $P$。

1. 在某个 $j<h_0$ 且 $c_j=q$ 的列，选出 $Y_{ij}=1$ 的所有行。
2. 若 $h_0<T$ 且 $c_{h_0}=q-1$，再选出首个失败列中 $Y_{i h_0}=0$ 的所有行。

每个入选行都有只翻转一个格子就改变寿命的见证，漏查任一行会留下两种一致的答复。反过来，若真实寿命不同于代理寿命，唯一有错的行必在 $P$。核实该行的整个轨迹后，其余行已经由预算确定。所以预选集合 $A$ 足够的充要条件是 $P\subseteq A$。这给出了预选、等成本、整行审计的匹配上下界。实际查到错误行后，自适应审计可以提前停止。[逐格见证](PivotColumns.lean) · [完整等价定理 minimal_audit](TruthDesign.lean)

对第一组反例，必须预选第 0、1 行。如果第 0 行的外部真值为 `110`，当场就能确定 $H=2$。如果该行确为 `100`，三种寿命仍都可能。再核实第 1 行也为 `100` 后只剩 $H=1$。一般地，已核实的行中若有 $d_A$ 行与代理不符，先按真值修补、固定这些行，再用 $k-d_A$ 检查其余行，仍得精确集合。若 $d_A>k$，可行集合为空，观测否证了预算。[修补恒等式](Audit.lean) · [修补后的联合判据 audited_sharp](TruthDesign.lean)

## 没有已知错误预算时，随机真值审计能保证什么

在固定 $S$ 行中预先均匀、无放回选出 $r$ 个**不同来源行**，检查它们的完整真值轨迹。预先选定 $k<S$。只有零发现才签发“错误行至多 $k$”的证书。有发现时这条规则不发证。总体实际有 $d$ 个错误行时，恰有 $\binom{S-d}{r}$ 个无发现样本，总样本数为 $\binom Sr$（$0\le r\le S$）。因此在所有 $d>k$ 的面板中，

```math
\max_{d>k}\Pr(\text{错发预算证书})
=\frac{\binom{S-k-1}{r}}{\binom Sr}.
```

$d=k+1$ 达到上界。若零发现时据此发布 $\mathcal H_k(Y)$，错误排除真实寿命的概率也至多为该值。具体面板的寿命错排率可以更小。这是对抽样设计的事前保证。给定已经观察到“零发现”后的错误后验概率，还需要关于 $d$ 的分布假设。该计数是经典超几何抽样的零发现项，本轮将它接到了寿命可达集的错排事件。[抽样空间与达界证明](Sampling.lean) · [寿命错排定理 omission_count](TruthDesign.lean) · [有限总体超几何公式](https://www.stat.ethz.ch/CRAN/web/packages/samplingbook/vignettes/Sprop-remarks.html)

例如 $S=30,k=3$，要求错发率至多 5%。查 14 行时最坏概率是 $52/783$，查 15 行时为 $13/261$，15 是这条规则达标的最小样本数。数值由整数二项式系数直接复算。重复播放已经抽中的波形没有提供独立真值。即使采用有放回的随机行号设计，命中同一行时也返回同一条固定真轨迹，零发现概率为 $((S-d)/S)^r$。[确定性复算](verify.py) · [保存输出](CHECKS.txt)

## Lean 覆盖与复现

| 结论 | 经内核检查的入口 |
|---|---|
| 首失效定义、上下界、共同掩码与双向见证 | [Sharp.lean](Sharp.lean) 中的 `lifetime_spec`、`lifetime_unique`、`fixed_mask_iff`、`sharp_lifetime` |
| 返回集合恰等于可行真值集合，三份有限反例 | [Solver.lean](Solver.lean) 中的 `mem_candidates_iff`、`aligned_values`、`disjoint_values`、`hole_values` |
| 网格索引上绝对误差的点估计与端点下界 | [Estimate.lean](Estimate.lean) 中的 `candidate_endpoints`、`minimax_grid_error` |
| 单行改变寿命的充要条件、只改一格的必要观测见证 | [PivotColumns.lean](PivotColumns.lean) 中的 `single_row_pivot_iff`、`pivot_one_cell` |
| 行距离与掩码等价，补测前、补测后精确可辨识性 | [Audit.lean](Audit.lean) 中的 `distance_split`、`audit_consistent_iff`。[TruthDesign.lean](TruthDesign.lean) 中的 `distance_iff_mask`、`identifies_iff_hits`、`minimal_audit`、`unrestricted_horizon`、`audited_sharp` |
| 两种抽样空间、错误预算概率分子与达界、寿命错排上界 | [Sampling.lean](Sampling.lean) 中的 `zero_findings`、`zero_findings_distinct`、`distinct_bound_attained`、`first_d_bad`、`distinct_level`。[TruthDesign.lean](TruthDesign.lean) 中的 `omission_count` |

需要 Python 3.10+ 和 Lean 4.19.0。只使用 Lean 的 Std 和 Python 标准库。从本目录运行以下入口。使用 elan 时本目录的 `lean-toolchain` 会选中版本。使用解压的官方包时，可追加 `--lean /path/to/lean` 指定二进制。[Lean 4.19.0 发行版](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

```sh
python3 reproduce.py
```

脚本新建临时构建目录，逐模块以 `lean -DwarningAsError=true -o` 编译，将每条定理的公理输出与留档比较，并另起 Python 进程从真值表暴力枚举作交叉检查。本轮 7 个模块共 57 条定理，全部通过。本地实跑使用 Linux x86_64，Lean commit `6caaee842e94`，Python 3.12.14。保存的输出含逐模块命令与每条 `#print axioms` 原文。Python 的小面板核对覆盖空网格、零预算、阈值取等、右删失和审计预算被否证。[构建入口](reproduce.py) · [完整内核审计](LEAN_CHECK.txt) · [数值复核](CHECKS.txt)

**尚未解决的物理问题。** 本轮没有从原始 I/Q 验证采集谱系、估出未知泄漏的传播范围，或测得外部审计器的误标率。若附加物理规律限制行内状态转移，上述可行集合仍是包含真值的外部界限，达界需要重新证明。若外部审计也受同一参考污染，则审计等式的输入条件不满足。将结果推广到新会话、连续时间、未登记的问题族或原 M8 的最优缓存策略交叉时间，需要相应的新观测或结构假设。这些推断没有纳入 Lean 定理，本轮新增的数值例均为有限数学构造。
