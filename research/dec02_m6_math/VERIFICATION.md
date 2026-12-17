# 复现与形式化覆盖

## 1. 云端验证环境与复现命令

本目录全部 31 个 Lean 4 模块和 2 份有限穷举脚本均在 GitHub Actions `ubuntu-24.04` 环境中完成严格编译、公理审计、`leanchecker -v` 独立内核重放与有限交叉验证。

- **GitHub Actions 工作流**：[`.github/workflows/dec03-m6-lean-ci.yml`](../../.github/workflows/dec03-m6-lean-ci.yml)
- **核心证明 100% 通过运行记录**：[GitHub Actions Run #47010834131](https://github.com/20171806011/EM-FloatFormer/actions/runs/47010834131)（提交 `8489e37607bdd185f47906b048ecab740178134a`，耗时 3m54s，31/31 模块编译 + `leanchecker -v` 重放 + 全量有限穷举均通过）
- **Lean 工具链**：`leanprover/lean4:v4.36.0`（`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，与 [`lean-toolchain`](lean-toolchain) 一致）
- **Mathlib4 锁定版本**：`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **核验驱动**：[`verify_all.py`](verify_all.py)

在配置好 `LEAN_PATH="$MATHLIB_LP"` 与 Lean 4.36.0 的 Linux 环境中，从仓库根目录执行：

```bash
export LEAN_PATH="$MATHLIB_LP"
python3 -B research/dec02_m6_math/verify_all.py --record
```

[`verify_all.py`](verify_all.py) 强制执行以下门禁：
1. 对 `research/dec02_m6_math/*.lean` 剥离注释后静态审计，拒绝任何 `sorry`、`admit`、`native_decide`、`implemented_by`、`sorryAx`、`axiom` 或 `unsafe`。
2. 按拓扑依赖顺序，以 `lean -j 2 -DwarningAsError=true` 逐一编译全部 31 个模块至干净的临时 `.olean` 目录，并将任何编译器告警视为失败。
3. 核查每个模块的 `#print axioms` 输出，确认全部 140 条公开定理仅依赖 Lean 标准公理子集 `{propext, Classical.choice, Quot.sound}`（算例与构造性引理可零公理或更少）。
4. 对全部 31 个模块逐一运行独立内核重放器 `leanchecker -v <Module>`。
5. 以断言开启模式运行全部 `check_*.py` 有限检验脚本（`check_closure.py` 与 `check_thresholds.py`）。

云端完整产物已直接存档：
- [Lean 编译、公理与 `leanchecker -v` 完整输出（31 模块 / 140 条定理）](evidence/lean-axioms.txt)
- [有限穷举交叉检查完整输出](evidence/exhaustive.txt)

## 2. 全部 31 个 Lean 4.36.0 模块与 140 条已审定理覆盖表

| 模块 | 主题 | 已通过 `lean -DwarningAsError=true` + `leanchecker -v` + `#print axioms` 的公开定理 | 覆盖边界 |
|---|---|---|---|
| [ThresholdLower](ThresholdLower.lean) | 单比较器阈值下界 | `cuts_length`、`read_eq`、`grid_jumps_le`、`ordered_capacity` | 含早停、重复阈值、状态合并与不连续可达集；任意单调网格上按切点计跃迁数。 |
| [Capacity](Capacity.lean) | 单比较器容量闭式与反解 | `closedForm`、`inverse`、`noSlowdown`、`eightBitExamples`、`zeroState`、`finitePort` | 整数闭式、最小拍数反解、零状态、有限输出端口与 8 位算例（零公理验证）。 |
| [ThresholdUpper](ThresholdUpper.lean) | 单比较器可执行最优机 | `Machine.latency`、`state_val`、`scan_correct`、`bisect_correct`、`converter_correct`、`attain`、`toReader_correct`、`reader_attain` | 每条路径至多 $T$ 次比较，且编译到与下界同一 `Reader` 类型后输出完全一致。 |
| [OrderedADC](OrderedADC.lean) | 物理有序 ADC 充要条件 | `exactRanks`、`exactLatency`、`read_physical`、`physicalAttainment` | 任意有序类型与可重复输出标签；物理比较符合内部阈值秩语义。 |
| [PairCacheLower](PairCacheLower.lean) | 共享缓存双题下界 | `pair_lower`、`two_messages` | 有限双坐标迟到题逐点恢复下界，允许编码器任意混合与不连续消息单元。 |
| [PairCacheUpper](PairCacheUpper.lean) | 整除族匹配编码 | `selected_encode`、`shared_exact` | 源对共享 `Fin (g*g)` 缓存，按迟到题号选块并仅靠保持样值比较恢复 `Fin (2^w)` 码。 |
| [PairFrontier](PairFrontier.lean) | 四预算联合前沿 | `finite_lower`、`exact`、`dyadic` | 同一 `Feasible` 谓词下给出任意编码下界、整除族与偶数持久位精确前沿。 |
| [FourCodes](FourCodes.lean) | 4 码 3 消息小反例 | `threeMessages`、`notTwoMessages` | 证明 3 条消息可行、2 条消息不可行的显式证书。 |
| [NonDivisiblePair](NonDivisiblePair.lean) | 任意非整除尺寸充要定理 | `row_bound`、`cyclic`、`exact_cover`、`feasible_iff`、`first_strip` | 给出 $q=\lceil D/C\rceil$、$N_*=\lceil Dq/C\rceil$ 的行计数下界、循环覆盖构造、双向机器转换与第一非整除带精确公式。 |
| [ParallelADC](ParallelADC.lean) | $k$ 路并行比较容量 | `closedForm`、`cuts_length`、`read_eq`、`grid_jumps_by_list`、`grid_jumps_le`、`bankFactorization`、`rankIndex_monotone`、`converter_correct`、`exactRanks` | 每拍 $k$ 路无序/可重复比较、含部分饱和层闭式、阈值字典分解与可执行最优 `converter`。 |
| [ArithmeticRamp](ArithmeticRamp.lean) | 零状态 $k$ 路算术斜坡 | `arithmetic_ramp`、`zero_state_optimal` | 无阈值/分支查找表的算术斜坡读出 $\min(x,Tk)$ 及其在 $s=0$ 下的容量最优性 $C_k(0,T)=Tk+1$。 |
| [RomAndSlope](RomAndSlope.lean) | 物理斜率量化与鲁棒可分性 | `slope_cover`、`slope_bounded`、`slope_radius_sharp`、`quantized_held_error`、`rail_attains`、`robust_cut_iff`、`robust_binary_iff`、`robust_packing` | $[-A,A]$ 上 $2^{w_a}$ 级中点斜率舍入误差 $A/2^{w_a}$、端点取等、逐拍扰动包络 $E$ 与闭区间鲁棒可分性充要式。 |
| [ReaderCalibration](ReaderCalibration.lean) | 有限阈值字典与余量运行 | `exact_rom`、`margin_run` | 有限 $R$ 字阈值字典精确容量 $\min(C_k,R+1,2^w)$ 与逐拍时变扰动下轨迹不变性。 |
| [OutputWord](OutputWord.lean) | 代数最近邻与输出字下界 | `nearest_le_left`、`nearest_le_right`、`interval_cost_identity`、`cube_tangent`、`cell_tangent`、`sum_tangent`、`partition_lower`、`midpoint_layout`、`midpoint_attains` | 任意有序域上的最近邻划分、三次原函数差恒等式与等宽中点码本最优性。 |
| [RealContinuumM6](RealContinuumM6.lean) | 实数 Voronoi 与连续 MSE | `nearest_spec`、`cell_partition`、`cell_ordConnected`、`measurableSet_cell`、`integral_cell_error`、`nearest_mse_lower`、`decoder_mse_lower`、`output_word_mse_lower`、`midpoint_mse_exact` | 在实轴勒贝格测度下证明 Voronoi 单元可测与区间性、任意有限码本 $\mathrm{MSE}\ge 1/(12n^2)$ 及中点取等。 |
| [GaussianBins](GaussianBins.lean) | 高斯观测下 ADC 风险与扰动 | `gaussian_mse_eq_sum`、`gaussian_mass_eq_pdf`、`bin_eq_off_bands`、`gaussian_bin_change_le`、`quantized_slope_droop_change`、`gaussian_mse_perturbation` | 真实高斯测度下含双侧无界尾部的精确 MSE 分解、切点带概率上界与斜率/保持扰动 MSE 增量界。 |
| [GaussianCache](GaussianCache.lean) | 独立均匀端点高斯缓存界 | `gaussian_mse_ge_sq_bias`、`gaussian_cache_endpoint` | 结合高斯偏置平方下界与实轴 Voronoi 下界给出单端点缓存下界。 |
| [GaussianRisk](GaussianRisk.lean) | 双题风险耦合与 Markov 聚合 | `reader_step`、`collision_mass`、`gaussian_adc_lower` | 读出器到有限阶梯表的归约、共享编码双题 Markov 质量下界 $1/2$ 与固定噪声管界聚合。 |
| [RidgeCollision](RidgeCollision.lean) | 原 Stage 8 倾斜源与几何碰撞 | `fixed_answers`、`finite_answers`、`equalSlopeVolume`、`mixedSlopeVolume`、`unsheared_volume`、`unsheared_equal`、`unsheared_mixed`、`tiltedSource_le`、`tiltedSource_univ` | $[0,\log 2]^2\times[0,1]$ 上密度 $\exp(u+v)$ 归一性、密度上界 4、保测切变与同/异斜率体积界。 |
| [HostFrontier](HostFrontier.lean) | 宿主协议前沿入口 | `Protocol.mixed`、`Protocol.sqrt_of_frozen` | 完整 `Protocol` 结构体上的无条件异斜率界与从固定噪声管界到 $Nr^2\sqrt J$ 前沿的归约。 |
| [OscillatoryKernel](OscillatoryKernel.lean) | 一维振荡积分通用工具 | `kernel_ibp`、`kernel_ibp_twice`、`first_derivative_bound`、`second_derivative_bound` | 复值勒贝格区间积分的一次/二次分部积分、一阶导变差界与加权 van der Corput 二阶导界。 |
| [Stage8Kernel](Stage8Kernel.lean) | Stage 8 显式窗口振荡核 | `window_dominates`、`uniform_bound`、`high_frequency`、`low_frequency`、`frequency_envelope`、`low_frequency_div` | $[-1,2]$ 上平滑多项式窗对源区间的主控性、一致界 243、高频 $O(|\omega|^{-1/2})$ 界与非驻相锥 $O(|\omega|^{-2})$ 界。 |
| [FrequencyEnvelope](FrequencyEnvelope.lean) | 三段频率包络与可积性 | `profile_integral`、`profile_low`、`profile_mid`、`profile_high` | 构造对称无奇点包络函数并证明 $\int_{\mathbb{R}} \mathrm{profile}(J,t)\,dt \le 12\sqrt J$。 |
| [SmallBallFourier](SmallBallFourier.lean) | 特征函数 $L^1$ 小球概率界 | `small_ball` | 借助辅助中心高斯核证明 $\mu(\{|f|\le e\}) \le 2e\int |\widehat{\mu_f}(t)|\,dt$。 |
| [ProjectedSource](ProjectedSource.lean) | 加权平面投影 | `project` | 两次保测切变分离 $z$ 纤维，给出因子 $2e$ 与有限加权测度 `planeLaw` 上的二维小球归约。 |
| [RidgeFourier](RidgeFourier.lean) | 岭函数傅里叶切片与 Parseval | `continuous_correlation`、`correlation_inverse`、`parseval_square_of_integrable`、`slice`、`integrable_spectrum_square`、`parseval_square`、`integrable_spectrum`、`slice_bounded` | 有界 $L^1$ 几乎处处连续函数（含不连续阶梯）的普通傅里叶 $L^2$ 可积性、Parseval 等式与无谱侧前提切片恒等式。 |
| [StepFourierBase](StepFourierBase.lean) | 阶梯函数平移能量与 dyadic 谱尾 | `translation_energy`、`fourier_increment`、`shell_of_plancherel`、`tail_of_plancherel`、`step_tail_of_plancherel`、`regular_windowStep`、`window_tail_of_plancherel` | 任意无间距约束切点集的平移差分能量 $8|ts||h|$、四分之一波长壳估计与加窗阶梯谱尾 $4(|ts|+2)/B$。 |
| [StepFourier](StepFourier.lean) | 实例化无假设阶梯谱尾 | `shell_energy`、`tail_energy`、`step_tail`、`window_tail`、`ordinary_plancherel` | 以 `RidgeFourier.parseval_square` 消去 `SquareLaw` 前提，得到无额外假设的阶梯谱尾界。 |
| [SpectralSplit](SpectralSplit.lean) | 空间频率截断分解 | `constant_pos`、`of_energy`、`window_bound` | 在 $|\omega|/[2(1+2\pi D)]$ 处切分空间频率（统一覆盖零斜率差与双符号频率），得到显式常数 $C(D,S)\cdot\mathrm{profile}(J,\omega)$。 |
| [ReaderSpectrum](ReaderSpectrum.lean) | 读出特征函数傅里叶恒等式 | `shifted_step`、`spectrum_identity` | 将加权投影平面上的特征函数精确写成两加窗 ADC 互功率谱与 `Stage8Kernel.K` 的积分。 |
| [GaussianClosure](GaussianClosure.lean) | 原 M6 高斯缓存前沿终结定理 | `endpoint_volume`、`cache_frontier` | 无任何几何或傅里叶前提的端到端定理：对任意 `HostFrontier.Protocol`，双端点高斯 MSE $\le r^2$ 必满足 $N r^2 \sqrt{\min(C_k(s,T), R+1)} \ge \frac{1}{3072\,\mathrm{constA}(A)}$。 |

## 3. 独立有限穷举交叉检查

除 Lean 内核证明外，两份独立 Python 脚本在云端 CI 中执行了无随机采样的精确穷举核查（完整输出见 [`evidence/exhaustive.txt`](evidence/exhaustive.txt)）：

- **[`check_closure.py`](check_closure.py)**：
  - 循环覆盖证人：检验 `2,144` 组 $(D,C)$ 参数对（$1\le D\le 64, 1\le C\le D+1$），含 `1,494` 处相对面积下界的严格改进；并在 $D\le 4$ 与 $C<D\le 2C$ 区间核对精确最优值。
  - 并行有限字长 ROM：穷举 `1,554` 组 $(k,H,T,n,R,w)$ 配置的任意状态合并动态规划，加 `54` 组无界 ROM 边界（含部分饱和层）检验。
  - 并行搜索树、部分饱和层与算术斜坡：前向构造 `100` 个 $(k,s,T)$ 程序（含 $(2,2,3)\mapsto 17$）并逐秩执行全部 `1,600` 个输入秩。
  - 有符号斜率 DAC 与逐拍扰动：用 `fractions.Fraction` 精确验证 `9,207` 组有理点误差包络及 `7` 组端点等号取等。
- **[`check_thresholds.py`](check_thresholds.py)**：
  - `15` 组 $(H,T)$（$H\in\{1,2,4\}, T\in 0..4$）全状态合并动态规划边界扫描。
  - `1,682` 张表、`49,044` 个整数 ADC/标签查表检验（覆盖 $s=0..4, T=0..7$、不等宽分箱、重复阈值、非二次幂）。
  - $D\in\{2,3,4\}$、$1\le K\le D$ 全部非连续投影矩形的最小覆盖搜索与双题逐点编译验证。

## 4. 边界说明

本次已将连续实轴 Voronoi MSE 下界、真实高斯测度下的扰动界以及原 Stage 8 倾斜源双端点高斯缓存前沿 $N r^2 \sqrt{\min(C_k(s,T),R+1)} \ge c(A)$ 完整端到端纳入 Lean 4.36.0 内核与 `leanchecker -v` 验证，不存在书面桥接缺口。物理访存延迟、硬件电路能耗、以及真实射频录制数据集上的实测误差与时延仍属于实验测量范畴，不在形式化证明覆盖范围内。
