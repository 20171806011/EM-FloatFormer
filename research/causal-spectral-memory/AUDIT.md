# 边界、固定快照与复算

## 一　这份结果与已有研究的交界

仓库为 [20171806011/EM-FloatFormer](https://github.com/20171806011/EM-FloatFormer)。2026-12-12 UTC 在动手前检索了相关分支和指定固定提交。04:04 左右重取定点资料时，分支搜索共返回 574 个名称。04:32 至 04:34 再检索得到 577 个名称，并核对以下七个分支头仍为指定值。分支搜索会随并发工作变化，计数是分时分页结果。[SOURCES.tsv](SOURCES.tsv)记录实际读取的 58 个研究分支与 main，列出提交、路径、Git blob 标识和标题。同一提交取多份文件时分行记录。main 在本次读取时为 [26174d029899674a6e0844bcbc3f8ab0b060073e](https://github.com/20171806011/EM-FloatFormer/commit/26174d029899674a6e0844bcbc3f8ab0b060073e)。未修改仓库、创建提交或发布结果。

| 固定材料 | 分支 | SHA |
|---|---|---|
| [A　部分时钟](https://github.com/20171806011/EM-FloatFormer/blob/291275cd0a46083406a007974639ba32011b1bc1/research/causal-rotation-partial-clock/README.md) | research/causal-rotation-partial-clock | 291275cd0a46083406a007974639ba32011b1bc1 |
| [B　随机时钟](https://github.com/20171806011/EM-FloatFormer/blob/7fc10f5ea4d7a7ea255b9e369e71d76363a13de1/research/causal-rotation-random-clock/README.md) | research/causal-rotation-random-clock | 7fc10f5ea4d7a7ea255b9e369e71d76363a13de1 |
| [C　主动取证](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/README.md) | research/causal-active-evidence-amplification | b58ea39b663e0f4e091f55098d44ae30c7ecda95 |
| [二元回声门](https://github.com/20171806011/EM-FloatFormer/blob/5acbe4d872d136f8fde60bbd1682a63a322c4bbf/research/causal-binary-echo-gate/README.md) | research/causal-binary-echo-gate | 5acbe4d872d136f8fde60bbd1682a63a322c4bbf |
| [置换标定缓存](https://github.com/20171806011/EM-FloatFormer/blob/d738009bb16d5db5be8aa5deec3f82a5f820f38c/research/causal-permutation-calibration-cache/README.md) | research/causal-permutation-calibration-cache | d738009bb16d5db5be8aa5deec3f82a5f820f38c |
| [一步交换漂移](https://github.com/20171806011/EM-FloatFormer/blob/43cacb3f8d1366cc92fc02f1fa4771a6dd907396/research/causal-one-swap-drift-evidence/README.md) | research/causal-one-swap-drift-evidence | 43cacb3f8d1366cc92fc02f1fa4771a6dd907396 |
| [全局随机带](https://github.com/20171806011/EM-FloatFormer/blob/0ebd674ba05a0255d745c8fcb110b187f6672fec/research/causal-global-random-tape/README.md) | research/causal-global-random-tape | 0ebd674ba05a0255d745c8fcb110b187f6672fec |

**去重边界。** 读取以上七份主说明、创新几何的产品与写入分册、C 的模型和几何等分册，并针对下列相关分支核对接口和主结论。表内其他文件用于筛查，不代表已逐行复审全部仓库证明。

1. [总体问题](https://github.com/20171806011/EM-FloatFormer/blob/1037a579361b7e57f76b57c55f20b9e962b0e7a9/research/universal-causal-sufficiency/README.md)、[后揭任务](https://github.com/20171806011/EM-FloatFormer/blob/760f31d2169ed6422af63f161b1cdc3b208e0345/research/late_query_cache/PROOF.md)、[封闭覆盖](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md)已经明确了同权限参照、共享任务及可递归写入的必要性。本包沿用这些约束，目标是在有结构的连续核上只从实验和任务推出容量，免去对所有控制器定价。
2. [M2 观测窗](https://github.com/20171806011/EM-FloatFormer/blob/d9c258150e65574220e931d6f1bca099fd0832d0/research/m2_window_recovery/README.md)讨论一次有噪测量怎样找回旧锚，[M3 移动查询](https://github.com/20171806011/EM-FloatFormer/blob/d3d29779c25919564745e6175ad31b8271d06589/research/dec10_m3_arbitrary_refinement/README.md)研究曲线查询尺度与任意细分。这里的输入是任意长全支持流，停止时优化连续探头，写完读数才揭题。没有把本结果当作那些曲线临界常数或一般可测协议指数的解答。
3. [innovation-geometry](https://github.com/20171806011/EM-FloatFormer/blob/a811ea1de38d2fd17ae35481d21d3d2a16c50ee4/research/causal-sufficiency-innovation-geometry/README.md)给出截断仿射创新与有界测量误差下的直径递推，并研究耦合维度和写入边。[加权流](https://github.com/20171806011/EM-FloatFormer/blob/bed8f552ebfb10ca8655f390244bd838de5ec3f5/research/causal-weighted-stream/README.md)和 [labelled-lifting](https://github.com/20171806011/EM-FloatFormer/blob/57610a26d04eceb02ede23976440285c6e2d71e1/research/causal-labelled-lifting/README.md)已经展示单次割与在线更新的差距。本文使用实解析有限测试和加权收缩直接在任务的几何像上实现。光滑反例把可延迟读出的多列计数嵌入固定的一维仿射收缩流，再加一维独立流，证明共同日期上相乘的下界。第一脉冲的三角数公式按全部可辨年龄共享的总名字数计价。
4. [C](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/README.md)按有限实验的联合律、整策略价值与资源约束研究主动取证和合并代价。此处是一次连续单位命令、线性相关矩与平方损失下的细化。正的相对谱隙使最优操作可由一个低秩矩阵表示，且误差双边控制实际任意探头与两张回答表。这个双边界与无限时域的测试长度保证共同给出两个阶段容量。
5. [延迟传感器选择](https://github.com/20171806011/EM-FloatFormer/blob/c0c9d23830a58e463d1682c5cd892688d5a44cb1/research/causal-sufficiency-clock-geometry/README.md)已有高阶对数修正，使用一次旧缓存、按公开日期询问和相位参考。[光滑物理投影反例](https://github.com/20171806011/EM-FloatFormer/blob/c30b3f28e22da9e68257a8749e83b5574cbc0440/research/dec09_m5_smooth_obstruction/README.md)给出一次首读后共享题目的多元障碍。本包的重点是严格收缩、所有长度、逐步改写，光滑类的失败在可免费读时钟时仍存在。没有把“光滑模型里出现对数项”单独列为贡献。
6. 旋转、二元回声、置换和漂移的固定结果各有不同的实验或时序。后续检索还见到[承诺域随机带](https://github.com/20171806011/EM-FloatFormer/blob/00b87bc9a7a1f52c10a0a5e6976bf1d5b22a24e5/research/causal-global-tape-promised-gap/README.md)、[平衡切口随机带](https://github.com/20171806011/EM-FloatFormer/blob/8c7e24d2cb58ff4cbca8903a311e7a85675eceae/research/causal-global-tape-balanced/README.md)及[证据时长与能耗](https://github.com/20171806011/EM-FloatFormer/blob/943d939861575313627f421b95977f3c1257c755/research/causal-evidence-clock-energy/README.md)。本文未分析随机带、读数时长控制或公开数据实验。运行仅用 CPU，不需要训练或 GPU。

### 外部理论对照

* [Pola、Girard 与 Tabuada](https://arxiv.org/abs/0706.0246) 在增量稳定下构造近似双模拟的符号模型。本包复用了“递推误差受收缩控制”这一思路，另需从实际测量的后悔损失反推同名历史必须接近，并在任务可识别的坐标上定价。
* [Sontag 的有限时间多项式可观测性](https://epubs.siam.org/doi/10.1137/0317011)提供用有限代数信息研究观察等价的背景。这里需长度与精度无关的**相对距离**估计。书面论证用解析延拓、Noether 局部环、贝尔纲定理与截尾吸收，分别注明了已形式化的部分。
* [Subramanian 等人的近似信息态](https://jmlr.org/papers/v23/20-1165.html)为部分观测下的近似规划和学习提供相关框架。此处成本是最坏合法词的额外风险与有限持久名字，在明确定义的实验类内给必要性和可实现性。
* [Wang 的确定性近似计数下界](https://arxiv.org/abs/2406.12149)说明普通计数本身有较强流式障碍。本文不声称新发现了这一现象。给出的直接证明需要计入年龄、共同日期、独立数位以及任意非对称读数回答，其中起步时间由可见重置词产生。其他解析基础与滤波参考见[解析性证明](ANALYTIC.md)。

以上为定点研究对照，未作穷尽式优先权判断。

## 二　Lean 究竟证明了什么

包中有 26 个证明模块，共 193 个具名 theorem，另有只负责导入的 [Replay](Replay.lean)。每个 theorem 都在同一个文件底部按源顺序输出公理。数字是声明数，并不意味着 193 条独立科研主张。

| 模块及声明数 | 直接验证的部分 | 仍用书面步骤连接的部分 |
|---|---|---|
| [Kernel](Kernel.lean) 9、[Signals](Signals.lean) 9、[Regret](Regret.lean) 8、[Modes](Modes.lean) 8 | 有限真值联合概率与风险、单位命令的秩一外积、双侧后悔界、零损失合并、从线性主方向与正交余项构造信道、分模式能量算术 | 由具体矩阵奇异值分解选首轴，模式的边缘化和横向拼接，读后名如何按可见性共用 |
| [Trace](Trace.lean) 9、[Horizon](Horizon.lean) 11、[Tail](Tail.lean) 3、[After](After.lean) 7 | 任意实际机器的同名下界，有限窗口等于全后缀，代表误差归纳，近似遗忘界，双回答字典的必要性与在线实现 | 由有限维倍增把半径常数转换为有界位差，枚举可达网格的有效性 |
| [LocalGerms](LocalGerms.lean) 5、[Window](Window.lean) 4、[Synthesis](Synthesis.lean) 6 | 抽象局部环上的有限生成，经贝尔纲定理得到一致界，紧性、稠密近似与误差吸收，有限证书，闭包与双字典的总装 | 共同复管、全纯级数收敛、具体收敛幂级数 Noether 环及其代表、分块 $\ell^1$ 实例、首谱投影解析性和量词消去 |
| [Actuator](Actuator.lean) 13、[Digits](Digits.lean) 5、[Sphere](Sphere.lean) 7 | 后验标量化、同词收缩与分离、幅度上下界、正滤波导数行估计、耦合数位双射及精确计数、球面距离、第一脉冲常数 | 实物核的条件概率建模，全域对数比坐标收缩，Cantor 覆盖与各个指数的代入 |
| [Sharp](Sharp.lean) 6、[Tables](Tables.lean) 7 | 七组容量限制、端点强制中点、四种带符号幅度、7 名和 9 名表的整数核验及全词风险界 | 七块从有限历史到端点的极限，实探头归一化与表内二次式的对应 |
| [OneBit](OneBit.lean) 11、[Pin](Pin.lean) 8、[PlateTable](PlateTable.lean) 12 | 二元写入的全控制器风险下限、角度与幅度裕量、连续段长度的误差及和式、端点固定和近端冲突、11 名及 13 名表的代数端点和全词不变量 | 末尾串中哪些位可省，串上计数和式的组合解释，闭包点及其反射，物理输出到原始二次式 |
| [Counters](Counters.lean) 6、[Pulse](Pulse.lean) 5、[Clock](Clock.lean) 5、[Parallel](Parallel.lean) 2、[Mixed](Mixed.lean) 3 | 多列计数下界、输入见证与可达到的计数、同日不同开始时间、跨计划的乘法下界，直接从共同读数方案到年龄、计数与计划分离 | 光滑核的构造和导数收敛，具体输入计划的四进制分离，覆盖数及两条尺度极限 |
| [Eight](Eight.lean) 11、[Stair](Stair.lean) 13 | 精确两点半径、三色冲突下界、四名与六名下界、单脉冲三角数下界和真正有限类型的逐词更新 | 把三个轴和第一脉冲代入物理实验，封闭族搜索与重置后纯数据段的对应 |

**推荐阅读声明。** [Synthesis.lean](Synthesis.lean) 末尾的 **synthesis** 同时量化所有有限名字类型与半径，一次得到测试窗、必要网络和可部署机器。它明确要求 Banach 空间上的连续线性泛函、局部代数模型、有限测试稠密和加权读取支配。实解析的具体实例由[定理 2](ANALYTIC.md)给出书面证明。**sufficiency** 可以直接接受已检验的有限证书。这里的 Net 表示由名字索引、允许重复中心的覆盖。对每个具体控制器，**physical_excess** 将期望风险转成同一个 cost。[Mixed.lean](Mixed.lean) 的 **product_pulse_lower** 直接对实际读数后的两个可能回答作下界。它要求三项可见分离条件，未把光滑实函数的构造暗放进定义。

**信任与范围。** [kernel.py](kernel.py) 将输入复制到全新的临时目录，只将该目录与预装依赖目录放入 LEAN_PATH。按 [Replay.lean](Replay.lean) 的拓扑顺序重新编译每个本地模块。每个模块都实际调用 lean -j2 --trust=0 -DwarningAsError=true 与 leanchecker -v，最后对 Replay 调用 leanchecker --fresh -v。脚本检查模块清单、具名声明与打印的逐一对应，要求每条声明的公理为空或包含在 propext、Classical.choice、Quot.sound 中。另有文本预检，拒绝未证占位、自定义公理和若干绕过证明核的构造。文本预检仅是辅助。Lean 源与 [逐条内核日志](records/lean.txt) 才是形式证据。

使用同一工具链提供的 Lean 和 leanchecker。未使用第二套独立内核实现。未把解析延拓、整个概率模型的每次实例化、渐近符号或 Python 判定器都声称为已在 Lean 中端到端验证。可独立复跑与独立作者复审是不同的检查。

## 三　精确复核

[exact.py](exact.py) 在普通解释器模式下重建所有记录，拒绝禁用断言。文件中的分数是精确值，没有用浮点误差带决定边界。主要双路核对如下。

* [八状态封闭覆盖](closed.py) 和 [独立三位窗口程序](eight_oracle.py) 用不同的状态表示与算法。后者穷举至多四名的转移图，按实际可达对验证 66,282 张表，用 $\mathbb Q(\sqrt5)$ 复算原始风险。有限组阈值的全实命令下界另有几何证明。
* [两状态复核](audit_filter.py) 从隐藏动作、旧隐藏位和新隐藏位枚举贝叶斯概率，核对 6,138 条前缀、4,820 次查表、1,770 个有理控制器端点与 8,190 个精确边界前缀。另对 1,023 个有限点在 45 个半径下贪心复核读前阶梯。
* [第一档边界](frontier.py) 从公式重建有理方向。[极限边界](plateau.py) 用 $\mathbb Q(\sqrt{37})$ 和正平方根消元复算。两套 CPU 程序都按隐藏状态与真值取和。总脚本还从 [Tables](Tables.lean) 和 [PlateTable](PlateTable.lean) 读取 40 个带符号表项做逐项核对。[自适应末尾串](one_bit.py) 另对十种有理参数检查全部区间。
* [模式几何](audit_modes.py) 用正交矩阵和全部真值复核三种时序的风险，另逐步生成耦合数字的可达对至 12 位。[部署复核](audit_transducer.py) 从物理四进制更新独立核对 98,720 个整数名转移、53,248 个编号反解，以及固定种子的 84 个完整条件风险。种子仅用于选择待复核输入，计算条件期望时遍历全部概率分支。
* [光滑反例](audit_smooth.py) 检查 3,997 个有限数据点、464 对原始实验和 5,024 条交错计数路径。它只在逻辑上已知峰值的精确位置计算。[首脉冲动态规划](audit_stair.py) 直接遍历区间反链和闭合边，独立求出八档最小名字数。有限样例没有替代无限极限证明。
* 总脚本另用固定种子抽取 100 组有理参数与 3,000 次探头查表，复核单位长度，再查 22 张自适应末尾串表和五种非法标签时序。

## 四　环境和命令

Linux x86-64，Python 3.12.16 标准库，GNU Bash、sha256sum、cmp。已使用以下预装版本。工具链和 mathlib 构建产物由运行环境提供，未打进研究包。

| 对象 | 固定值 |
|---|---|
| Lean | 4.36.0，commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 |
| mathlib 源码归档根目录的提交 | [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |
| Lean 发行归档 SHA256 | 2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb |
| lean 可执行文件 SHA256 | db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00 |
| leanchecker 可执行文件 SHA256 | 2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798 |
| mathlib 源码归档 SHA256 | 0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f |
| mathlib 的 lake-manifest.json SHA256 | 11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5 |

本目录含源文件、数学说明、复算命令、固定提交、整数控制器和预期输出，核验无需取得研究仓库。包内的 [SHA256SUMS](SHA256SUMS) 覆盖清单自身以外的各个交付文件。默认全量检查先核摘要，再按字节比较重算 CPU 输出和新内核日志。临时文件由脚本管理。云端机器的默认目录布局中直接运行

~~~bash
cd causal-spectral-memory
bash verify.sh --cpu
bash verify.sh
~~~

若单独解包到其他目录，设置 M2_TOOLS 为包含 lean-4.36.0-linux 与 mathlib4 的绝对目录，也可把 lean、leanchecker 放入 PATH，令 MATHLIB_ROOT 指向含 .lake/build/lib/lean 和 .lake/packages 的已构建 mathlib。已经提供完整 LEAN_PATH 时可以不设后两个根目录变量。若同时存在默认的同级 m2-tools，它会优先提供工具链和依赖。

~~~bash
M2_TOOLS=/absolute/path/to/m2-tools bash verify.sh
~~~

需要单独查看实时完整证明记录时，可运行下列命令。此模式跳过摘要和 CPU 检查，输出新记录到标准输出，不会更新原始文件。

~~~bash
bash verify.sh --emit-lean > /tmp/causal-spectral-new.log
cmp /tmp/causal-spectral-new.log records/lean.txt
~~~

记录中不含工作目录和运行时长，便于按字节比较。校验摘要用于检查意外变化，不能替代独立核验源文件。程序不涉及联网、外部服务或 GPU。
