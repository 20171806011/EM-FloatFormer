<!-- Dot2API Archival Provenance -->
- **Task Label**: Task A — Task A: Phase 2 复数协变关系编码器、正交注入、Heisenberg-Weyl 边界精确 Loss 与统一 CSI 接口审计
- **Dot2API Task ID**: `task_8493d10bc272799b13746742e93ca14f`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Base Commit**: `51bf031b44ea2054afb2f67a49a4c967644511fc`
- **Completed At (UTC)**: `2026-12-08T21:07:07.507157Z`

---

# Task A｜Phase 2 与 Stage 16 审计
仅核对指定提交 51bf031b44ea2054afb2f67a49a4c967644511fc；下文是代数/审稿结论和建议断言，不是训练或 GPU 结果。实际 P1 分支门控看 **QR shallow**，不是单看 linear：各端点 raw reference ≥95%，raw→BF16 inverse 下降 ≤2 pp，stress/C5/timing 通过；shallow 的 BF16 LCB90 ≥75%、相对对照的 LCB90 ≥15 pp、BF16 可读性下降 ≤2 pp。依据：[真实门控](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L2081-L2142)。原任务的“正在运行”不是已核验结果。保留 64 raw / 24 spectral / 4 meta，不引入任务头或推理辅助标签。

### 1｜协变不等于有符号相位可辨
**严格结论。** 若 z→e^{iθ}z，无偏置 C 线性、实径向门控和按不变标量给复 V 加权的注意力保持电荷 +1。q_iᴴk_j 对公共相位不变，实权重可用 Re、Im 及几何坐标的实函数。固定查询 q0 直接做 Re(q0ᴴk_j) 一般不变性失效：令 q0=k=1、θ=π，分数由 +1 变 −1。可让固定 24 个查询只参与实的几何/不变量通道，各自汇总不变的关系值，或用输入生成协变查询。非零带电值不能用任意实部投影获得不变 h；直接测试两个通道的变换律。
仅存 |qᴴk|、Re(qᴴk)、无序平均或把 C 值取模，再用全实核/径向层与这种读出，会对 z↦conj(z) 折叠。见 z=(1,e^{iφ}) 与 conj(z)，φ∉{0,π}；无序累加 Gij+Gji 也会完全消去虚部。绝对相位不可恢复是公共 U(1) 的预期；由两个**不连通**区域各训一次不变池化则引入不该有的 U(1)²，恰抹去相对相位。注意并非所有 Re 注意力架构必然共轭不变：复权重可以产生相位参照；上述是反例和不保证，不是普遍禁令。

**最小规范。** 在聚合前显式保留**有方向**的、任务无关的 Re/Im(z_i conj(z_j))、两端能量及有符号物理坐标差；用 antisymmetric imaginary lane（交换 i,j 则翻号），不以 |Im| 或 i↔j 平均替代；保留仅由输入算出的跨块有效连接及幅度刻度。所有带坐标的完整 Gram zzᴴ 在非零输入上确定 z 至公共相位（选任意非零参考坐标作因子分解）；连通的无零测量图若保留各幅及完整复边也足够；24 个学习池化或四层结构本身**没有**给出该单射性。若只留单位归一向量，保住相对幅度还需单独保留其标度/能量，不能任选根号球升维就宣称保持；静默不应除零，使用固定不变量哨兵和可测性标记。
带符号 CFO 的识别需要物理条件。两枚单点脉冲在 t1,t2，x_r=A_r e^{i(φ_r+ω t_r)}；把 ω 改成 ω+η 且 φ_r 改成 φ_r−ηt_r，读数完全不变但固有 Δφ 可变。对于已知基带相位模型、同脉冲内多个有效样本，方向互相关测 e^{iωℓ}；有效采样差 gcd 为 g 时，频率按 f_s/g 取模，且负 Nyquist/正 Nyquist 同点；短窗低 SNR/幅度近零不可能统一保真。非网格 CFO 不需要先取 FFT 峰，验证应扫符号、相位绕回、多滞后、块距和任意非网格频率；反例应明确输出不可辨而非硬猜。带电信息应留到全局阶段：两脉冲间距大于任何局部感受野时，(δ₂,+iδ₁₂) 与 (δ₂,−iδ₁₂) 的短滞后 Gram 完全相同，但有方向跨块虚部符号相反。若在局部就把各块各自中性化，之后再多全局实注意力也找不回来；可先用中性权重对复值做各位置带电汇总，再计算汇总间的有方向复边。旧 raw 可逆路径可另作可辨性基准，不把关系分支的可读性当作输入存在性。

**源码与测试。** [特征尺寸](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L45-L66)、[QR 与默认隐藏宽](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L581-L672)：307/271/64 为各自列维，d=2560（[官方模型卡](https://huggingface.co/Qwen/Qwen3.5-4B)），仅对 spectral 正交补有 2289 维，h 若 192 实维或 192 复维拆成 384 实维均可；三分支共用零交集约束并非当前需求，但若需要对三者列空间联合正交，至少 2560−(307+271+64)=1918 维，须对联合秩做 QR/SVD。用 FP32 主副本并清楚冻结 Q_s；不要按随机矩阵“碰运气”。[旧 power-only](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L697-L735)在构造 spectral 时触发 power_only、置零 raw；[C5 对照](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L876-L893)对指定碰撞逐对 torch.equal。新 power-only 路径在**调用关系编码器/正交混合之前**直接走旧 power-only，避免从 raw、相干以及关系支路偷信息，也不把 full 输入结果事后遮盖；不承诺原 STFT 对任意相位改动都相同（相干脉冲同帧时功率可变化）。
- 对 sealed C5 的每对 assert x.dtype==y.dtype==torch.bfloat16、shape (B,92,2560)、torch.equal(x,y)；分别 assert 与旧 power_only 同样本输出相等；用 hook assert relation 调用次数为 0。要求字节级包括有符号零时，再对 contiguous.view(torch.int16) 用 equal。[PyTorch equal 说明](https://docs.pytorch.org/docs/stable/generated/torch.equal.html)
- FP32 fixture：relative_L2(H(gx),gH(x))<1e−5 或不变量版本 H(gx)=H(x) 到同容差；有方向相干的 Im 在共轭、反向边时翻号；两脉冲同载波独立测试幅比、跨块复边，与不可能辨别的 CFO 构造并列；silence/near-zero 不出 NaN。

### 2｜正交注入与 BF16 的真实安全边界
设 a=√(1−ρ²)，s,h 单位范数，Q_s,U 列正交且 Q_sᵀU=0。理想未量化逆为 Q_sᵀe/(β_s a)=s（ρ<1），并非未缩放的 Q_sᵀe/β_s。BF16 round-to-nearest 正常数逐坐标相对误差 ≤u=2^-8，向量 ||Δe||₂≤u||e||₂=uβ_s（再单列 subnormal/FLUSH/FP32 算子误差）。故 ||ŝ−s||₂≤u/a；若 Gram、交叉残差分别 ≤η_Q、η_C，另加 η_Q+ρ η_C/a，且舍入项用实际 ||e||/β_s、||Q_s||₂ 上界。ρ=.5 给 u/a≈0.00451；旧 ρ=0 是约 0.003906，误差上界放大约 15.5%，**不是**通过率下降 15.5% 或 2 pp。若 spectral 只走头 271 维的代理判别，须用判定裕量控制翻转：集中所有样本在阈值附近即可让任意小扰动翻转大量样本；给定分数 Lipschitz L，只可能在 |margin|≤L(扰动上界) 的样本上翻转。
仓库 [实际逆重建](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L738-L747) **只读 64 raw**：若新旧 raw BF16 张量逐元素相同，同一反演输入就是相同，NRMSE 和原物理参考逐例都不变（测试需锁 dtype、kernel、mask、meta 和阈值）。这不替代 spectral 代理或宿主提升的测试。ρ=0 显式直接调用旧路径，不重写运算顺序。若要求 spectral 特征量化误差 ≤δ，理想上界给 ρ≤√(1−(u/δ)²)，需 δ≥u；若要求关系差 Δh 被最坏量化误差保证分开，一个保守下界是 ρ||Δh||>2u。未给 δ 或任务 margin 不能宣布 .5 安全。
未学习的 RMSNorm 在两个分量上乘同一标量：等范数条件下比例仍是功率比 ρ²/(1−ρ²)，.5 时为 1/3；这只是关系分量对旧分量的能量比，**不是**宿主决策 SNR。学到的坐标增益 D 可改变各角度和正交性；有限条件数时归一后幅值比在 (ρ/a)×[σ_min(D)/σ_max(D),σ_max(D)/σ_min(D)]，更好的是实测 ||D U h||/||D Q_s s||、交叉项及实际 logits 效果。
- CPU/F32 assert shapes、||QᵀQ−I||₂、||UᵀU−I||₂、||QᵀU||₂ 各 ≤1e−4（建议门槛）；越界明确失败；exact FP64 fixture 检查量化界、ρ=1 不可逆、ρ=0 等旧张量；FP32+BF16 在部署设备上验证 raw 逐字节相同、全样本逆重建张量/误差相同。全端点预注册报告成对退化及单侧上置信界；不能只挑均值。
- 同 ρ、同 Q/U/β、同 token 接口、同训练预算：常量臂每固定 query 用一个固定单位向量；随机臂用预注册 seed/独立辅助随机数生成单位向量（不可由文件名、标签、输入哈希、相位或样本顺序生成）；最好另设分层配对置换 h，仅作为离线对照。固定随机臂和重复噪声臂应分别记录；比较范数、计算/训练剂量、种子，确保差异不是单纯给了更多能量。

### 3｜有限窗 Heisenberg–Weyl 与 MAE
取 G(φ,ν,d)x[n]=exp(i(φ+2πνn))x[n−d]，ν 为 cycles/sample、d 为整数；右算子先作用，有 φ12=φ1+φ2−2πν2 d1、ν12=ν1+ν2、d12=d1+d2，源坐标 n−d1−d2。若 W、源有效 M、各 intermediate/output capture masks M1/M2 不同，把有效性运算与时移一同组合：V(n)=M_out(n)∧M_mid(n−d1)∧M_src(n−d1−d2)；双方使用各自可观测路径有效性的交集。如均为 W=[0,N)，精确区间 [max(0,d1,d1+d2),min(N,N+d1,N+d1+d2))，上界≤下界为空。只看首尾是错误：d1=−d2≠0，组合理论为恒等（含相位），但中间截断已经丢掉边缘。若对所有 n 算损失，逐点恒等残差正是相位因子×x[n−d1−d2] 乘两路径布尔有效性的差；平方差是丢失样本能量，不能把真实边缘脉冲当错误潜表征。空交集无损失/无有效样本计数，不能把 0 当通过。
对局部卷积/STFT，只有 receptive field 内所需样本都有效才比较其输出；对全局 attention，若两侧 key 集、位置、归一化分母不同，遮掉 loss 端点仍**不够**，应先把两边裁成严格匹配的共同物理视图再前向。对网格频移 ν=m/N，匹配 DFT 源支撑时能作 bin 循环移位；非网格是 Dirichlet 核混合（或在同一支撑做精确时域调制再重算 STFT），不能 round bin。有限窗乘积导致频域卷积；d 对齐 STFT hop 才可直接帧移位，并须处理 STFT 用局部还是绝对指数所产生的已知相位。分数时延/采样间插值另立合同，不能沿用整数 index 真值。
MAE：先抽独立 mask，在**任何**输入相关的 RMS、AGC、peak、增益/截幅旗标、STFT、元数据和缓存之前 sanitize，使用已见支撑统计或冻结的外部校准常数。分母用可见权重，目标端可用完整数据但无梯度/特征返流；全遮掩设定有限哨兵；不要按真实信号峰抽 mask。对母录制的物理索引一次抽 mask，再由它生成重叠页与跨窗视图；否则同一隐藏样本可能在相邻页成为可见副本。若仪器 AGC 本身用过整窗未来值，后置数字 mask 无法消除已经写进可见 IQ 的信息；必须用不依赖隐藏区的采集/校准流程，或明确该任务的可见信息包括硬件状态。实不变量 h 不能预测绝对相位：复数重建另保带电 decoder/可见相位 anchor，或改成明确的相对相位/不变量目标；禁止从目标偷取 anchor。d、ν、φ 在增强器生成后只用于目标对齐/损失，不拼进 encoder；严格 C5 只用真实相位盲路径，不把任务辅助头留下。热噪声同一 realization 的人工变换应满足算子等式；独立热噪声窗口不能要求 pathwise 相干一致（应以能量/置信门槛或延时匹配统计量作验证）。
- 小 N 逐 n 验证 mask 和 FP64 复数算子组合（误差 <1e−12）；含正负 d、d1+d2=0、边界冲激、全空与非网格 ν；独立 DFT 用明确相位核对照。
- 固定 mask、可见值和校准，任意改动隐藏值（含爆幅、移相），assert 输入模型的所有派生张量、metadata、cache key 及确定性输出保持一样；同时监督目标必须能改变，避免“封堵”实为丢掉监督。此测试比仅检验遮掩 STFT 更强。

### 4｜Stage 16 CSI 与反捷径
源码勘误：模型可见载体在 [public_datasets.py](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/public_datasets.py#L906-L929)，实际 TypedCSIEncoder 在 [iq_frontend.py](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L1207-L1269)。当前超过固定子载波数及 max_time_tokens 时用 linspace.long 采样；[旧 header](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L1276-L1312) 用归一位置，并非真实天线坐标或每个频点的 Hz。原逻辑不能作为任意 (T,A,K) 无损基线。可直接加一个反例测试：T=17,K=65 时旧采样遗漏零基 t=15 与 k=63，只改遗漏值，旧输出保持不变；新拼回路径必须能观察到该变化。基线的 Phase 1 CSI 标记仍是 NOT_RUN_PENDING_MASKED_TILER_ADMISSION，不把 IQ 结论借给 CSI。
规范：入口 complex64 H[B,T,A,K]、布尔 M 同形、相对时间秒 t、每个实际天线在经标定坐标系下的位置/校准可信度、实际 f_Hz（非均匀允许）、物理单位和必要参考标记；区分 missing 与观测零，padding 零无效，M=0 的值不调用任何统计。IQ 与 CSI 可共享复线性、径向、加权复边对和池化内核，不混淆轴：CSI 按同 (t,f) 做有向天线相干，按同 (t,a) 的实际 Δf 计算频域相位斜率；保留对(x_i,x_j)时索引、左右两端增益和校准信息。未校准每天线/每包相位偏置可与真实空间相位混淆；H(f)=α exp(−i2πfτ) 时均匀间隔 Δf 下 τ 按 1/Δf 取模，非均匀需有效频差和先验/校准，严禁把交叉天线串成时间流。独立局部 gain 必须伴随 token 保留，超限明示而非沉默 clip。
原生遍历所有有效索引可用固定 shape patch + lossless gather/scatter/明确分页，保留每页物理坐标和有效位，越预算报告拒绝或已声明的有损压缩；“任意长度精确重组”和“全局固定 92 个 BF16 tokens”不可同时保证（有限码字/信息容量限制）。可把 92 当每页合约或关系摘要，重构从每页可逆底座而非 24 汇总。
若 M=全一仅在域 A、缺一格仅在域 B，mask alone 可 100% 分类；去掉域字符串不解决。不能同时在任意数据中暴露所有可用性信息并保证域不可辨。至少做分布配平/共同支持内随机裁剪匹配，随机人工缺失与域和标签解耦；域相比要在物理采集几何和标签相同的匹配层内做，分别报域迁移和自由全表保真；block padding 或相对时间/频率 shape 本身也要作为 proxy 检测。反事实 mask 交换只能在物理可共同支持的区域合法，不能伪造真实观测。
- 用不规则 T/A/K、非均匀 f、轴置换（值、mask、坐标同步置换）和有效/缺失零 fixture 验证 gather-scatter 精确覆盖每一有效索引一次、canonical 输出一致、不丢边缘；改动 padding 不变；已校准纯时延、天线相位相反、不同增益工程 fixture 用复相位模差比较。
- 固定外部留会话/留设备分割；输出 mask+coords-only、值打乱、目标域配平 control，至少给 chance-adjusted paired bootstrap CI。例可预注册 domain balanced-accuracy UCB95 ≤ chance+5 pp 作为诊断目标（不是数学保证）；平衡后若仍能只用 mask 达目标任务，不能宣称跨域物理能力。

**独立小规模复核。** Agent 的 BF16 玩具试验（D=16 Walsh 正交分支、4096 个单位向量样本）在 ρ=.5 下最大 s/h 误差 0.002906/0.005514，低于 0.004511/0.007813 的界。主审独立生成 1200 个 N=11、任意三重带洞 mask 与非网格频移组合（13,200 位置），理论校正后最大复残差 8.88e−15；只有首尾 mask 的基线漏掉 1437 个实际被中间截断的非零位置。这只是合成代数复核。
建议额外用 P(预测标签 | mask、几何、长度、增益头) 在同样留会话的任务上检验，域分类高只证明留有域指纹，不自动证明任务泄露；反过来域分类低也不保证没有可投机的标签捷径。
