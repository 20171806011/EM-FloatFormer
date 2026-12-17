<!-- Dot2API Archival Provenance -->
- **Task**: Q3 / Phase 1 探针悖论与 P1 可读性分离定理 — Q3: 刚出炉 Phase 1 实测悖论解析（线性 amp=82.42% vs 浅层 0.00% + coord_proj 30.84x 压制）与单层 QR 浅层可读性分离定理
- **Dot2API Task ID**: `task_af7e76d73e2ce8e2cf6d1d9e94b58214`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Target Branch**: `research/dec08-dot-q3-p1-legibility-theory`
- **Base Commit**: `51bf031b44ea2054afb2f67a49a4c967644511fc`
- **Completed At (UTC)**: `2026-12-08T21:34:46.045468Z`

---

# Q3｜Phase 1 的浅读者坍缩：可以修参数化，不能从 0% 推出必须用复数网络

固定源代码已核对 [phase1_legibility_probe.py](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py) 和 [iq_frontend.py](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py)（51bf031b44ea2054afb2f67a49a4c967644511fc）。L4 表、层 RMS、训练后输出差为委托方报告，固定提交没有这次原始报告/运行日志；不把本次只读核对当作重跑，不修改或推送仓库。

## 1. 这张表比的是两套读者，不是同一函数的线性版与非线性版
[线性读者](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L1520-L1564)先聚出 19 个 D=2560 的向量：8 个 raw 时间八分区、3 个谱尺度、4 个 meta、以及 A/B 两个给定窗分别做 raw/spec overlap 池化的四个槽。线性头直接获得 A/B 分开的加权特征。相反，[浅读者](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L1567-L1627)先 token-wise 压到 64，坐标 16→64 投影加进去，LayerNorm→self-attention→4 条学习查询→MLP，它并不自动复制原来的路由。按源码数参数：浅单/双输出 232,129/232,258；线性 48,641/97,282，均是测试读者，不能随产品推理发布。
幅度的 422/512 说明带题目 A/B 区间的真实 QR token 存在可用的线性读法，并不意味着“无坐标也可直接读出”或确认权重就是 log-gain。幅度的正负是孪生反标签：若两成员始终出同号，双对严格为 0，即使边际 50%。[loss/评分](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L1640-L1678)是每成员 BCE（幅度）、SmoothL1（频率/时间）、归一化 cos 损失（相位），而最终 [both_correct](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L1887-L1939)是 AND，不是训练目标；微小摇摆不到同一决策边界的两边就不会获分。核对每位 truth、logit 的符号、偏差、twin 差的方向并报训练/留出两套数才能辨别是没学、偏置还是 OOD。
频率可依赖不带相位的有符号双边 STFT：原 [前端](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L360-L452)有 16 个 signed bands，原 [生成/评分](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L656-L691) 对 |ν|∈[.04,.42] 随机，容差 ±1/64 同时要求符号正确 [L1178–1184](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L1178-L1184)。理想按正确 band 中心输出（正负镜像），对这一截断均匀分布按区间交长积分得到 50.6579%，与 258/512 相容；不是算法机制的证明或上限。full 对 power 的点差是 28.91 pp，不是旧报告对 swap 的 +75.20 pp LCB；旧 [bootstrap](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/phase1_legibility_probe.py#L2015-L2073) 的 stronger control 不含 power。该重训对照也同时移除了 raw 和相干，不能识别相干的单因果贡献；做只擦 raw/只擦相干两条额外对照，并按频带中心距离公布曲线。不能从 79.30% 推断已经学会解相位缠绕。

### 1.1 标度是可证伪机制，不是既成原因
令 z=W_tx+b+αW_cc，P=I−11ᵀ/d，s²=‖Pz‖²/d+ε，归一化输出 u=Pz/s。其微分为 du(δ)=Pδ/s−Pz⟨Pz,Pδ⟩/(d s³)，再乘 learned gain。共同坐标能通过增大中心化背景 s 压制两成员微扰，也会消掉沿同一归一化方向的变化；原始坐标 RMS 不给 s 或投影方向。给定输入 p，逐 token 的梯度是 g xᵀ 与 αg cᵀ（g 为反穿 LayerNorm 后的梯度）；真实 optimizer 还叠加 token/样本求和、AdamW 预调、trainability 和 weight decay。故所报 .4219/.0137≈30.8×、diff .000305 只能提诊断线索，不能直接读作梯度比或独立因果。尤其 W_t 有偏置、W_c 无偏置，比较应另报中心化后的 W_tx、b、W_cc 与 δ 的各自范数。
**严格等价：** 若 W_c 仍可任意训练，α≠0 的标度修改可用 W_c↦W_c/α 抵消，old/new 表达的函数族相同。它能改变初始化、有效参数步长与正则，不会凭空增加表达性；拿标度改善解释有限预算优化是合法的，称成表征换代则不合法。

### 1.2 最小补丁规格（不注入标签，不改变推理端）
保持相同 W_t/W_c 初始化、seed、每步样本顺序、优化与最大参数，不给 timing 添加 truth 区间。只用训练支撑且不读标签的固定校准面板，分别估计 (P W_tx)、(P W_cc) 的特征 RMS S_t,S_c（只取有效 token，b 单独）；锁 α=clip(S_t/max(S_c,ε), α_min, α_max)，α_min/max 用开发集预锁，校准后不学习，不用每样本能量或 promotion 归一化以免抹杀幅度。前向 `h=LN(W_t x+b+αW_c c)`，mask、池化和评分完全不改；控制 α=1。可做次要的 coords-only、token-only、坐标乱序和同尺度常数对照，不挪门槛。验收：α=1 直接旧路径/同输入输出一致；α 有限正，参数 ≤250k且计数不变；校准后的中心化分支 RMS 之比接近目标（例如在训练校准集 [1/2,2] 或显式报 clip 触发），同时告警全遮掩、微扰丢失、同号比例、与梯度比及负控相等。固定输入不允许真值影响 patch。

## 2. 一个真正的分离定理及其范围
**定理（理想实数；任意块内形状、同一冻结浅投影）。** 对每个 307 输入特征到 D 的已定 raw QR，和每个 D→64 的首层 token 投影 W，存在两个各有两枚相隔很远的 128 样本相干脉冲的页面，整个浅探针入口（64 维+coords）相同，但真实相对相位 +π/2 与 −π/2、完整 raw 可辨。因此，无论在这个压缩之后再加多少层，统一可测译码不能在两个世界都落入 π/4 区间。两者允许任意真实形状，不是把旧 Hann 生成器当任意形状；这不证明旧 promotion 失败不可修，也不证明必须使用复数硬件。

**证明。** 取 raw feature 唯一随复符号翻转的 256 个 Re/Im 坐标（其余补维、峰值 gain、状态不变；[构造与反演](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L244-L324)）。令 A=WQ_raw[:, odd 256]，J 为复数乘 i 在实坐标里的 90° 块矩阵。rank[A;AJ]≤128，故有非零 w∈ker A∩ker AJ。按最大复幅值归一 w，用径向 asinh 的反函数得到一个非零单位峰块 u，raw 存储投影的相差只经 AJw。第一脉冲 u 固定；第二脉冲取 +iu 或 −iu，落在整块且实脉冲支持相隔 >1280 点。仅第二 raw 块的 odd 子通道相反，被 W 消掉，其他 token 的增益/时坐标/物理 meta 不变。STFT 最大帧 1024、最大 hop 256；单帧及邻帧的联合支撑都不会碰到两脉冲。因此所有局部功率和有方向短 lag 复乘积在第二脉冲变号时不变，谱通道不能修复已经消去的相差。raw 未压缩时 `Im⟨u,±iu⟩=±‖u‖²`，可分。如此定义的两种真实相位打分邻域不相交，确定性不可能双对；随机读者可保证的最坏二元正确率至多 1/2。
二进制 BF16 在 W 前舍入，**不保证完全碰撞**。正常数且 BF16 RNE 时，理想 raw token 范数≤β 可使 W 后双臂残差 L2 ≤2·2⁻⁸β‖W‖₂，另计次正规/QR/乘法误差；不约束下游 Lipschitz 便不能宣称这点残差不可放大。我们以固定 seed CPU NumPy 在 2560×307 QR、64×2560 W、8192 点 3 组 STFT 上模拟：联合行秩 128，核残差 1.49e−16，完整第二 token 距离 0.38590，投影后 float64 最大差 1.95e−17；所有谱功率和邻时/邻频乘积最大差 0；有向虚部 ±5.81780。模拟 BF16 后 W 最大差约 4.74e−5（不是严格碰撞）。这是独立合成复核，不是训练 checkpoint。主审另用 seed 随机 dense A/AJ 检查 max 残差 2.83e−15，inverse compand 后能量 5.16084。
**可推出和不可推出。** 相对相位可由两个实双线性式表达，任意复权重层也可用相应实块矩阵重写；没有“必须复数实现”的普适结论。真实 finite trained shallow 包含 LayerNorm、softmax、GELU，不是固定度多项式，不能从它是实网络推出不懂二阶。上述可证明的是较宽源族的 D→64 首压缩秩障碍，以及局部 spectral 单独无信息的隔离条件；增加后续非线性无助，必须改变首压缩/保留专用受保护证据通路或限定源类。旧 C5 promotion gap≥2688，邻帧联合看不到跨脉冲；训练最短 gap=1024 时不能只看单帧长，就武断排除所有时滞联合窗。近主瓣解调若要保证 π/4，需要 |δν|≤1/(8Δ)，实际 promotion Δ=3840…5632 样本约 2.22e−5…3.26e−5，比频率端容差严约 480–704×；不是对所有近相位读法的必要条件（整圈偶合可遮住误差）。

## 3. 四项预测和一次低成本判别
没有足够数据给无条件、校准过的数值置信区间。以下是**预注册的判别阈值/条件预测**（不是本次测值）。冻结原结果、用不同模板或会话的新留出，匹配 seed/计算/读者，按 twin/父生成器成组给 paired CI；小样本不足时明确不确定。
- **Amp：** 若标度是主因，优先预测 Δboth ≥+20 pp，先看 lower CI 是否 >0，训练双员过界和新留出都改善、coords-only/swap 不变。可沿同一原 gate 75% 作后续门槛，不能预测一定达到。若只有训练恢复、留出不恢复，是优化修好但 OD 未解决。
- **频率：** 预注册非劣幅度 2 pp，paired lower Δ≥−2 pp 才宣称保住；完整、power、只去 raw/只去相干同时记录，不以 79.30% 点值作所有 seed 的期望保证。
- **Timing：** 原双对 0 但两成员起点相隔至少约千采样点，恒定输出不可能两者同时进 ±128；检查 ±128 双栏之外 median MAE/SD、每一边单独的成功率。开发假说可设 median MAE 至少降 25% 或 held-out 双对提高 10 pp；不改变 target mask，非循环窗口另作外推。没有这类观察就不宣称 scale 能修。
- **C5：** 最严的原 echo 否定格式相等不能代替可读性。先加有向全局复边的任务无关诊断作为 positive baseline（不进入事实后的编码器），以幅度/频率成功而 C5 仍落后、同功率对照严格为零来定位。若修刻度后 C5 也在新留出显著提高，应承认原假阴性成分；若不提高且有向边/原 raw 解调成功，优先改跨窗归纳偏置，不把结论扩大成“完整 QR 中没有相位”。

若将来另批准预算，可先在已有 token-cache 上小样重训一次同样的两路读者，按总计时器和硬开销 ≤$1 终止；旧整轮所报 $0.86 不是新实验的成本上界。若没有逐对缓存，考虑小型 CPU panel/更少开发而不是直接开四路训练，留出数不足不下终局。**最关键的对照只有一个：修正读者但不换 QR，和修正读者但不换数据。** 该对照之后才比较 Phase 2。
