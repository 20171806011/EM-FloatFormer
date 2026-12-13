# EM-FloatFormer Stage 10 联合作战总计划（GPT-6.2-Astra `ultra` 终审拍板版）

> **立项裁决**：批准 Stage 10 立项。Step 1（CSI + 三组真实 SDR + Lean 4.36.0 五大主定理）独立推进；Step 2（`EM-FloatFormer 2.0` on 真实 `Qwen/Qwen3.5-4B` via Colab CLI）严格按分层硬门径逐步解锁（Gate 0 → Gate 1 → Gate 2 → 条件化 Gate 3）。
> **核心可证伪命题**：同一份与问题无关的物理记录写入后，冻结的 `Qwen/Qwen3.5-4B` 能否根据不同自然语言指令，在自回归生成过程中通过内部动态读端口调用该物理算子，并对未见非交换组合给出可被内部干预改变的正确答案。

---

## 一、Step 1A：Intel 5300 Wi-Fi CSI 负迁移根治（`research/stage10/csi/`）

### 1.1 $K=1$ 不可辨识性与多点统一协议
- **$K=1$ 严格结论**：仅披露单一参考点（`ANCHOR = 15`）时，$W_{15}\neq 0 \implies \mathrm{span}_{\mathbb{C}}(W_{15}) = \mathbb{C}^1$，故 $P_\perp y \equiv 0$，形状漂移严格不可辨识。两频点双世界反例 $W=(1,M), C_0=(1,1), C_1=(1,M)$ 证明任意单点预测器最坏绝对误差 $\ge (M-1)/2$，而无约束精确缩放相对 `flat_from_late` 可任意恶化。日志对 $K=1$ 明确标记 `UNIDENTIFIABLE`；仅在有外部物理先验界 $B_A, B_E$ 时允许做标量安全收缩。
- **冻结锚点与评分域**：
  - 零基锚点固定顺序为 $(15, 4, 25, 9)$，$A_K$ 取前 $K \in \{1,2,3,4\}$ 个。
  - **跨 $K$ 共同盲点**：$E = \{0,\dots,29\} \setminus A_4$（每包 26 个共同盲点）；另报各 $K$ 全部未披露点与历史 $K=1$（29 盲点、754 面板）重放。
  - 写入包固定为 `72, 82, 91`（三组发射流模式，物理接收天线 A，第一发射流）。**严禁**以 26 个测试包及其分流或排序结果调参。

### 1.2 共用复预测器与相对回退安全收缩（`U5` 定理 3 落地）
设 $x = S_{A_K} W,\ y = S_{A_K} C$（使用冻结白化），$s = \|x\|_2,\ c_0 = x^* y / s^2,\ Q = \|y - c_0 x\|_2^2$（$K-1$ 复残差维）。
- 安全锥：$s > B_{\mathrm{mis}} / R$（低于预注册下限或 $s$ 过小直接回退）。
- 岭估计：$c_\lambda = (x^* y + \lambda \mu)/(s^2 + \lambda)$，其中 $\lambda$ 由预注册物理预算或独立先验固定。
- **主回退基准**：$b_j = C_{15}$（另可并行报告预注册的仅用当前导频低阶平滑回退，各自单独出具证书）。
- **相对回退安全收缩定理公式**：在 $y = c_* x + e_A,\ C_E = c_* W_E + e_E,\ \|e_A\|\le B_A,\ \|e_E\|\le B_E$ 下，若通过安全锥且 $Q \le B_A^2$，令：
  $$
  p = c_\lambda W_E,\quad d = \|p - b_E\|_2,\quad D = B_E + \|W_E\|_2 \left(|c_\lambda - c_0| + \frac{\sqrt{B_A^2 - Q}}{s}\right),
  $$
  $$
  \hat\alpha_{\mathrm{safe}} = \left(1 - \frac{D}{d}\right)_+ \ (\text{当 } d=0 \text{ 取 } 0),\qquad \hat C_E = b_E + \hat\alpha_{\mathrm{safe}}(p - b_E).
  $$
  由此严格保证：
  $$
  \|\hat C_E - C_E\|_2^2 - \|b_E - C_E\|_2^2 \le -\hat\alpha_{\mathrm{safe}}^2 d^2 \le 0.
  $$
  **无外部可信 $B_E$ 时执行回退**，并独立盲报无证书候选的观察性结果。
- **双脚本共用输出**：Stage 10 的复数评估与冻结 85K 排序 GPT 评估必须消费**同一份逐包复预测**。分别报告：复数相对 L2（$\sqrt{\sum \mathrm{SSE}/\sum \|C_E\|^2}$）、逐包损失差、分流损失、回退率；GPT 端沿用首包三分位阈值（相等向上归类）、seed `62048`，在共同盲域生成平衡六元面板跨 $K$ 复用，并单列**幅度余量保类（距阈值 $>\epsilon$）与保序（幅差 $>2\epsilon$）**覆盖率及全样本成绩。

---

## 二、Step 1B：三组真实 SDR 数据集严格因果接入（`research/stage10/sdr/`）

- **强制数据隔离契约**：每条预测绑定 `capture / 时间 / 可见导频 / 算子版本 / 决策截止时刻`。在 `stage10/sdr/` 新建严格因果 `visible_view` 封装（**绝不修改 `research/stage9a/`**，且禁止将现有 `sdr_data.py` 返回的含 `payoff/truth` 字典原样交给 emitter）。`emit` 先产出预测与 SHA-256 摘要，独立 `truth` 随后盲评。
- **435 MHz OFDM（742 个 $14\times 128$ FFT 后 16-QAM 网格）**：
  - 改为**逐 TTI 因果回放**（不再使用原隔一 TTI 配对 loader）。符号 2 的 14 个导频写入频域对角算子，评估符号 8 载荷（原非 Gray bit 0）。
  - 同时监控旧形状残差 $Q$、安全锥、以及**单列复增益创新**（防止共线整带相位跳变导致 $Q=0$ 漏检）。噪声仅来自决策前已到达的保护频点或历史 TTI。
  - 在早期 `train/cal` 冻结阈值与重锁规则（预注册连续 2 个独立合格导频批次才重锁），随后对 `TTI 655–665`（已知突发）与 `TTI 670+`（重锁后**后续未见 TTI**）定点因果回放。弃判提交 $p=1/2$（$\ln 2$ nat/bit）。完整输出全流 NLL、覆盖率、接受部分 NLL、突发前误警、首次弃判与重锁时刻，以及重锁后未见 TTI 相对冻结旧算子、持续弃判、同预算仅新导频的收益。若未检出突发或重锁后无收益，原样如实报告。
- **Pluto 850 MHz**：
  - **修复越界对齐漏洞**：原对齐函数在 `x[:2920]` 搜索相关峰可能越过待评分载荷；在线主臂必须改为严格因果锁定（仅用截止前样本）并记录锁定时刻，仅评锁定后载荷（32, 54, 76, 98）；原全窗对齐单列为离线上界；另设位置先验对照（针对固定 Barker-26 头/重复载荷）。
- **CTTC X310**：
  - 保留 9 个 capture 的位对齐、loop 与源符号区间双隔离（训练 `[0,160000)`、测试 `[334096,455000)`）。核查同步锚点标定是否依赖测试未来，若依赖则重做因果标定并把原锚点列为离线上界。emitter 仅见许可导频（旧偏移 0 + 参考 126, 127），预测 135, 155, 175, 199 真实 bit；完整 `source_QPSK.dat` 与索引映射由 scorer 持有。9 个 capture 分项报告，保留自然臂 `INCONCLUSIVE` 出口。
- **自然臂 vs 受控干预臂双层隔离**：Pluto/CTTC 受控臂另建 manifest，施加预注册 CFO-ramp/相位干预配 identity/sham，按母记录配对独立计分（注：时域 CFO 对应频域 $F D_\phi F^*$ 含 ICI，绝不宣称独立逐频点缩放）。

---

## 三、Step 2：`EM-FloatFormer 2.0` on 真实 `Qwen/Qwen3.5-4B`（`research/stage10/qwen/` · Colab CLI）

### 3.1 架构规格：冻结主干 + 内部动态算子读端口 + 仅 `alpha/beta` 双门桥接
1. **无问题感知写入器（34 字节/记录）**：
   - 仅输入物理记录（绝不输入问题）。$J=8$ 复自由度，旧窗 + 新窗各一组，按可见非零锚构造 `U3` 规范商坐标 $h_j/h_a$ 并保留实虚部（小锚置无效标志，不回归跨支割主值角）；新窗支持多导频估计**形状变化**（非单标量缩放）。
   - 严格序列化为 **34 字节/记录**：两组 8 复数（每实/虚 int8，32 字节，量化尺度由开发集固定）+ 2 字节公开可用性/门控标志。同记录所有问题逐字节复用。
2. **模型锚定与可训练参数白名单**：
   - 主干：真实 `Qwen/Qwen3.5-4B`（BF16），冻结词表、全部主干权重、归一化与 LM head。
   - 挂载层：按配置深度顺序取中位 Gated-DeltaNet 块（偶数取较浅者，绝不看测试集选层）。
   - **8 个固定载体槽**：所有有槽对照共享完全相同的原生嵌入、位置与 mask，槽 $j$ 固定对应第 $j$ 基向量，不编码记录 ID 或答案。
   - **内部动态读端口**：在固定读位置（由固定输出格式与步号确定，评测时只依赖当前生成前缀），由原生隐藏态 $h_t \in \mathbb{R}^{2560}$ 计算：
     $$
     q_t = \operatorname{unpack}_{\mathbb{C}}\!\left(P\,\mathrm{RMSNorm}(h_t)\right) \in \mathbb{C}^8,\qquad P \in \mathbb{R}^{16\times 2560},
     $$
     在模型前向内部执行物理对角算子：
     $$
     u_t = \left(W_{\mathrm{old}} q_t,\; W_{\mathrm{safe}} q_t\right) \in \mathbb{C}^{16} \ (\text{展开为 32 实分量}),
     $$
     再将这 32 实分量与 2 公开标志经两张小对齐矩阵映入该 Gated-DeltaNet 块原生衰减门 $\alpha$ 与更新门 $\beta$ 的 **preactivation**，随后调用原生门函数。
   - **参数规模与严格隔离**：无偏置总计 $40960 + 34(H_\alpha + H_\beta)$ 参数（$H_\alpha, H_\beta$、分头、符号与 dtype 从实测 checkpoint/config 断言并落盘参数白名单）。`z_t`、`v_t` 与原生 Q/K 投影零直接注入、零补丁。无物理会话直接走原模型入口（无载体、无附加 cache、无门偏移）。
   - **解码**：原生冻结 LM head 贪心自回归生成简短结构化动作序列及最终决策（上下文上限 128 token，生成上限 24 token）。计分器只解析比对，不替模型补算任何步骤。

### 3.2 非交换组合基准与 6 路公平对照
- **主盲集（独立合成短信道）**：记录、参数组合、2/3/4 步程序组合与自然语言改写家族（含人工撰写未见表达）均与训练严格隔离。任务必须**真正非交换**（例如：旧窗比较两波形归一化输出功率 → 若新参考合格则将胜出波形与新候选混合、否则保留原波形 → 送另一窗复核是否越阈；剔除纯对角连乘可交换程序）。按模板、可信标志与元数据平衡标签。
- **六路配对对照臂**（同批独立记录配对，主终点为整条轨迹 + 最终答案全对）：
  - `S0`：原生 Qwen 无载体无记录；
  - `A5_erased`：同槽同 mask 擦除物理内容（另做保留公开标志的擦除检查标志泄漏）；
  - `A5_swapped`：在 SNR/元数据/可信状态分层内置换整份 34 字节包（分别按原真值与错配记录反事实真值评分）；
  - `A3`：强基线，读取**同一 34 字节 + 同一原始自然语言 + 同一公开协议**的规则解析+物理执行器（严禁隐藏 AST；真 AST+真实算子上界单列）；
  - `S2`：零主干干预的多层多位置线性/岭读头（开发折拟合，逐步仅用自身历史输出）；
  - `S3`：双门内部动态算子模型，并配**完整因果消融**：仅静态前缀、关闭动态读、固定 $q_t$、仅开 $\alpha$、仅开 $\beta$、双门关闭、指定生成步跨记录门偏移替换、同参数量加性桥对照、以及独立数值核 $W q_t$ 一致性审计。

### 3.3 硬门径、α 预算锁定、唯一灰带与算力合同
- **全局单侧错误预算 $\alpha = 0.05$**：分配为首次 Gate 1 (`0.005`) / 最终原子复核 (`0.005`) / Gate 2 首看 (`0.015`) / Gate 2 合并终看 (`0.025`)，各阶段内按正式检验数 Bonferroni 校正；采用精确二项下界、精确 McNemar、配对三项反演单侧差值下界 + 20,000 次固定 seed 记录级配对 bootstrap。
- **Gate 0（无灰带）**：128 条纯文本（变长、连续会话、cache 重置），同卡确定性路径要求 prefill 与逐 token decode 的完整 logits 及 token **逐元素相等**并报告 `KL == 0.000000 nat`；另报含载体 matched vs neutral 条件 KL（均值/分位/最大）。
- **Gate 1（原子原语前置门，盲测 $N=256$）**：`S3 >= 80%`、单侧下界 `> 70%`；领先 `A5_erased` 与 `A5_swapped` 各 `>= 20 pp` 且精确单侧 McNemar 均通过。失败即停，不训多步组合。
- **Gate 2（未见多步非交换组合，首批盲测 $N=512$）**：最终 checkpoint 须先在新 256 原子实例复过 Gate 0/1。组合要求全轨迹准确率 `>= 75%`（单侧下界 `> 70%`）；对 `S0 / erased / swapped` 各领先 `>= 15 pp` 且配对差下界 `> 10 pp`（并过精确单侧 McNemar）；对关闭动态读的本模型领先 `>= 5 pp` 且配对差下界 `> 0`；对强 `A3` 非劣（配对差下界 `> -5 pp`，超越另报正差证据）。
- **唯一一次 `GRAY_RETEST` 条款**：仅当 Gate 2 首看未过、且所有失败点估计/置信下界距门线均 $\le 2/512$、精确检验至多差 2 个不一致对胜票、其余条件全过时触发；锁定原 checkpoint/提示/解码/阈值，由盲审员解锁预封存另一批 512 合成 $N=1024$ 按终看预算重裁。无二次灰带；完整性、盲法、数值核与 Gate 0 绝无灰带。
- **Gate 3（条件化 9B → 27B）**：仅 4B Gate 0–2 全部 `PASS` 后解锁，使用 `P1` 两折独立留出岭回归选层（只锁定一次）+ NF4 纯文本/条件 KL 双对照。
- **Colab CLI 算力合同**：BF16，每阶段训练上限 2,048 样本；按固定顺序轮询 A100/L4，训练前先用开发集实测前反传与真实自回归吞吐并留 15% 余量；单轮硬上限 120 分钟（含上传清理）；任何退出路径均先落盘预测与日志，再释放 assignment 并核验 **`Active assignments: 0`**。

---

## 四、Lean 4.36.0 五大主定理与分支 / CI 规范

- **分支起点**：从 `origin/research/stage9-cloud-integrated @ 9a5e05c` 创建 `research/stage10-obs-to-operator-v2`（确保 `research/stage9a/` 树 OID 精确等于 `9a5e05c:research/stage9a`，永不触碰）。按路径白名单纳入 `330c452:research/observation_to_operator/`，锁死 `U5(67d3ff7) / U3(06534bc) / P3(ba41132) / P1(b63af78)` 依赖引用；全部新产物写入 `research/stage10/`。
- **新增 5 条主定理（`research/stage10/formal/Stage10TheoremSuite.lean`）**：
  1. **单锚不可辨识与反例**：同披露双世界、任意预测器二点最坏误差下界 $(M-1)/2$、无约束类上单点精确缩放相对 flat 的任意坏反例；
  2. **投影可见性与共线盲区**：非零 $x$ 时 $Q=0 \iff y \in \mathrm{span}_{\mathbb{C}}(x)$，$K=1$ 必然退化，且多锚共线整带相位跳变仍使 $Q=0$；
  3. **相对回退的鲁棒安全收缩**：在 $B_A, B_E$ 与正交分解和安全门前提下，证出 $\|\hat C_E - C_E\|^2 - \|b_E - C_E\|^2 \le -\hat\alpha_{\mathrm{safe}}^2 d^2$（含 $d=0$、拒绝分支与边界等号）；
  4. **算子误差到离散决策的余量传递**：固定幅度阈值单点保类（余量 $>\epsilon$）与成对幅差 $>2\epsilon$ 保序推论（含相等向上归类约定）；
  5. **门控状态算子的秩分离**：在维数 $d > r$ 的可达子空间上，非零标量衰减门差 $(g_1 - g_0)I_d$ 无法被任意固定 rank-$r$ 加性映射处处实现。
- **GitHub Actions CI（`.github/workflows/stage10-lean-and-audit.yml`）**：强制校验 `research/stage9a` tree OID == `9a5e05c:research/stage9a`；锁定 Lean **4.36.0** + Mathlib revision + `-DwarningAsError=true`；每条新主定理检查传递 `#print axioms` 严格属于 `{propext, Classical.choice, Quot.sound}`（零 `sorryAx`、零 `ofReduceBool`）；独立检查历史基线复现与零泄露卫生（`HYGIENE_HITS = 0`）。

---

## 五、五角色零碰撞 Teamwork DAG

| 角色 | 唯一写域 | 职责与交付 |
|---|---|---|
| **`formal-integrator`** | 分支初始化、`research/stage10/{common,formal}/`、`.github/workflows/`、依赖锁 | Wave 0 建分支+白名单引入+公共 schema；Wave 1 证死 5 条 Lean 4.36.0 定理与 Actions CI；Wave 2 卫生审计、提交推送并确认 CI 全绿 |
| **`blind-auditor`** | 私有 `truth` 隔离目录、最终 `research/stage10/verdict/` | Wave 0.5 封存 4B 合成盲集（Gate 1 / 原子复核 / Gate 2 首批 512 / 灰带预留 512）与 CSI/SDR 盲评契约；Wave 1–2 签收 emit SHA-256、核查 $Wq_t$ 数值核、执行精确统计裁决（含唯一一次 `GRAY_RETEST` 授权）并发布三元独立终裁 |
| **`csi-worker`** | `research/stage10/csi/` | Step 1A：共用复预测器（$K=1..4$ 相对回退安全收缩与证书）、双评分入口（复数 L2 + 冻结 85K GPT 共同盲域/历史重放）、保类/保序余量覆盖报告 |
| **`sdr-worker`** | `research/stage10/sdr/` | Step 1B：三数据集严格因果 `visible_view`、`emit` 与 `truth` 隔离；435 MHz 逐 TTI 回放与重锁恢复账本、Pluto 因果同步锁定、CTTC 9 capture 自然+受控双臂 |
| **`qwen-worker`** | `research/stage10/qwen/` | Step 2：真实 `Qwen/Qwen3.5-4B` 内部动态读端口实现、参数白名单、Colab CLI 轮询 A100/L4 执行 Gate 0 → Gate 1 →（通过后）Gate 2 全配对消融 →（全过后）Gate 3，全路径强制清理至 `Active assignments: 0` |
