<!-- Dot2API Archival Provenance -->
- **Task**: Q5 / 多页流式射频 + 统一 CSI/DoA + 通用大底座低成本缝合蓝图 — Q5: 超越单页 92-Token — 任意时长流式 I/Q、多源 CSI/DoA 统一契约 (canonical_em_v2) 与 7B–70B 大模型即插即用缝合扩展律
- **Dot2API Task ID**: `task_185643546f002fa1ac64ffc4f78d7f69`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Target Branch**: `research/dec08-dot-q5-em-foundation-scaling`
- **Base Commit**: `51bf031b44ea2054afb2f67a49a4c967644511fc`
- **Completed At (UTC)**: `2026-12-08T21:35:22.968232Z`

---

# Q5：canonical_em_v2｜跨页时间、复相位与跨宿主可验证接口

**结论。** 把“同一记忆”定成可冻结、可校验的**观测档案版本**，另设“只用同一有限宿主前缀”的严格实验臂。前者允许事后查其不可变外存，但不能称为后者。首验：在未知问题前一次入库两段民用接收 I/Q，附件不变；先后问幅度、有符号跨页相位、定位、重锁是否仍可比。正常桥须翻转反事实双胞胎的答案；未知重锁不应硬猜。GPU 和真实宿主均未运行。

## 1. 先校准基线与尺度

- 定版源码：[页常数与类型](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L26-L67)、[多页拼接与实际限额](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L809-L912)、[去重所有权](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L1114-L1165)。**8192 个复样本/页**（非4096），64 raw（128 个复样本/槽）+24 spectral+4 meta=92，重叠1024，hop 7168。去重限于同次采集的重复样本，不可将两次独立观测作重复抹掉。
- 连续无缺失单通道，N>0 时 P=1+ceil(max(N−8192,0)/7168)。10^6 → 140 页 /12,880 tokens；10^8 → 13,951 页/1,283,492 tokens。基线最多 16/32 页（≤2K / >2K 的工程 cap；另扣提示和答案）；16/32 满页分别覆盖 115,712 / 230,400 独立样点。新检索用 r≤floor((C−text−answer−summaries−coordinate_tokens)/92)，若继承现实现另施硬 cap；额外坐标或桥 token 不能偷偷算在 92 内，或者用无新增序列槽的 sidecar。
- 原始 complex64 为 8/800 MB（十进制；单通道，不算索引）；将所有页物化为 d=2560 的 BF16 embedding 反而要 65.9456 MB / 6.57147904 GB，未算 KV、重复磁盘开销；优先保源字节、稀疏索引和稳定解码器，按需投影。若源是 interleaved int16 IQ，载荷另计 4N bytes。shape 本身不是压缩率。
- 入库：顺序 decode → 页/成块遮罩与时钟段 → 低分辨率层级 envelope / signed-frequency tile / coherence + 置信度与可选学习索引 → 内容寻址原始档案、物理坐标到 shard/range 的索引与版本及遮罩。档案和索引在问题前冻结，问题不可参与写；每次问答从同一版本 fork。对信号评分只使用模型可见物理量；哈希、文件名、设备/会话、答案和划分仅作档案/审计，不喂宿主。引用可返回原始区间和证据类型，外部只验证 provenance 而不替模型求答案。
- 分开基准：(A) 同一不可变宿主快照、禁回读；(B) 同一档案、问题到来后最多 r 页，可重读，记所有 I/O；(C) 给正确页的 oracle 与 DSP 全记录；另有无附件、仅索引、随机页、随机错位。正确页→答案失败和选页失败分列；两段联合证据以两页都命中为 hit，报告完整召回、拒答和超预算比例。全局 sum/占比等可在入库另存确切泛用统计，但任意问题没有免费通用摘要。不能把 oracle 页选择泄漏到 A/B。
- 常规顺序入库至少读一遍 O(N)；固定尺度 FFT 前端逐页，工作集 O(W) 加索引缓冲；总档案通常 O(N) 并且多通道乘通道数，P 页目录 O(P)。树上定址可 O(log P+r)，任意语义相似搜索在最坏情况下可扫 O(P)，固定 top-r 可能漏。宿主现场 tokens O(C)，非其 attention 时间 O(C)，更非系统 RAM/盘 O(C)。稀疏大断档用区间而非按绝对 tick 跨距分配。若只给有限 b 位且禁回读，允许问任一位置的独立 ±1，两个源若冲突必在某位置答错，零错需 b≥N；平均均匀位置误差 p≤1/2、均匀独立 bits 下 b≥N[1−h₂(p)]（条件熵次可加与每位二元 Fano）。不是所有真实民用信号/有限任务的普适下界。

## 2. 跨页坐标与相位参照

- 归档事实和估计分层。原始样本、dtype/endian/I+jQ/频谱正负号、幅值单位、AGC/校准、饱和及增益超限、真实有效 mask、rate_num/rate_den、clock_epoch、start_tick:int64、offset:int64、tick stride／非均匀时间表、参考频率/参考来源、重锁与缺采、几何 basis 放 manifest；若时间不具 UTC 锚点仅称本地时钟整数。重启、回绕、采样率/调谐变化分段，钟间映射有协方差；绝对时间或机型非任务所需不直接进模型。先做有符号整型差/有理数取模，再转计算精度；BF16/FP32/RoPE position 不作绝对 sample ID。旧 [offset 可见量是 log/归一](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L555-L573)。若宿主需要精确区间用分块整数码和可逆解码单元，不能默认为读出 FP64 精确。
- 定约测量 z_p[n]=g_p[n]x[n]；在同一已校准连通分量 g_p=e^{i(phi_p+2π nu_p(n−n_p)/f_s)}，其中 phi 是 n_p 的参考相位，nu 用 Hz。恢复的有向边为 (z_q[n_j]conj(g_q[n_j]))·conj(z_p[n_i]conj(g_p[n_i]))，连同两端能量/尺度、有效位与有符号 lag。公共全局 U(1) 不影响；交换端点令虚部反号；不能分别把每页转到自身首样本为实后丢弃旋转角。不可把接收参考载频、估计基带 CFO 与物理源载频混为同一值。
- 对同一真实时间支撑内的常相位 rechart，用 s=Σ w z_q conj(z_p)，lambda=s/|s|；记录归一相干度、残差、独立有效样本/不确定度与支持区间。仅在候选常偏置模型下有意义；同源重叠切片并非独立校准样本。转速未知按多 lag 保留可能斜率与整数绕回数，展开需带宽/时基外部约束；多路径、移动或多源变化可与接收机变化混淆。图上仅使用可靠边传递，闭环残差、间距及跨共享边协方差检查，不横跨未知重锁。连接不是靠“存在重叠”自动建立；无共同 tick/信标的不同采集不能凭重叠页号恢复相位；反过来，丢包不必然重锁。
- 无桥重锁的两个可行世界：第二段物理 x' = exp(iθ)x，receiver ref g'=exp(−iθ)g，相同 z、相反跨段相位均可。弱/静默、未知参考、采样梳状造成的 CFO 等价类不是零相位。输出 known / interval or alias set / not identifiable + 所缺校准；仅在明示噪声先验且有校准时附概率。频差误差 δν 在 Δt 的相位外推误差约 2πΔt δν，另加时钟不确定等，不能把短窗精度外推为长录制保证。[Task A：跨块相干、CFO 及可辨边界](https://github.com/20171806011/EM-FloatFormer/commit/1cf93ea907d31edcc685f36b4581e9d9f833fbf7)。

## 3. 类型化 CSI、阵列与偏振

- 输入 H complex[B,T,A,K]，同形有效/饱和/校准遮罩，实际 packet ticks/epoch、非均匀 f_Hz、A 的具名端口与位置/姿态/极化基矢/手性、校准作用域/不确定度、复相位参考族、比例/单位；B 是批而不是有向采样轴。A 是有完整映射的 (RX site,pol,可选TX端口) 积轴或另存显式 TX 等轴；双极化两通道非两天线位置。阵列的原始多通道 IQ 为有标签 [B,T,A]，非 CSI 的 K。R/L 旋向、V/H、坐标系未给就存 unknown，不从索引猜。接收 Jones 向量/相干矩阵 J=zzᴴ 在已知幺正换基 U 下相应为 Uz/UJUᴴ；不是对坐标系变换盲目不变。有已知符号约定才能报 Stokes V；未知增益/每阵元相位时不能凭阵列下唯一方向/极化，镜面或格栅瓣/同极化轴退化可能存在。不要宣称有任务头能解决物理不可辨。
- 全数据无损归档；生成规则化的 masked patches，一次覆盖所有有效(t,a,k)，相邻 tile 可冗余计算但 owner 唯一；mask=false 与 measured zero 分离，missing 可能为 NaN 应先 mask 后统计；同 tick 依据明确 acquisition occurrence 区别，重复坐标无 tie key 拒绝。重排轴时同时重排数据、物理坐标、掩码、basis，canonical 输出应相等；同名连续坐标不能指代不同硬件。对 (t,k) 固定求有向天线边；固定 (t,a) 求真实频差上的复边；局部增益随值保存。旧 [CSI 只收单条 T,A,K；超64频点和默认16包会抽样](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L1207-L1269)；不可作为无损 v2 对照。
- 留 recording/session×device×环境，连同重叠页与同次轨迹绑定分割；盲测 domain only、mask/shape、coords/time/length、增益/AGC、noise-floor、shuffle signal within strata；在共同支持做重采样/遮罩互换、真值不变的设备/格式交换及信号换、同元信息的真值反转。预先锁 balanced acc/两物理 twin 同时正确、定位重叠/漏检、拒答覆盖风险与按 recording cluster 的置信区间。能识别设备≠用了设备猜答案；不能识别设备≠证明无标签捷径。加一个实际“无共同支持”分层结论，不要求既完备保留物理几何又普遍消除设备指纹。

## 4. 跨宿主：原生旁路，不是乘零

- 公开 [硬门控](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/gated_lora.py#L143-L193)、[forward 早返回](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/gated_lora.py#L270-L286)、[根快照 key](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/gated_lora.py#L435-L456)、[Task B：迁移与门控边界](https://github.com/20171806011/EM-FloatFormer/commit/5a73777a1ac82ff27bb56eb192b21d3f889c2e50)。
- Router 首先检查 request/session 经验证的附件事件与 prior latch；无附件、无先前信号：同原生模型权重、tokenizer、模板、token IDs、序长、RoPE、mask、backend、dtype、shape、RNG 等，不经过 encoder/projector/adapter，不插占位、不合并 LoRA、不复用别的信号 KV；元信息不能仅凭同文件名。观测到全零的有效录制不是 absent，应进 signal 路。全缺失附件按明示缺证处理，不伪造静默；权限之外不读。对有信号会话后续问题 fork snapshot，latch 和 KV/按层 recurrent/conv 状态、RoPE offset、坐标和 adapter/index 版本一起保存。新附件、更新或 reset 均按新版本；混批 strict parity 要拆并与**同样原生 batch shape**比，或单请求确定性双跑。若后端不确定，标 noncertified，另报容差，不叫 bit-exact。比 logits bytes、逐步 greedy token 和所有可访问缓存 bytes，prefill 和 decode 分开，signal/clean 交替与并发检查，断言三个模块调用次数全零。
- CPU cold start：先跑物理逆路（源格式与 BF16、越界、静默分开）、上述测试；按宿主宽度做固定 per-type QR，实 FP32 master，冻塔；d 太小对列满秩时换结构或降维并诚实标有损。用少量原生文本估范数/协方差，仅调 β，不视为语义学习；再做计算可承受的 projector-only（同附件多题、独立物理 pairs 64/256/1024 的训练规模可做阶梯，与 heldout 不交叠）；仍无合法增益才对目标层开 prefix-latched 低秩 adapter。实际宿主每档在相同校准预算、种子、dtype、上下文和解码协议上重测；不能直接搬一个不同宽度/分词器/残差基的 LoRA。若宿主接口不给 embedding/adapter，用文字工具的证据明确标非原生。
- 模型箱：[Qwen2.5 7B](https://huggingface.co/Qwen/Qwen2.5-7B-Instruct)、[14B](https://huggingface.co/Qwen/Qwen2.5-14B-Instruct)、[32B](https://huggingface.co/Qwen/Qwen2.5-32B-Instruct)、[72B](https://huggingface.co/Qwen/Qwen2.5-72B-Instruct) 作为同族规模扫描；另保留旧混合架构对照，与同量级另一宿主检验家族外泛化。给出预先规定的 host revisions、共享 DSP oracle、同一单位容差与成对反事实、证据定位、拒答、连续问及局部修正，clean 原生 parity；统一 FLOPs/时限与统一样本两个公平口径分开。示例工程准入（未测）：同配 clean 零错、候选页→答案和端到端 recall 单报、独立 test twins 的物理准确率收益相对最强无信号捷径 95% 单侧下界>0；更严格任务门槛须在见盲测前给出，不凭单个 seed 最优挑选。
- 资源/速度：Npar 参数权重下界近似 2×Npar bytes BF16、0.5×Npar 理想 4-bit；标称 7–72B 约14–144 GB /3.5–36 GB，不含元数据、缓存、激活、量化 scales、加载峰值和 host offload；具体 checkpoint 用实际参数数目和文件字节，绝非能上某卡的承诺。普通 GQA 全注意力的整批 KV≈2×B×L_attention×C×h_kv×d_head×bytes_per_element（每序列取 B=1），混合另加 recurrent/conv 等。冷启动 I/O 至少读取所需权重字节/可用带宽（若已热存则归入 warm）；测 cold load、每千万样点 ingested、index lookup/bytes/页数、project、prefill/TTFT、decode tok/s 与总 p50/p95，冷/热与并发单列；真实长录、真实宿主 7–72B 性能、GPU能耗均未测。
- 观测条件导致两世界同输入不同目标，或外存禁用下有限位随机访问下界，才是严格不能。无输入接口是具体宿主约束；RAM、估计噪声、prefill 延时、单一训练失败和 72B 未测都不是证明“所有架构不可能”。

## 5. 可复核

运行同目录 `python canonical_em_v2_test.py`，Python 3.12.16、标准库，无安装/下载权重。**7/7 PASS**：两种长序列页数；256 对独立已知页参考且绝对 tick>2^56，signed complex residual max 1.72e−16；无桥重锁/静默/无效边；同相位差重叠与零重叠；CSI 的 24 种轴排列及反序坐标、94/120 有效格，掩码污染不影响，有效零保留；KV 型/递归型/混合型三个确定性玩具宿主的全 logits 和 cache 打包逐字节 native 相等，实际零附件与全零信号区别；两个同功率索引却相位相反的例子。此脚本是新合同最小参考实现，未执行仓库 PyTorch、训练、量化部署或真实 7–72B；未 push。脚本 SHA256 `ab22e12dc3ccfb3d76c868ce1767fd8049990b21a07a113c2814d1623f2b25f7`。

## 6. 哪些能力适合缝合，哪些应交回物理工具
这张表按可辨/实时和输出用途分，不用“7B 低、72B 高”代替工程实测。
| 任务区域 | 哪条路径可合理尝试 | 预头约定 |
|---|---|---|
| 可观测、非严格实时的感知描述/异常解释/证据定位 | 冻塔 + 小桥，必要时检索经授权的本次民用录制；给出时间、频率窗、置信和反事实 | 按独立会话分组的事件 AP/每小时误报、证据 IoU/检索召回、改变正确物理因素时答案的转向 |
| 多现象因果推理、图文+RF 联合排查 | LLM 合并多个带来源的证据、陈述竞争解释、请求明确补测；不把相关当因果 | 受控干预下正确区分、缺证拒答与 coverage-risk、无关证据替换保持不变、同一附件多题 |
| 高阶调制的 BER、窄带低 SNR 的亚 bin 频率估计 | 把高带宽精确计算留给可验证的 DSP/联合估计工具，宿主做问题路由与结果解释；不保证通用 bridge 会保留相位/似然所需信息 | BER/EVM、符号/位同步、有偏/无偏误差与置信、频偏在不同窗长度/SNR 下的分层 RMSE/离群率；比较在**相同观测**的基准而非假设亚 bin 不可能 |
| 微秒级闭环的民用接收机控制 | 原生 DSP/确定时延固件承担闭环；LLM 可做慢速实验诊断，不介入硬实时关键路径 | 对已核实平台预注册 p99 与 deadline misses、最坏队列/IO/抖动、失效时退化；通用生成模型处理不够快是特定预算下的结论，不是无条件架构不可能 |
严格天花板来自同观测异真值、定长记忆容量和指定硬件时间工期，而不是“语言模型天生不理解某一类物理量”。

## `canonical_em_v2_test.py` 完整复现
```python
"""CPU-only, stdlib, standalone contract fixtures, not a production encoder/LLM benchmark."""
from __future__ import annotations
import cmath, hashlib, itertools, math, random, struct, unittest
from dataclasses import dataclass

W, H, L, TAU = 8192, 7168, 92, 2*math.pi
def pages(n): return 0 if n == 0 else 1 + (max(n-W,0)+H-1)//H
def ph(cycles_num, den): return cmath.exp(1j*TAU*((cycles_num % den)/den))
@dataclass(frozen=True)
class Ref:
    epoch: int; n0: int; phase0: float; slope_num: int; slope_den: int
    def rot(self,n): return cmath.exp(1j*self.phase0)*ph((n-self.n0)*self.slope_num,self.slope_den)

def edge(zi,ni,ri,zj,nj,rj,valid=True):
    """Convention measured z[n] = phase_ref[n] * canonical[n]. Independent epochs have no bridge here."""
    if not valid or ri is None or rj is None or ri.epoch!=rj.epoch or not zi or not zj: return None
    return (zj*rj.rot(nj).conjugate()) * (zi*ri.rot(ni).conjugate()).conjugate()

def offset_est(a,b,mask):
    # Same physical ticks in two OBSERVED overlapping recordings, constant chart offset only.
    vals=[(x,y) for x,y,m in zip(a,b,mask) if m]
    c=sum(y*x.conjugate() for x,y in vals)
    if not vals or not abs(c): return None
    rho=abs(c)/math.sqrt(sum(abs(x)**2 for x,y in vals)*sum(abs(y)**2 for x,y in vals))
    return (c/abs(c),rho)

def csi(Hv,M,axes,order='BTAK'):
    """Gather valid cells keyed by coordinates; axes are labelled; masked storage may contain NaN."""
    if len(order)!=4 or set(order)!=set('BTAK'): raise ValueError('untyped/invalid axes')
    if any(len(set(v))!=len(v) for v in axes.values()): raise ValueError('ambiguous coordinates: supply tie keys')
    out={}
    for idx in itertools.product(*(range(len(axes[k])) for k in order)):
        x,m=Hv,M
        for i in idx: x,m=x[i],m[i]
        if not m: continue
        if not (math.isfinite(x.real) and math.isfinite(x.imag)): raise ValueError('nonfinite observed')
        tag=dict(zip(order,idx)); key=tuple(axes[k][tag[k]] for k in 'BTAK')
        out[key]=x
    return out

def fixture(order,axes,poison=complex(float('nan'),0)):
    def rec(d,tag):
        if d==4:
            b,t,a,k=[tag[s] for s in 'BTAK']; site,pol=a
            m=(t+site+pol+k+b)%4 != 0
            z=0j if (t+site+pol+k+b)%7==0 else (1+site+pol*.5)*ph(t+3*k+2*site-5*pol+b,19)
            return (z if m else poison),m
        vals=[rec(d+1,dict(tag,**{order[d]:x})) for x in axes[order[d]]]
        return [z for z,m in vals],[m for z,m in vals]
    return rec(0,{})

def pack(x):
    if isinstance(x,tuple): return b'('+b''.join(pack(a) for a in x)+b')'
    return struct.pack('>d', x)
class Host:
    """3 deterministic toy cache styles: attention-like list, recurrent scalar, hybrid. No model loaded."""
    def __init__(self,style): self.style=style
    def f(self,ids,carry=((),0.0),adapter=None):
        kv,s=carry; out=[]
        for tok in ids:
            if self.style!='recurrent': kv=kv+(math.sin(tok/5),)
            if self.style!='kv': s=0.375*s+math.cos(tok/3)
            v=math.fsum(kv)/max(1,len(kv))+s+(adapter(tok) if adapter else 0.)
            out.append((v,-v,0.25*v))
        return tuple(out),(kv,s)
class Bridge:
    def __init__(self,host): self.host=host; self.projects=0; self.adaps=0
    def project(self,observed): self.projects+=1; return [int(3+abs(observed[0]))]
    def adapt(self,tok): self.adaps+=1; return 0.1+tok/97
    def run(self,pre,post,observed,carry=((),0.0),latched=False):
        if observed is None and not latched:
            # EXACT native input, no placeholders/mask/position/weights changes.
            return self.host.f(pre+post,carry)
        if latched:
            ids=pre+([] if observed is None else self.project(observed))+post
            return self.host.f(ids,carry,self.adapt)
        o,c=self.host.f(pre,carry); oo,cc=self.host.f(self.project(observed)+post,c,self.adapt)
        return o+oo,cc

class CanonicalTests(unittest.TestCase):
    def test_budget(self):
        self.assertEqual([pages(n) for n in [0,1,8192,8193,10**6,10**8]], [0,1,1,2,140,13951])
        self.assertEqual(13951*L,1283492)
        self.assertEqual(140*L,12880)
        self.assertEqual([W+(p-1)*H for p in [16,32]], [115712,230400])
    def test_tick_and_gauges(self):
        n0=2**56+37
        self.assertEqual(float(n0),float(n0+1)) # fp64 cannot encode ticks; subtract int before reduction
        rng=random.Random(52); maxerr=0
        for rep in range(256):
            n=n0+rng.randrange(400,7500); m=n+rng.randrange(2000,7001)
            a=Ref(3,n0,rng.uniform(-3,3),rng.randrange(-15,16),997)
            b=Ref(3,n0+H,rng.uniform(-3,3),rng.randrange(-15,16),1009)
            x=(.4+0.1j)*ph(n-n0,211); y=(-.2+0.6j)*ph(m-n0,211)
            actual=edge(x*a.rot(n),n,a,y*b.rot(m),m,b)
            maxerr=max(maxerr,abs(actual-y*x.conjugate()))
            # A different known coordinate convention must not alter signed bridge.
            z=Ref(3,n0+H,.71,-19,1007)
            self.assertLess(abs(edge(x*a.rot(n),n,a,y*z.rot(m),m,z)-actual),1e-14)
        self.assertLess(maxerr,1e-14)
        print('cross-page gauge: 256 fixtures; max complex residual',format(maxerr,'.3g'))
    def test_relock_and_nullspace(self):
        a=Ref(0,0,0,0,1); b=Ref(1,3,0,0,1)
        self.assertIsNone(edge(1,0,a,1j,8,b)); self.assertIsNone(edge(1,0,a,1j,8,None))
        self.assertIsNone(edge(0,0,a,1j,8,a)); self.assertIsNone(edge(1,0,a,1j,8,a,False))
        # Two physically inequivalent answers, same observed post-relock samples via receiver rephasing.
        alpha=ph(1,4); ys=[1+1j,2-.5j]; ys2=[v*alpha for v in ys]
        self.assertTrue(all(abs(v-w/alpha)<1e-14 for v,w in zip(ys,ys2)))
        self.assertGreater(abs(ys[0]-ys2[0]),1)
        # Known positive support on a grid doesn't uniquely determine signed continuous frequency.
        self.assertTrue(all(abs(ph(t*3,20)-ph(t*13,20))<1e-13 for t in [0,2,6,14]))
    def test_overlap(self):
        x=[ph(i*i,89) for i in range(37)]; q=ph(19,101)
        out=offset_est(x,[v*q for v in x],[i%4!=0 for i in range(37)])
        self.assertLess(abs(out[0]-q),1e-12); self.assertAlmostEqual(out[1],1.)
        self.assertIsNone(offset_est(x,x,[False]*37)); self.assertIsNone(offset_est([0j]*37,x,[True]*37))
    def test_csi_axes(self):
        axes={'B':[0,1], 'T':[0,3,11,99], 'A':[(0,0),(0,1),(2,0)], 'K':[-7,-3,0,4,9]}
        h,m=fixture('BTAK',axes); expected=csi(h,m,axes)
        self.assertTrue(any(v==0 for v in expected.values()))
        n=0
        for perm in itertools.permutations('BTAK'):
            order=''.join(perm); aa={k:list(reversed(v)) for k,v in axes.items()}
            hp,mp=fixture(order,aa,poison=complex(-1e99,2e99))
            self.assertEqual(csi(hp,mp,aa,order),expected); n+=1
        print('CSI:', n, 'axis permutations, both coordinates/payload reordered;',len(expected),'valid cells / 120')
        # Signed cross-channel edge for a common time/frequency depends on declared physical polarization basis.
        for (b,t,a,k),x in expected.items():
            if a!=(0,0) or x==0: continue
            y=expected.get((b,t,(0,1),k),0j)
            if y!=0:
                g=y*x.conjugate(); self.assertGreater(abs(g.imag),1e-3)
                self.assertAlmostEqual((x*y.conjugate()).imag,-g.imag); break
        else: self.fail('no valid directed edge')
    def test_clean_dispatch(self):
        for st in ['kv','recurrent','hybrid']:
            h=Host(st); br=Bridge(h); pre=[3,1,4]; post=[5,9,2]; direct=h.f(pre+post)
            self.assertEqual(pack(br.run(pre,post,None)),pack(direct))
            self.assertEqual((br.projects,br.adaps),(0,0))
            os,cs=br.run(pre,post,[0j]); self.assertNotEqual(pack((os,cs)),pack(direct))
            self.assertEqual(pack(os[:len(pre)]),pack(direct[0][:len(pre)]))
            self.assertEqual((br.projects,br.adaps),(1,1+len(post)))
            self.assertEqual(pack(br.run([],post,None,cs,True)),pack(h.f(post,cs,br.adapt)))
            # Start a separate clean session after attachment: no carry, gate, or placeholder inherited.
            before=(br.projects,br.adaps); self.assertEqual(pack(br.run(pre,post,None)),pack(direct))
            self.assertEqual((br.projects,br.adaps),before)
    def test_index_is_not_evidence(self):
        # Coarse pre-question power summaries (same immutable index), opposite unseen target phase.
        xs=(1+0j,1j); ys=(1+0j,-1j)
        key=lambda seq: tuple(abs(z)**2 for z in seq)
        self.assertEqual(key(xs),key(ys))
        self.assertEqual((xs[1]*xs[0].conjugate()).imag,1)
        self.assertEqual((ys[1]*ys[0].conjugate()).imag,-1)

if __name__=='__main__': unittest.main(verbosity=2)
```
主审独立重跑 7/7。全部为只读审稿及合成验证，不改仓库或消费。
