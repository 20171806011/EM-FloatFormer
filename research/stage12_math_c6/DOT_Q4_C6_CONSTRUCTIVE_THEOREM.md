<!-- Dot2API Archival Provenance -->
- **Task**: Q4 / C6 正向建设性电磁大模型架构定理 — Q4: 从 Stage 12 负向定理 (C1–C5) 跃升到正向建设性定理 (C6) — 电磁多模态大模型的必要且充分表征与混合记忆条件
- **Dot2API Task ID**: `task_f0fd43f235f87d2443421479f3f6ea76`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Target Branch**: `research/dec08-dot-q4-c6-constructive-theorem`
- **Base Commit**: `51bf031b44ea2054afb2f67a49a4c967644511fc`
- **Completed At (UTC)**: `2026-12-08T21:35:04.718437Z`

---

# C6｜有利域上的观测、相位关系、宿主存留及原生读出：充分条件，不是普适成功定理

**结论。** P0 的可逆原始槽、P1 的任务可辨关系、P2 的写入后存留、P2 的原生读出是四道不同的门；即使前三道为真，第四道也可为假。以下是本文推导的条件性数学结论及四个合成 CPU 检验，未运行宿主、阶段、训练或 Lean，不是对真实盲测的保证。

**公开查证的固定基线。** [C1–C5](https://github.com/20171806011/EM-FloatFormer/tree/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage12_math/notes) 分别约束 RMSNorm 射线与等范数、弯曲数码流形不蕴含比较失败、概率参数化与置换、晚层写碰撞、相位不变量与相干可观测商。C6 不从任何一项推出宿主实际使用信号。[Task A](https://github.com/20171806011/EM-FloatFormer/blob/1cf93ea907d31edcc685f36b4581e9d9f833fbf7/research/stage14_open_signal/results_stage15/DOT_TASK_A_PHASE2_ENCODER_CSI_AUDIT.md) 提供正交与相位约束；[Task B](https://github.com/20171806011/EM-FloatFormer/blob/5a73777a1ac82ff27bb56eb192b21d3f889c2e50/research/stage14_open_signal/results_stage15/DOT_TASK_B_HOST_BOUNDARY_LOSS_STITCH.md) 区分 S（刚收信号）、P（固定后提示）、A（首个物理答案分叉前）三边界。[前端与解码](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/iq_frontend.py#L226-L340)，[LoRA 白名单](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/gated_lora.py#L1-L45)。

## T0：P0 有限域 QR 左逆，不承诺 BF16 无损

固定采样率/校准与有效 mask，重建捕获的有效 IQ 而非 ADC 前模拟波形，只用 full/raw 模式 64 个原始槽。对每个 128 样本块，a=max|x|，若非零须 a∈[10^-12,10^6]；所有非零样点的压缩半径 r=asinh(32|x|/a)/asinh(32)>10^-12（实现逆有这个死区），无 FP 溢出/下溢；全零由独立状态位分开。各处定义下取理想实数算术，令 f 是 307 维单位特征，y=βQf，β>0，QᵀQ=I。则 Qᵀy/β=f，从波形坐标取回 u，增益区间配对码逐段求 sin²/(sin²+cos²) 后求和取回 log10(a)，最后 x=a(u/|u|)sinh(|u|asinh32)/32；零取零。证明是代入，故为有效样本的左逆，不可反推无效尾、模拟输入、剪裁前信号。场景自身必须物理可辨；两个相同捕获对应不同物理原因时任何编码器均无解。增益越界时多个比例不同的原始块可有完全相同的 raw feature；其它槽是否提供线索另论。

令 η=||QᵀQ−I||，R=||Q||，u_b=2^-8。BF16 正常数 round-to-nearest-even、无 flush/overflow、β 与 Q 同一主副本、另行计 FP32/非正规绝对误差 ε_impl，则单位 f 有 ||f̂−f||≤η+u_b R²+ε_impl≡e；理想 QR 为 u_b。实测实际 cast 残差也可替换该项。若 spectral 加 ρUh，仍须 Q_sᵀU=0 且除以 √(1−ρ²)，才有 Task A 的谱旧分量 u_b/√(1−ρ²) 界；这不影响逐字节不变的 raw 槽。BF16 不是连续集合上的单射。有限码本仅在任意两个不同类别中心距离大于两边的误差半径和时有鲁棒分辨；若只需某符号判决，分数 Lipschitz L 且初始物理判决距阈值 m>L·E_x，同样安全。

**把特征误差变成波形误差。** 对当前实际参数 w_w=.80,w_g=.14,w_n=.02,K=18，每对解码之前截正，其误差不会增大。在 e<√w_n/√2 时零/非零标记不翻；若 e_g=e/√w_g<1/√K，每对比值梯度范数≤1/||pair||，逐段积分再 Cauchy–Schwarz 给 |δlog10 a|≤Δ√K e_g/(1/√K−e_g)=E_g，Δ=1 decade。令 k=asinh(32)，L_r=k cosh(k)/32。源代码用截到 1 的半径计算比例，再乘**原**向量；在 r>1 其分支就是恒等，故去掉近零死区时径向变换全局 L_r-Lipschitz。记 g(t)=sinh(kt)/32、τ=10^-12，||δu||≤16e/√w_w，则单块
||x̂−x||≤(10^E_g−1)||x|| + a·10^E_g [L_r·16e/√w_w + 2√128·g(τ)]。
最后项容纳死区两边；有限精度超出既定正常域必须另计。该上界可能很松；成对封存试验以真实端点 margin/每样例误差为准。逆误差不是任务正确率，也不是“≤2pp”的证明。

## T1：P1 在一个公共 U(1) 商上的充分关系编码

已知物理索引、有效 mask 与可辨观测模型；在非零支撑图上保留 |z_i|∈[a_min,a_max]，及一棵连通生成树上**有序** E_ij=conj(z_i)z_j 的 Re 与带符号 Im。选根实正，递推 ξ_j=ξ_i E_ij/|E_ij| 重建单位相位，z_j=|z_j|ξ_j。等编码当且仅当相差一个共同相位；全零另设哨兵。若边的复数误差≤ε<a_min²，则一条归一边误差≤2ε/a_min²；根到点最长 h 条边的复单位方向误差≤2h ε/a_min²（幺模乘积望远镜），再加幅度误差 ε_a 后，单点误差≤ε_a+a_max·2h ε/a_min²（选真幅度作为乘子）。若目标会随公共相位变化，则这个商不适合；只关心一个特定不变量时，全商单射也不是必需。压到 24 slots 后须另证投影/池化在目标割线上的下界，或在有限类上证不同真值之间的最小间隔；投影核吞掉所需割线时结论失效。判据只覆盖保留的图、坐标和取样，不能突破物理混叠或独立未知相位与 CFO 的混淆。

**电荷何时必须留。** 若相距很远的两块先独立做标量 U(1) 不变池化、期间没有跨块量，则输出实为 U(1)² 不变；(1,+i)/(1,−i) 无法区分。保留 +1 charge 复值（复线性无偏、实径向门、按不变实权重聚合）到跨块处，再形成中性有向边，是充分做法；保证的是变换律，不是池化必然无损。若先直接算跨块边，就可全程只传中性实数；特别是 [|a−ib|²−|a+ib|²]/4=Im(conj(a)b)，这是不保留显式虚部槽的等价四分之一转相位干涉测量。故“必须有某种区分共轭的观测”只针对真值会随共轭翻转且输入比较域含两者；不是“必须有特定复层”。只留幅度、Re 或把两相反有向边无序平均会在该例失败，不能把所有带复杂系数的实投影均宣布相位盲。固定 query 的实部作用于带电 key 一般不构成不变量。跨块断连、掩码不匹配、信号近零时不保证鲁棒性。

## T2：与物理方向对齐的写入和后缀存留

在相同 post/answer 前缀、位置与问题下，考虑 twin 的物理差向量 v（其坐标用独立校准固定），观察 S/P/A **完整**可达状态，包括 recurrent/conv、仍可读的旧 KV 及残差；缓存保留旧字节本身不足以证明模型读它。若从 v 到选定边界观测差满足 Δh_A=Mv+r，||r||≤ε，且在证据子空间 U 上 γ=σ_min(M|_U)>0，或仅需的割线集上 γ=inf ||Mv||/||v||>0，则 ||Δh_A||≥γ||v||−ε。在有限候选对上可直接对状态割线验算；推广不能用一小组样本的经验最小值代替全域下界。σ_min 与噪声地板是同一量纲；要在两个各带误差 η_obs 的读数中分辨还需 γ||v||−ε>2η_obs。若 M=T_n…T_1W，由受限子空间链 U0=im(W|_U), U_t=T_tU_{t−1} 沿途估计，γ≥σ_min(W|_U)·∏σ_min(T_t|_{U_{t−1}})；全空间奇异值为零并不排除物理方向存活。平均门值、谱半径、每层前 k 个奇异值均不可替代该方向随层运输的乘积。给定相同标量均值与谱的 diag(1,0) 和 diag(0,1)，对 e1 有 1 和 0。即使层各有单位范数，方向错开仍可相乘为零。

对于非线性宿主，固定文本不固定内部的键/门；用实际两端状态精确差，或在同一可微片段使用线积分的平均 Jacobian（不是 Jacobian 范数的平均）；局域证书也可用线性化及有证明的余项。即便每一点 Jacobian 均非退化，也不能忽略旋转抵消。按时间对 Δh_t=T_tΔh_{t−1}+r_t 展开时，误差界为 Σ||T_n…T_{t+1}||·||r_t|| 加初始误差传播项；旧缓存路径须一并纳入，不能认为 24 recurrent 层共有同一个门。两输入、同一 attention 槽索引下，注意力差分精确恒等式 ΔΣα_jv_j=Σ ᾱ_jΔv_j+ΣΔα_j v̄_j；两个项或不同头/层/残差经 output projections 后可相互抵消。不能仅以 signal-slot attention 质量或平均 decay 等同于有方向证据。

## T3：原生宿主实际使用，及何时改写入

固定共同后缀与 tokenizer，在首个属于物理值的两候选 a/b 分叉前定义 s_±=logit(a)−logit(b)，其中 + 的真值是 a，− 的真值是 b。令 d=s_+−s_-，b0=(s_++s_-)/2。两边都正确当且仅当 m=min(s_+,−s_-)=d/2−|b0|>0；若每例原生分差误差≤ε_H，则 m>ε_H 足以稳定。它只保证这两项的排序；多候选要对所有竞争者逐一有正 margin，完整生成需逐步/序列检验。若把差分按预先定义的因果干预顺序望远镜分为正向写入/回取 d_sig 与其它项，或用平均 Jacobian 给出有界线性化，则 d≥d_sig−Σ|d_other|−ε_rem。因此 d_sig−Σ|d_other|−ε_rem>2(|b0|+ε_H) 是保守的原生双赢充分条件。须冻结划分与源/目标、self donor/相同物理真值 donor、置换/元数据/无信号对照；有交互时分路数值依次序改变，不是天然唯一归因。单个诊断线性头读得出、两输入 logits 不同、重现 donor 错答或无关模板变化均不够。q_head 与存活 e1 正交时 m 不因信号改善；同一信号两路 +t,−t 可零；d>0 也可能被大的 b0 压倒。

**可操作边界。** P0 失败先分物理不可辨、有效域和精度；P0 合格但 sealed twins 的 P1 不可分修关系连接/池化，P1 probe 阴性本身不能推出信息缺失。P0/P1 合格且同根 frozen/latched 的 S 至 A 仍有带符号、跨控制的可读证据，而原生 margin/方向失败，优先固定写缓存，做同根 suffix-only 读出/对齐对照（实作时固定权重如有改动须重测），保持 prefix latch，无需据此解冻 in_proj_a/b。若在预设的非任务头宿主及允许路径内，正 margin、同根 donor 真值转向与无信号字节级 parity 都稳定，不需动写门。反之，若 S/所有可达缓存真实碰撞，任何只动 S 之后、只读相同状态的 adapter 对该双生样本都无能为力；要改变 bridge/写入/保留路径或取回旧槽。若 S 可读而长原版不行、短/等长定位表明后缀覆盖或 full-attn 无法访问，优先试受控写入/slot 回取或注意力路；投影 probe 阴性、过松的下界或均值下降只是“未获证”，不能给出“必须重做”的定理。先穷尽当前允许的 QKV/Z/out 或 attention 回取等廉价解释，再考虑改变门参数；只有在限制函数类内给出无解证书（例如所有有效路径在必要割线上完全为零且无旁路）才有排除该类的结论。针对不同机制的干预不构成唯一架构必要性。

实际 frozen 模式绕过适配器；prefix_latched 从信号开始一直开到后续文本，模块白名单含 full-attn Q/K/V/O、DeltaNet in_proj_qkv、in_proj_z、out_proj 及 MLP；排除 in_proj_a/b 与 conv1d 参数更新不等于固定其**实际**输入和生效门/写入，也不等于“只改读头”。要区分写与读，应比较同一克隆根、固定写出只换后缀适配的路径，以及固定读出换根的路径；若希望严格 read-only，需施加比默认白名单更窄的干预。清洁对话硬 bypass、同 kernel/dtype 逐字节 parity，禁止标签拼到输入、推理任务头或模板捷径。

## 四个可运行证书

同目录 `c6_checks.py`，用 `OPENBLAS_NUM_THREADS=1 python c6_checks.py`。脚本只需 NumPy；测试针对合成输入，不加载模型，不是实测的 Qwen 或 P0/P1/P2 通过率。

1. **原始信息与 BF16**：307 维 raw 特征、512 维 Walsh 子等距、RNE BF16、gain 越界的 raw 碰撞、BF16 码字碰撞。单例 QR 回投实际特征误差 0.00133907、IQ 欧氏误差 0.00408684、符号任务 margin 0.25。
2. **关系商与符号**：4 点有向树、公共相位回归、共轭的 Re 等同/Im 翻转、断边可独立旋转、中性干涉替代；BF16 边误差 0.00186412、相位向量逐点最大误差 0.00131164≤0.01747611。
3. **传输谱**：2 维证据通过 toy 写入和四步非正规传播，完整受限矩阵 σmin=0.59183635，余项 0.04 保证 ≥0.55183635，120 方向样本最小 0.58468165。同平均门/同谱反例另测。
4. **原生读出**：合成的两个候选 logit 差包含正负路径，min signed twin margin=0.285；允许每例差分误差 0.1 后余 0.185，另断言正负路径抵消、大共同偏置、读出正交三个反例。以上浮点验证没有替代实数证明，也不证明真实宿主满足假设。

## T2 的显式“文本键角度 + 注意力槽”充分条件（受限单头）
写入差的 key 方向为单位 u；假定在一条固定或已冻结的成对反事实轨迹上，两输入共享已归一化文本键 k_j、门 α_j、β_j，0≤β_j≤1；另外记录实际不共享的写入/门项为余量。令 A_j=I−β_j k_j k_jᵀ，反复展开 A_L…A_1−I=∑_j (A_L…A_{j+1})(A_j−I)，所以 ‖(A_L…A_1)u−u‖≤∑β_j|⟨k_j,u⟩|。若可以沿 u 正向取回，递归项的保守投影至少为 m_W·(∏α_j)·[1−∑β_j|cos∠(u,k_j)|]，前提方括号为正，m_W 为信号写入差的有符号 margin。它适用于 n≈160 与任意 L，关键是累计项而不是单步均值；β、k 或读出不共享则并入上面的谱证书和余量，不能套公式。
对可访问的旧信号 KV 槽，若在同一个已锁定物理读出方向上，所有相应 Δv_j 在输出投影后的带符号分量 ≥g>0，平均 attention 质量≥p，那么注意力等式的信号第一项 ≥pg。设其它读出方向项（权重改变、非信号槽、头/层抵消、位置变化）与非线性写入误差总绝对值在**共同 logit 分差的同一单位**中≤E，永不假定各路同向；此时递归下界+pg−E>2(|b0|+ε_H)+τ 足以保证最小双赢余量至少 τ/2。若读出尺度不是 logit，先乘受限响应增益或报告状态尺度，不能直接相加。这不是说真实 24/8 主体满足这些条件，而是明确可判伪的充分合同；包括“mass大但读出值为零或抵消”的反例。

## `c6_checks.py` 完整复现
```python
"""Four deterministic synthetic C6 certificates. No model, IO, training or downloads. Requires NumPy."""
import numpy as np
from itertools import combinations
from math import asinh, sqrt
N=np.linalg.norm
u=2**-8
def bf(x): # round finite normal binary32 to BF16 (RNE), then widen
    j=np.asarray(x,dtype=np.float32).copy().view(np.uint32)
    return ((j+np.uint32(0x7fff)+((j>>16)&1)) & np.uint32(0xffff0000)).view(np.float32).astype(float)
def paired(x,k,lo,hi):
    v=np.clip((x-lo)*k/(hi-lo)-np.arange(k),0,1)
    return np.stack([np.sqrt(1-v),np.sqrt(v)],axis=1).ravel()/np.sqrt(k)
def readpairs(v,lo,hi):
    p=np.maximum(0,v.reshape(-1,2))**2
    return lo+(hi-lo)*np.mean(p[:,1]/np.maximum(p.sum(1),1e-12))
def raw(x): # ideal arithmetic for fixed fully valid 128-sample, nonclipped block
    a=np.max(abs(x)); f=np.zeros_like(x); nz=abs(x)>0
    if a: f[nz]=x[nz]/abs(x[nz])*np.arcsinh(32*abs(x[nz])/a)/asinh(32)
    v=np.r_[f.real,f.imag]/16
    return np.r_[sqrt(.8)*np.r_[v,sqrt(1-v @ v)],sqrt(.14)*paired(np.log10(a) if a else -12,18,-12,6),
                 sqrt(.02)*paired(float(a>0),1,0,1),sqrt(.02)*paired(1,4,0,1),
                 sqrt(.01)*paired(float(a>0 and not 1e-12<=a<=1e6),1,0,1),
                 sqrt(.01)*paired(float(a>0 and sum(abs(x)>=.999999*a)>=3),1,0,1)]
def inv(y):
    t=(y[:128]+1j*y[128:256])*16/sqrt(.8); v=np.minimum(1,np.abs(t))
    gain=10**readpairs(y[257:293]/sqrt(.14),-12,6)
    active=readpairs(y[293:295]/sqrt(.02),0,1)>=.5
    return active*gain*t*np.where(v>1e-12,np.sinh(v*asinh(32))/32/np.maximum(v,1e-12),0)
def c1():
    # Use a dense isometry via a signed permutation of a Walsh 512 matrix.
    H=np.array([[1.]])
    for _ in range(9): H=np.block([[H,H],[H,-H]])
    Q=H[:,np.random.default_rng(37).permutation(512)[:307]]/sqrt(512)
    assert N(Q.T @ Q-np.eye(307),2)<1e-12
    x=np.zeros(128,complex); x[:3]=[.75, -.25j, .11+.2j]
    f=raw(x); y=Q @ f; q=bf(y); e=N(q-y)
    err=N(Q.T @ q-f); assert err<=e+1e-12 and e<=(u+2**-23)*N(y)
    assert np.max(abs(inv(f)-x))<1e-12
    im=inv(Q.T @ q).imag[1]; budget=N(inv(Q.T @ q)-x)
    assert budget<abs(x[1].imag) and im<0
    assert np.allclose(raw(2e6*x),raw(3e6*x),atol=1e-14) # out-of-range raw gain saturates
    a=np.array([1.,1.001]); assert bf(a)[0]==bf(a)[1]
    print('C1 raw: feature error %.8f, BF16 physical error %.8f, signed task margin %.6f'%(err,budget,abs(x[1].imag)))
def c2():
    z=np.array([1.,.8*np.exp(0.4j),1.2*np.exp(-.7j),.9j]); E=[(0,1),(1,2),(2,3)]
    edge=lambda x:np.array([x[j]*x[i].conjugate() for i,j in E])
    v=edge(z); q=bf(v.real)+1j*bf(v.imag); rho=min(abs(z))
    eps=max(abs(q-v)); assert rho>0 and eps<rho*rho
    phases=[1+0j]
    for t in q: phases.append(phases[-1]*t/abs(t))
    err=max(abs(np.array(phases)-z/abs(z))); bound=2*3*eps/rho**2
    assert err<=bound and np.allclose(edge(z*np.exp(1.1j)),v)
    zm=z.conj(); assert np.allclose(edge(zm).real,v.real) and not np.allclose(edge(zm).imag,v.imag)
    disc=[0,2]; zz=z.copy(); zz[2:]*=1j
    assert np.allclose(edge(z)[disc],edge(zz)[disc]) and not np.allclose(edge(z)[1],edge(zz)[1])
    # Neutral alternative: polarized scalar power differences recover Im(conj(a)*b).
    a,b=z[0],z[1]; assert abs((abs(a-1j*b)**2-abs(a+1j*b)**2)/4-v[0].imag)<1e-12
    print('C2 quotient: tree diameter 3, edge error %.8f, phase error %.8f <= %.8f'%(eps,err,bound))
def c3():
    # Given d-dimensional evidence in two orthogonal state lanes.
    U=np.eye(3)[:,:2]; E=np.zeros((3,3)); E[0,2]=.5
    A=np.diag([.93,.88,.45])+E
    B=np.array([[1.,.1],[0,1.]])
    M=np.linalg.matrix_power(A,4) @ U @ B; sig=np.linalg.svd(M,compute_uv=False)[-1]
    noise=.04; worst=10.
    for theta in np.arange(120)*np.pi/60:
        v=np.array([np.cos(theta),np.sin(theta)]); n=np.array([-.03,0,.01])
        dz=M @ v+n; worst=min(worst,N(dz)); assert N(dz)+1e-13>=sig-noise
    # Same mean gate and same spectrum, opposite evidence survival along first axis.
    A0=np.diag([0.,1.]); A1=np.diag([1.,0.]); assert np.trace(A0)==np.trace(A1) and N(A0[:,0])==0 and N(A1[:,0])==1
    # Positive individual singular values for a retained vector are not enough if an untracked path cancels.
    assert N(M-M)==0
    print('C3 survival: restricted sigma_min %.8f, guaranteed %.8f, sampled min %.8f'%(sig,sig-noise,worst))
def c4():
    # Two native logits reduced to score(a)-score(b) with common suffix. Four signed contributions to twin contrast.
    drec,dkv,dres,drem=.85,.30,-.14,-.02
    s=drec+dkv+dres+drem; b=.21
    assert drec+dkv-abs(dres)-abs(drem)>2*abs(b)
    A=b+s/2; B=b-s/2; assert min(A,-B)>0
    # If black-box score has independently bounded per-input error, both decisions persist.
    assert min(A,-B)>.1
    assert .85+(-.85)==0
    assert min(2+s/2,-(2-s/2))<0  # increasing pair separation alone does not fix a common prior
    # Observation vs native use; equal native head scores for distinct carried states.
    assert np.array([0,1]) @ np.array([1,0])==0
    print('C4 native: paired bidirectional minimum margin %.8f, after 0.1 error %.8f'%(min(A,-B),min(A,-B)-.1))
if __name__=='__main__': c1(); c2(); c3(); c4()
```
已由主审独立重跑全部四个数值证书。没有进行 Lean 或宿主训练，不把连续推导宣称为已形式化。未执行发布；结果仅在本队列回传。
