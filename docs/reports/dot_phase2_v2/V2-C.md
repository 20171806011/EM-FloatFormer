V2-C 中文预注册与离线检查器。独立复核重跑 9/9 项 CPU 测试；附加相位反射说明仅改文档；检查器不能证明组别的物理独立性。预算仅为待批方案，未启用 GPU、花费或写入 GitHub。

## V2-C.md

# EM-FloatFormer V2-C｜先拆注入，再判迁移（待签封预注册）
**状态**：公共代码取证 + 离线协议自测。没有读私有波形或检查点，没有实测模型结果、提交作业、消耗额度或写回仓库。历史 promotion 按开发集处理；不能靠换名字、换 probe seed 或多切窗口恢复盲性。

### 1. 事实、来源、不可推出的结论
固定 [公共提交 eff5d5f](https://github.com/20171806011/EM-FloatFormer/commit/eff5d5f08f3f39185478efd8acab157f76599fcd)，**这是 Phase 2A scaffold，不是后来 Phase 2B 的运行收据**。从该版本读取并按原字节复算六个 Git blob。相对目录 research/stage14_open_signal/；前三个为主审项：
- [phase2_eval.py](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_eval.py#L2170-L2297)，SHA256 fa6586bf727789d3906690ccdd28b088436bdcbfa25faa5cec463ab9869a721b：三阻断端点 + 有符号频率守门；第1420行配对差，第2663行第二种子和简化偏好。
- [launch_colab_phase2.py](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/launch_colab_phase2.py#L55-L105)，SHA256 c56897561050b20be9c5e593eef04a5c461ad58251daf0a893632ea9e6d08812：L4-only、原生 BF16、拒绝 T4；原脚手架有启动前与销毁后零会话检查，不等于今天已查账。同目录 launch_modal_phase2.py **同一 SHA 返回 404**；未核实此处的 Modal runner、费用或后续版本。
- [phase1_legibility_probe.py](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase1_legibility_probe.py#L1-L29)，SHA256 59ccf8fe6776ebc6847b04d14da3a55da028880d347e0e8e9c839c92522ec217：幅度排序；符号对且 |ν̂−ν|≤1/64；on/off 两误差都≤128样点；C5 圆周相位误差≤π/4。沿用双成员同过，禁止以单成员准确率替换。
- [关系编码器](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_relational_encoder.py#L1-L30) 24812df0edc3e72bef1c00df2b550820b1d629cb1f24a086fc8220954c9061c3；[SSL 目标](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_ssl_pretrain.py#L1-L22) 0115b968a71cb2c5fdaf097a72db82c98faf907c1e315b9ebccb41f431f3cdc6；[原配置](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/configs/phase2_ssl_screen.json) e7673324e4791866e4c717bdd2d9c13917eb98c6b97a99b04fd71ab25b08bc1e。
- 已有重建/一致性 loss 下降、无坍缩、QR 正交不等于冻结读头可用；P0 保存不等于 P1 可读，更不等于真实 RF 泛化、LLM 可用或能耗下降。任何后来性能数值都须另有对应 commit、原始记录与 checkpoint SHA256。

### 2. 先封存数据，后看分数
1. Hist 包括所有已看 promotion、失败重跑、训练/评估父样本及衍生；只能诊断。Fit 用于 SSL 和读头拟合；Dev 可做筛选；Cal 只一次锁定最强独立可部署对照、曝光数、功效、指标准则，不准回调后再称之确认。Fresh1/Fresh2 互不重叠、标签密封、各只开一次。主根种子 K1/K2 派生互异 encoder init、SSL 数据顺序、mask、probe init、bootstrap/Monte Carlo RNG；每个种子内部对各臂共享刺激、批顺序与相应读头初始权重。K2 独立从头训练，禁止 warm-start K1 或仅重抽 probe；同一配方、检查点规则、冻结参数范围，不挑第二赢家。
2. 先分独立父簇，再做遮挡、裁片、双生对、swap、增强。合成以母波形、模板族、生成器谱系及种子根建联通分量。真实以原始采集 campaign、session/UTC 连续块、同一发射事件、同步接收通道、镜像/重采样/增益/相移副本建联通分量；同一原始长录音切片不是新组。必要时合并多个物理上相关的 campaign；决不把字符串不同当物理独立。现成 CAMRAS/CTTC 或其他历史波形在未全量比对前不算 Fresh。以源字节与规范解码后 IQ 双哈希查重；在不同增益/位宽、重采样、时移/全局相位下查候选副本（例如跨多段重合的归一化复相关高值），独立人工核对并合并或剔除。记录阈值、遗漏风险、已知历史覆盖和隔离名单；无法证明来源独立则标记未验证。要宣称跨设备，额外按设备整组隔离；常规结论只覆盖已定义的新 campaign 总体。
3. 对真实幅度排序先限定两段有独立仪器/发送日志佐证的接收域相对幅度，时间配准和不确定度能排除平局；发送功率本身不能替代接收端真值。元数据/文件位置/长度/片头不能编码答案；盲去标签、时长配平、顺序均衡、group-level 交换对照。实录混合/人工注入另栏，不充作实录检验；没有足够可审计 campaign 或真值则“不具真实检验资格”，不得池化合成来充样本。
4. 封存源与转换 SHA、manifest、父/派生 ID 与样本区间、关联分量构造、拒收记录、真值来源、代码与环境锁、每臂 checkpoint/读头/缓存签名和每对原始输出；缓存键含输入哈希、checkpoint、接口、dtype、mask、split、seed。拟合或 data-dependent normalization 不得接触 Confirm；只在预测及全体 hash 封存后开标签。事后修 bug 或补测新配方必须另开 Fresh；缓存不完整不宣称通过。

### 3. 两级经济实验
**一级：只换接口，不重训 encoder。** 在 Fit/Dev 使用已获准的单一冻结 checkpoint（Step1/2 可分别作开发性再现），仅 24 个谱位变化，64 raw + 4 meta 保持 BF16 位相同。设 q=Q_s s、u=Uh、a=√(1−0.5²)=√3/2；保留共同 β。做 Q=q、A=a·q（只有衰减）、I=q+0.5u（只有注入）、M=a·q+0.5u（原设计）；再以有相同能量/支撑的 constant、random、物理匹配错配 donor 替换 M 的 u。以组等权双成员正确率的 A−Q、I−Q、M−A、M−I、(M−A)−(I−Q) 分别报告衰减、注入和交互作用；真实 h 对三个假 h 的差才支持内容贡献。I 改总范数，只作机制诊断；并列能量匹配、固定旋转和量化先后检查。每个接口先做冻结同读头的分布偏移诊断，再做同架构同预算但分别拟合读头的可读性诊断；不把其中一次的失败当不可恢复的信息丢失。Dev 全部三阻断端点都低于 QR 且 donor 与真 h 全不劣、独立诊断读头亦无信号时停止扩大旧配方；有正线索或固定且未试的 pure-mask 替代才进二级。该止步仅为资源决策，不是等效性判决。

**二级：先拆 interface × representation，再决定是否值得新训练。** 同一冻结 h、同一读头预算下做 2×2：mixed=旧混入；split=在相同 24×D、相同精度/遮罩下用固定已知正交坐标将可辨分量拆开补偿增益、零填充，不增加 token/标签； × learned / 同范数错配 h。记录双差 [split(真)−split(假)]−[mixed(真)−mixed(假)]。对值得跟进的设定将纯重建 h 也通过两接口，并列已有 Step1 recon-only 与 Step2 recon+op（若配方一致 Step1 即 pure-mask，不得重命名成新发现）。验证 pure-mask 时在父波形 RMS/AGC/STFT 前遮挡；仅对隐藏支撑计分、消除重叠 STFT 窗的目标泄漏，保留 gauge 合法的能量/共轭滞后目标；无 HW/xwin、无分类头、无标签；同曝光/优化器/训练步数/参数预算/初始化。对可见输入相同、隐藏部分不同的反事实样本，encoder 输入逐位相同且训练目标可异。若新目标和历史 Step1 不同，命名差异并按等预算新训练；不伪装复现。FP32 和原生 BF16 双记：若 split 在 FP32 只是可逆坐标变化，增益首先解释为条件数、精度或读头可达性，不能叫新增物理信息。用裸 IQ DSP、BF16 反演及固定线性读头作定位；主 probe ≤250k、40 epoch、AdamW 1e−3/wd .01、batch128、TF32 off，Cal 固定架构和选择，Confirm 不追加搜索。选最简单满足 Dev/Cal 安全线者（优先已有/低成本）；强基线是从预列非候选的 QR、Step1、Step2、可部署固定物理特征+同预算读头等按 Cal 三阻断的最差端点选最高者，平手取简单；DSP 真值参考不上擂台。没有任何候选显示合理效应就停。

### 4. 严格确认与统计
- 每个端点/对照固定 pair roster，两个成员都对才记 1；同一对跨臂对齐，输出 both wrong/fixed/broken/both right。先在每个完整物理/合成独立组内平均，再等权平均各组；窗口、双生成员、seed 本身不当独立重复。丢失输出记未成功；缺组、对照、P0 证据或功效不足不补标签后扩样。报告独立组数、每组对数和分布。
- 2 seeds，共 84 项，家族单侧 α=.05，全部声明用同时下界；不把原版 LCB90 偷换成 95%，原数值只作并列。每 seed 合成 4 端点全须绝对成功率 L>.75、对 swap/power/meta 分别 L>.15、同对 BF16−FP32 的 L>−.02。三个阻断端点各要求对 QR 点差≥.10 且 L>0，对 constant/random/donor 及锁定最强基线分别 L>0；非阻断频率对 QR 和强基线 L>−.03。否定捷径不要求真实幅度打败 power-only，幅度本就是功率可读；历史合成门槛仍须原样展示并指明适配性风险。如果历史合成幅度的 power-only 是近完美物理基线，以致 +15pp 理论无望，不删门槛，报告协议碰天花板，另立新预注册。
- 每 seed 真实幅度另需绝对 L>.75，对 QR、强基线均点差≥.05 且 L>0，对 swap、metadata 的 L>0；不对无真值的真实 C5/时频做迁移声称。另须原版逐字节 P0、单发重构/弱信号/零输出、raw DSP≥.95、BF16 反演相对原始≤.02、正交、坐标遮挡、消融调用=0、BF16 等价、无常数输出和无任务头均过；以实测证据为准，不能使用预计算入口的默认 passed。
- 离线参考用独立组的有界均值检验，不把窗口 bootstrap 当独立采样。对于结果或差值 z∈[l,h] 线性缩为 x∈[0,1]、阈值对应 μ∈(0,1)。E(μ)=mean_c ∏g[1−c+c·xg/μ]；c 是预先固定的10个正数。对零假设“独立组的平均期望≤μ”，每个乘积的期望由独立性及算术-几何均值≤1，混合亦≤1；以 E≥84/.05 拒绝并对 μ 二分反演得到同时下界。无需正态、对称或大样本；**不消除采集组相关或选择偏差**。绝对门槛与配对差分别用边界 [0,1]、[−1,1]。真实与合成、seed1/2、所有历史/新输出不混池。群簇重抽样或分层异质性只作诊断。
- Cal 以完整组同时重采样所有候选差，保存其跨端点相关；用更小的合理备择（而非观察到最大点估计），固定至少 2,000 次联合模拟、组数网格 32/64/128/256/512/1024；确定全家族联合通过率的单侧95%二项下界≥.80的最小每域每seed组数，封存计划。32 是拒绝小样本的底线，不保证功效。若在预算及可用独立实录内没有可行样本量，直接输出“设计无功效/缺真实样本”。必要时仅预注册更窄的新命题；不能打开 Fresh 后删对照或放松门槛。
- 判读：完整性/P0 失败→STOP；两 seed 同配方合成通过、实录未达→仅合成证据；只有一 seed 通过→未重复；两 seed、两套独立实录均达门→仅该端点/采集总体有迁移证据；入选模板不同、RF 组少、缺授权或真值不合格→不可判。每门都列估计、同时区间、与最小实际效应的差，不把“未显著”说成“等价”。

### 5. 预算与离线复核
2,511.64 Colab CU 与约 $3.57 Modal **都是外部给出的旧快照，不是当前余额、费率或此次授权**。建议以后有独立授权时 Colab 总硬顶120 CU，按 smoke/阶段1/阶段2+重训/冻结确认分别 4/20/60/36 CU；Modal 默认 $0，必要的独立烟测上限 $.50，不能自动转账、购买额度或无限 fallback。费率仅做情景例：若现场测得最坏 6 CU/h，20 CU 加20%预留最多 2.78 h；若 $0.80/h，则 $.50 含20%预留最多31.25 min。必须核实当前全含报价、可用余额、单 job 超时、已有会话及销毁后零实例；任一未知不启动，达上限降为未执行，绝不动用整份余额。只用项目验证过的原生 BF16 L4；不能用 T4 FP16 偷换证据。缓存 frozen token/CPU DSP、共用非模型依赖标签与固定样本、不共用训练/精度相关表示，先验证 lineage 再省算力。
离线复核：标准库 protocol_check.py 有配置、SHA 和泄漏断言、配对组权重、84项下界、预算挡板；test_protocol.py 全为虚拟夹具，9/9 通过。仅用 python3 -B -m unittest -v test_protocol；不启动训练、网络或云平台。该检查器不自动辨认物理相关或验证全库，它依赖已审计的采集组/候选相似分量与可信哈希；本次没有运行任何实际 RF 或 GPU 实验。

**C5 签封细节。** 原 C5 双生为 θ 与 wrap(θ+π) 的对踵对，不是 θ 与 −θ 的镜像对；固定主端点不变。另可做仅机制诊断的 +π/3 与 −π/3 镜像对：顺序均衡、相同载波/包络/功率/元数据、改变有向相位、核验相同条件下非相位输入不可区分，沿用冻结读头、原圆周容差，不在密封集拟合符号、offset 或阈值。报告按符号的两向误差与双成员正确率，无论结果好坏不移入 84 项确认家族。

## protocol_check.py

```python
"""V2-C reference: in-memory design checks, no imports beyond standard library, no external I/O."""
from hashlib import sha256
from collections import defaultdict
from math import exp, log, isfinite
import json

def H(x):
    return sha256(json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False).encode()).hexdigest()
def require(cond,msg):
    if not cond: raise ValueError(msg)
BASE = 'eff5d5f08f3f39185478efd8acab157f76599fcd'
EPS=('amp','freq','time','phase'); BLOCK=('amp','time','phase'); SEEDS=(1,2)
FMP=('hist','fit','dev','cal','fresh1','fresh2')
CONFIG=dict(version='v2-c-1',pin=BASE,splits=FMP,seeds=SEEDS,endpoints=EPS,
   family_alpha=.05,units='equal-weight independent provenance components, twin success',
   cap_cu=(4,20,60,36),modal_usd_optional=0.50,modal_default=0,confirmatory_peeks=1,
   domains=('synthetic','real'),real_endpoint='amp',rho=.5,primary_probe_cap=250000)
def issha(x):
    return isinstance(x,str) and len(x)==64 and all(c in '0123456789abcdef' for c in x)
def audit_manifest(rows, lineage):
    """One row per immutable parent. Same split may share tokens ONLY if same group.
    Auditor supplies globally canonical identities, campaign groups, and near-duplicate components.
    'split' is corpus use; 'domain' distinguishes synthetic vs real. Physical-device identity cross-check
    is a separate required manifest token when a device-transfer claim is made."""
    require(rows and all(issha(lineage.get(k,'')) for k in ('raw_inventory','archive_inventory','group_construction','cross_corr_audit','split_manifest','rng_plan','code','sealed_plan','label_ledger')),'incomplete lineage')
    require(H(rows)==lineage['split_manifest'],'manifest drift')
    owners={}; seen={}; represented=set()
    for r in rows:
        role,dm,gid=r['split'],r['domain'],r['group']
        require(role in FMP and dm in ('synthetic','real') and gid and gid.strip(),'split/domain/group')
        represented.add((role,dm)); require(issha(r['raw']),'raw hash')
        ids={'raw':r['raw'],'parent':r['parent'],'near':r['near'],'group':gid}
        for k in (('campaign','session','collection','air_event') if dm=='real' else ('template_family','rng_root')):
            ids[k]=r.get(k)
        if dm=='real': require(issha(r.get('provenance','')) and issha(r.get('truth_ref','')),'real evidence not verified')
        for typ,id_ in ids.items():
            require(isinstance(id_,str) and id_.strip() and id_.lower() not in ('unknown','none','na','todo','unverified'),'empty/unknown '+typ)
            key=(typ,id_); owner=(role,dm,gid)
            require(owners.setdefault(key,owner)==owner,'cross-use/component collision '+typ)
        require(r['raw'] not in seen,'duplicate parent row');seen[r['raw']]=1
    required={(sp,d) for sp in ('dev','cal','fresh1','fresh2') for d in CONFIG['domains']}
    require(required<=represented and any(s=='hist' for s,d in represented) and any(s=='fit' for s,d in represented),'corpus role missing')
    return True

def recipe_cells():
    return {('Q','qr'),('Q','atten'),('Q','injected_only'),('Q','mixed'),('Q','constant'),('Q','random'),('Q','donor'),
      *((i,h) for i in ('mixed','split') for h in ('learned','mismatch','pure_mask'))}

def family():
    out=[]
    for s in SEEDS:
        for e in EPS:
            def add(c,t,point=None):out.append((s,'synthetic',e,c,t,point))
            add('abs',.75); add('bf16-fp32',-.02)
            for c in ('swap','power','meta'):add(c,.15)
            if e in BLOCK:
                add('qr',0.,.10)
                for c in ('constant','random','donor','strong'):add(c,0.)
            else:
                add('qr',-.03);add('strong',-.03)
        for c,t,p in [('abs',.75,None),('qr',0.,.05),('strong',0.,.05),('swap',0.,None),('meta',0.,None)]:
            out.append((s,'real','amp',c,t,p))
    return tuple(out)

def paired(rows):
    """rows=(group, pair, candidate score, comparator score); common twin, never re-pair."""
    groups=defaultdict(list); seen=set()
    for g,k,x,y in rows:
        require(g and k and (g,k) not in seen and x in (0,1) and y in (0,1),'invalid pair')
        seen.add((g,k));groups[g].append(x-y)
    require(groups,'empty');return {g:sum(v)/len(v) for g,v in groups.items()}

def loge(x,t,lo,hi):
    """Independent bounded group averages; for H0 mean <= t. Pre-fixed mixture, no tuning."""
    require(lo<t<hi and x and all(isfinite(z) and lo<=z<=hi for z in x),'range')
    m=(t-lo)/(hi-lo);logs=[]
    for c in (.01,.025,.05,.10,.2,.35,.5,.7,.9,.99):
        logs.append(sum(log(1-c+c*((z-lo)/(hi-lo))/m) for z in x))
    u=max(logs);return u+log(sum(exp(v-u) for v in logs)/len(logs))
def lower(x,lo,hi,critical):
    """Numerical conservative lower endpoint; 40 iterations."""
    a,b=lo,hi
    for _ in range(40):
        t=(a+b)/2
        if loge(x,t,lo,hi)>=critical:a=t
        else:b=t
    return a

def decide(primary,roster,p0_and_audit,lock_ok,planned_G):
    """primary[(seed,domain,endpoint,comparator)] = dict independent_group: paired group mean.
    roster fixed pre-result. Optional failure never changes denominator. No rerun after exposure."""
    F=family(); allkeys={h[:4] for h in F}; critical=log(len(F)/CONFIG['family_alpha'])
    if not lock_ok or not p0_and_audit:return 'STOP_INTEGRITY_OR_P0',{}
    if set(primary)!=allkeys:return 'INCONCLUSIVE_MISSING',{}
    ret={}
    for s,d,e,c,t,pt in F:
        k=(s,d,e,c); v=primary[k]
        if set(v)!=set(roster[(s,d)]) or len(v)!=planned_G[(s,d)] or len(v)<32:return 'INCONCLUSIVE_ROSTER_OR_POWER',{}
        a=list(v.values()); lo,hi=(0,1) if c=='abs' else (-1,1)
        lcb=lower(a,lo,hi,critical); est=sum(a)/len(a)
        ret[k]=(est,lcb,(lcb>t and (pt is None or est+1e-12>=pt)))
    syn=all(v[2] for k,v in ret.items() if k[1]=='synthetic')
    rf=all(v[2] for k,v in ret.items() if k[1]=='real')
    return ('REPLICATED_SYNTH_AND_REAL_AMP' if syn and rf else 'SYNTH_ONLY_NO_REAL_PROMOTION' if syn else 'NO_PROMOTION'),ret
def budget(snapshot,cap,rate_upper_per_hr,minutes,spent=0):
    require(0<rate_upper_per_hr and 0<minutes and 0<=spent<=cap and snapshot>=0,'bad quote')
    return 1.2*rate_upper_per_hr*minutes/60 <= min(cap-spent,snapshot)
def verify_blob(blob,git_expected,data_sha256):
    """Byte-level check; blob argument must be raw bytes obtained by an authorized caller."""
    from hashlib import sha1
    return sha1(b'blob '+str(len(blob)).encode()+b'\0'+blob).hexdigest()==git_expected and sha256(blob).hexdigest()==data_sha256
```

## test_protocol.py

```python
from protocol_check import *
import unittest
class ProtocolTests(unittest.TestCase):
    def fixture(self):
        rows=[]
        for dm in CONFIG['domains']:
            for sp in FMP:
                k=sp+dm
                rows.append(dict(split=sp,domain=dm,group='g'+k,raw=H('bytes'+k),parent=k,near='n'+k,
                     campaign='c'+k,session='s'+k,collection='a'+k,air_event='e'+k,template_family='t'+k,
                     rng_root='r'+k,provenance=H('origin'+k),truth_ref=H('truth'+k)))
        L={k:H('fixture'+k) for k in ('raw_inventory','archive_inventory','group_construction','cross_corr_audit','rng_plan','code','sealed_plan','label_ledger')};L['split_manifest']=H(rows);return rows,L
    def test_manifest(self):
        rows,L=self.fixture();self.assertTrue(audit_manifest(rows,L))
        rows[-1]['campaign']=rows[-2]['campaign'];L['split_manifest']=H(rows)
        with self.assertRaisesRegex(ValueError,'collision'):audit_manifest(rows,L)
    def test_drift(self):
        rows,L=self.fixture();rows[-1]['near']='zz'
        with self.assertRaisesRegex(ValueError,'drift'):audit_manifest(rows,L)
    def test_parent_hash_leak(self):
        rows,L=self.fixture();rows[-1]['raw']=rows[-2]['raw'];L['split_manifest']=H(rows)
        with self.assertRaises(ValueError):audit_manifest(rows,L)
    def test_group_weight(self):
        self.assertEqual(paired([('A','a',1,0),('B','a1',0,1),('B','a2',1,1)]),{'A':1.,'B':-.5})
        with self.assertRaises(ValueError):paired([('A','a',1,1)]*2)
    def test_bounds(self):
        q=log(len(family())/.05)
        self.assertGreater(lower([1]*48,0,1,q),.75)
        self.assertLess(lower([0]*48,-1,1,q),0)
        self.assertLess(lower([-.3]*48,-1,1,q),-.29)
    def test_budget(self):
        self.assertTrue(budget(99,12,10,60));self.assertFalse(budget(.49,.5,.5,60))
    def test_hash(self):
        self.assertTrue(verify_blob(b'', 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391',sha256(b'').hexdigest()))
    def test_factorial(self):
        self.assertEqual(len(recipe_cells()),13)
        self.assertEqual(len({h[:4] for h in family()}),len(family()))
    def test_incomplete(self):
        self.assertEqual(decide({}, {},True,True,{})[0],'INCONCLUSIVE_MISSING')
        self.assertEqual(decide({}, {},False,True,{})[0],'STOP_INTEGRITY_OR_P0')
if __name__=='__main__':unittest.main()
```

### 文件 SHA-256
V2-C.md: 06b638715156245736ffb49985b32d90699796074fdf5646ba9e315ed2cfd469
protocol_check.py: 4e9a666647d664d505eca11fb053b33dc85befc103150631863dc757919c1df3
test_protocol.py: 485f47a56e127f42268ed9a5d217f466590aeb522d7389ea08621c0f0ff6e274