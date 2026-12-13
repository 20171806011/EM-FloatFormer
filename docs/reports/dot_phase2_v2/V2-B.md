V2-B 表征设计、CPU 原型及复现测试。独立复核重新运行 8/8 项 CPU 合成契约测试；这不是 RF 实测或 P0/P1 门控成绩。未写入 GitHub。

## SPEC_ZH.md

# V2-B：可定位、保留方向的复数摘要（研究设计；CPU 合成原型）

**结论：现有记录否定的是指定读出在指定评分门槛下的泛化，不是信息论意义上的相位或时间信息擦除。** 以下给出候选表示与可证伪的工程契约。它既不改外部冻结读出，也不是新的晋级结果。

## 1. 证据与失效假设

核对提交 [eff5d5f](https://github.com/20171806011/EM-FloatFormer/commit/eff5d5f08f3f39185478efd8acab157f76599fcd) 下的公开源码：

- [phase2_relational_encoder.py，374–396](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_relational_encoder.py#L374-L396)：旧模型本就计算复边的实部、带方向的虚部，并对注意力加权汇总。不能说旧版只有功率或根本没有有向边。
- [同文件，745–792](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_relational_encoder.py#L745-L792)：24 个查询最后只汇集实不变流 R；有 scale/time-region 位置软偏置，但不是禁止跨区混合的硬分区。q0 是 Parameter，不等于冻结的均匀池化。
- [phase2_ssl_pretrain.py，433–471](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_ssl_pretrain.py#L433-L471)：旧目标含 STFT 对数功率、定向时/频 lag coherence、时域包络；不是纯 masked complex I/Q，也不是完全无相位。指定目录下 phase2_ssl_train.py、phase2_cpu_forensics.py 固定提交均返回 404，不能把后续取证当成本提交代码或重跑。
- [phase2_eval.py，489–521](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_eval.py#L489-L521)：时序测试同时改变持续时间、时段、上升沿、载频和初相。不能从 59.57%→3.32% (−56.25 个百分点) 分解单一原因。[其调用的评分器](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase1_option_a_probe.py#L1513-L1530) 要求两个成员各自在容差内，才把这对计为通过。0/512 对通过不等于 1,024 个成员全错，更不等于 H(x0)=H(x1)。
- 数字按交办的取证摘要引用，没有用检查点跑出这些数。对于固定读出 f，存在 f 不读的特征；即使 H 保留了完整目标，f 也能常值输出。反过来，不同 token 也不证明目标可读。保留的旧 raw token 可与 H 本身分开审查：全包可恢复某量并不意味摘要或固定读出已使用它。

可区分的原因包括：相反方向虚部在聚合时抵消；弱/窄能量相对于其它分量在归一化及 BF16 时消失；绝对形状/初相与时间位置被混用；读出靠训练时长/频段的相关性泛化不出。以上是竞争性假设。建议只在独立开发模拟上记录有序复投影 → H → V2-A 注入前、后 FP32/BF16 的定向差，和已锁读出结果；不要用晋级数据调前端，不能用这些诊断另训推理读出替换失败分数。

## 2. 信息流与固定尺寸

单页原始复采样 x，采集有效位 A、随机遮挡位 T；在父记录上先作 V=A∧¬T，Xv=where(V,x,0)，再分页、归一化和做所有滤波/参考选择。如跨页重叠，同一父索引在每份副本都必须隐藏，避免相邻页从背面看到目标。单页原型不实现多页打包，不能据此认证父级数据管线。尺度优先 3×8 个槽，不改变旧包槽数/次序；只输出 H[24,192] 给 V2-A，不能新增元数据/坐标/占位 token。三个尺度共享同一组八个顺序时间区间；区域内再均匀分八个小块。内部滤波寻址只依赖数组原有顺序，不输入绝对时间、标签坐标、已知脉冲边界、模板 ID、中心频率或待询问题。

原型的三个因果实系数滤波器宽 1、4、16；只计同槽内完整可见的支持。z 在公共相位旋转下带 +1 电荷。每区域取八个实权复投影 P：一条直流与七条预先固定种子的宽带正负投影，按可见支持数归一化；尺度、区域和实例间不按任务换权。内部选择第一个强度≥可见峰值一半的可见样本，u=x*/|x*| 此处 x* 指“选中样本”，不是共轭；无非零样本置 u=0。选择索引、幅度不输出。弱信号、脉冲离群点、临界值切换使该规范不连续，因此是可检验的基线而非推荐硬件定标；独立窗的局部相位规范绝不能被比较为物理相位。

每槽的 192 个实数：

| 维数 | 量 | 所保留的区别 |
| --- | --- | --- |
| 8 | 八个小块的可见对数功率 | 块内能量分布 |
| 8 | 八块的有效滤波支持比例 | 无数据与测得零；掩码形状必须不带标签 |
| 16 | P·conj(u) 的实、虚部，八通道 | 在同一可见参考下保留方向；无绝对相位出口 |
| 112 | 对前面所有区域距离 d=1,…,7，记录 P[g,k]·conj(P[g−d,k]) 实、虚，8 通道 | 远距离按方向分开，不做双向平均；所需窗口不存在时置零 |
| 48 | 八小块 × 样本延迟 1、2、4 × 局部有向相关的实、虚部 | 窗内相位递进与强度；两端可见才计数 |

原受检 C5 双胞胎是 θ 对 wrap(θ+π)，不是 θ 对 −θ；反足对使复交叉量同时翻实、虚部，±π/3 的同载波/幅度/位置反射只翻虚部，后者只作额外开发诊断而非替换端点。例如前段为 1、晚段分别为 +i 或 −i 时，两者功率一样、直流交叉乘积虚部反号。这里样本不是从受测脉冲模板选择，原型不计算峰值时刻、相位差角度、C5 类别或 onset/offset 的答案。一般载波频偏会给有向相关引入载波转动；不把 Im(C) 直接等同于去载波相位。相反方向可抵消、多源叠加、窗内高频相消、区内精细时序丢失均可能，未声称 H 对任意波形充分或单射。可训练扩展用共享实系数滤波器保留共轭律；允许奇部乘偶部门，不允许奇/偶通道经任意偏置混合后还声称共轭对称。

## 3. 只用 masked complex I/Q 重构

全部训练信号只有未给编码器看的复样本，纯目标 L=Σ_{t∈A∩T}|u·D(H)_t−x_t|² / |A∩T|。D 只读 H，训练专用的单个单位 u 最后恢复物理相位；u 不携带幅度/位置，不喂给固定读出，不连同 H 导出。等价地非零 u 时拟合 x·conj(u)；盲/静默而 u=0 时只能预测零，目标若非零照计损失，不假装可预测。要区分 H 只含 0 电荷与原始目标有 +1 电荷：不允许训练时拿隐藏真值对齐、从 clean target 估计相位，或宣称纯不变 H 单独可恢复绝对相位。固定原始标签位置仅用来选 loss 元素，不反馈给前端。

微型 NumPy 解码器把邻近三个硬槽的 H 做固定、奇偶分离的随机压缩，再用共享的线性最小二乘拟合掩码实、虚目标；只用于验证形状、梯度方向的代数替身和可训练损失（未做反向传播），不随候选前端运输。原型编码变换本身固定，无端到端训练证据。生产版可同时训练共享 FIR 等前端参数和仅重构用的解码器，仍不得加时序/相位分类、对比损失、模板坐标、任务条件路由或真值参考。当两种同分布未来仅隐藏位不同，条件均值是平方损失最优，独立随机相位无法恢复；不可通过偷看遮挡区来“改善”这个上限。

## 4. 对称性及边界的精确定义

- 全局 x→e^{iθ}x：P、u 乘 e^{iθ}；H 所有列不变，uD(H) 同步旋转。对任意实滤波、实投影有 H(conj x) 的实部/功率/支撑不变，虚部反号。偶通道生成 D 的实部、奇通道生成其虚部，因此整条原型重构也与共轭可交换。
- 平移是波形、有效掩码、目标掩码同步**零填充**平移，不是循环移位。整槽移位且没有裁掉会影响锚和相关项的可见支撑时，共同物理支撑上的 H 按槽移位。裁去了全局参考或历史关系时不要求完全一致；没有统一界保证任意亚槽移位等于槽置换。单样本穿越边界就是反例，边界位置误差须单报。完整隐块强制预测时，不得读取隐藏区内统计。跨页只在同一连续、同一相位参考的可证明采集段内共享；原型只处理单页。
- 测试只对样本数可被 64 整除、至少 128 的单页定义；8192 样本满足。短尾页先用 A 正确补齐，不把 padding 当观测。生产实现需 FP32 数值岛、幅度范围控制与 BF16 后重验；本地 NumPy float64 通过并不替代它们。

## 5. CPU 回放与下一步

`python test_v2b.py` 或有 pytest 时 `python -m pytest -q test_v2b.py`。实跑前者，NumPy 2.3.5，8/8：旋转/共轭；隐藏与 padding 改成 NaN/Inf 仍 H、预测逐元不变；等功率双段互换与符号；整槽非环绕平移、边缘裁剪；全盲与相同历史不同未来；仅 masked complex 最小二乘训练烟测、旋转/共轭重构；亚槽反例及暗区 RMS 非干扰；θ 与 θ+π 的反足关系与 ±π/3 的反射关系分开检查。没有读取波形档案、重跑历史 checkpoint、使用 GPU 或修改任何外部读出。下一轮只应先做开发样本上的方向消融（抹掉虚部/打乱时间槽）及同预算重构误差对照；在 V2-A/V2-C 固定后由未触碰的数据与预注册门槛决定是否晋级。不能把这些微测换算成任何 C5、时序或转移成功率。

## v2b.py

```python
"""CPU contract prototype only (NumPy). Not a trained front end or promotion reader."""
import numpy as np

SCALES = (1, 4, 16)
LAGS = (1, 2, 4)
# Column ranges: 8 power, 8 visibility, 8x2 reference products,
# 7x8x2 ordered region edges, 3x8x2 ordered sample-lag statistics.
ODD = np.zeros(192, bool)
ODD[17::2] = True

def pack(c):
    return np.stack([c.real, c.imag], axis=-1).reshape(-1)

def encode(x, visible):
    """x: complex one-page IQ, length multiple of 64; raw secret never used before where.
    Returns (24x192 exported H, one training-only visible phase carrier or 0).
    No carrier magnitude/index, raw token, or per-example metadata reaches decoder."""
    x = np.asarray(x, dtype=np.complex128)
    m = np.asarray(visible, bool)
    if x.ndim != 1 or x.shape != m.shape or len(x) < 128 or len(x) % 64:
        raise ValueError("need one aligned page with eight equal regions and subregions")
    x = np.where(m, x, 0j)
    if not np.isfinite(x).all():
        raise ValueError("nonfinite visible sample")
    a = np.abs(x)
    peak = a.max()
    # First sufficiently strong visible sample; ties use original temporal order.
    ref = x[np.flatnonzero(m & (a >= 0.5*peak))[0]] if peak > 0 else 0j
    u = ref / abs(ref) if ref != 0 else 0j
    R = len(x)//8
    z0, v0 = x.reshape(8, R), m.reshape(8, R)
    basis = np.random.default_rng(167).choice([-1.,1.],size=(8,R))
    basis[0] = 1.0   # DC and seven broadband real sketches, shared across time
    H = np.zeros((3, 8, 192))
    for s, w in enumerate(SCALES):
        z = np.zeros_like(z0)
        ok = np.zeros_like(v0)
        # trailing box FIR, never wrapping or crossing a region boundary
        windows = np.lib.stride_tricks.sliding_window_view(z0, w, axis=1)
        supported = np.lib.stride_tricks.sliding_window_view(v0, w, axis=1).all(axis=-1)
        ok[:,w-1:] = supported
        z[:,w-1:] = np.where(supported, windows.mean(axis=-1), 0)
        n = np.maximum(1,ok.sum(axis=1))
        proj = z @ basis.T / n[:,None]
        for g in range(8):
            o = ok[g].reshape(8,-1)
            y = z[g].reshape(8,-1)
            H[s,g,:8] = np.log1p(np.sum(np.abs(y)**2,axis=1)/np.maximum(1,o.sum(axis=1)))
            H[s,g,8:16] = o.mean(axis=1)
            H[s,g,16:32] = pack(proj[g]*np.conj(u))
            for d in range(1,g+1):
                edge = proj[g]*np.conj(proj[g-d])  # later times earlier*, not symmetrized
                H[s,g,32+16*(d-1):32+16*d] = pack(edge)
            for j,lag in enumerate(LAGS):
                both = ok[g,lag:] & ok[g,:-lag]
                corr = np.zeros(R,dtype=complex)
                support = np.zeros(R,dtype=bool)
                corr[lag:] = np.where(both,z[g,lag:]*np.conj(z[g,:-lag]),0j)
                support[lag:] = both
                v = corr.reshape(8,-1).sum(axis=1)/np.maximum(1,support.reshape(8,-1).sum(axis=1))
                H[s,g,144+16*j:160+16*j] = pack(v)
    return H.reshape(24,192), u

def context(H):
    # Small task-blind contextual decoder input, with no target samples or positions.
    h = np.asarray(H).reshape(3,8,192).transpose(1,0,2).reshape(8,576)
    pad = np.pad(h,((1,1),(0,0)))
    h = np.concatenate([pad[i:i+8] for i in range(3)],axis=-1)
    sign = np.tile(ODD,9)
    rng = np.random.default_rng(731)  # fixed label-independent projections for a tiny CPU example
    return [h[:,sel] @ (rng.standard_normal((sel.sum(),12))/np.sqrt(sel.sum()))
            for sel in (~sign,sign)]

def fit_masked(records):
    """Only labels are held-out complex observations. Mask covers RAW parent indices.
    Training-only decoder; no coordinates, phase labels, timing labels, or evaluation readers.
    Each record (x, acquired, hidden), common page length. Omit unacquired positions.
    If u==0, prediction must be zero and its MSE is constant in decoder params."""
    e, b, y, mask = [], [], [], []
    for x, acquired, hidden in records:
        x = np.asarray(x)
        a, t = np.asarray(acquired,bool), np.asarray(hidden,bool)
        h, u = encode(x,a & ~t)
        p, q = context(h)
        e.extend(p); b.extend(q)
        y.extend((x*np.conj(u)).reshape(8,-1))
        mask.extend((a&t&(abs(u)>0)).reshape(8,-1))
    if not y: raise ValueError("empty training set")
    y, m = np.array(y), np.array(mask)
    weights = []
    for design, target in [(np.array(e),y.real),(np.array(b),y.imag)]:
        w = np.zeros((design.shape[1],y.shape[1]))
        for i,M in enumerate(m.T):
            if M.any(): w[:,i] = np.linalg.lstsq(design[M],target[M,i],rcond=1e-8)[0]
        weights.append(w)
    return weights

def predict(H,u,weights):
    e, b = context(H)
    return (u*(e@weights[0] + 1j*(b@weights[1]))).ravel()

def masked_mse(pred,x,acquired,hidden):
    idx = np.asarray(acquired,bool)&np.asarray(hidden,bool)
    if not idx.any(): raise ValueError("no evaluable target")
    return float(np.mean(np.abs(np.asarray(pred)[idx]-np.asarray(x)[idx])**2))
```

## test_v2b.py

```python
import numpy as np
from v2b import encode, fit_masked, predict, masked_mse, ODD
from numpy.testing import assert_allclose

def sample(seed, n=512):
    rng = np.random.default_rng(seed)
    return (rng.normal(size=n)+1j*rng.normal(size=n))*0.2, rng.random(n)>.15

def test_packet_unitary_and_conjugation():
    x,m=sample(1)
    h,u=encode(x,m)
    a=np.exp(1j*.77)
    g,v=encode(a*x,m)
    k,w=encode(x.conj(),m)
    assert h.shape==(24,192) and np.isfinite(h).all()
    assert_allclose(g,h,atol=1e-12); assert_allclose(v,a*u)
    assert_allclose(k[:,~ODD],h[:,~ODD],atol=1e-12)
    assert_allclose(k[:,ODD],-h[:,ODD],atol=1e-12)
    assert_allclose(w,u.conjugate())

def test_hidden_and_padding_noninterference():
    rng=np.random.default_rng(8)
    x,acq=sample(2)
    target=rng.random(len(x))<.25
    m=acq&~target
    h,u=encode(x,m)
    bad=x.copy(); bad[~m]=complex(np.nan,np.inf)
    g,v=encode(bad,m)
    assert np.array_equal(h,g) and u==v
    weights=[np.ones((12,len(x)//8)),np.ones((12,len(x)//8))]
    assert np.array_equal(predict(h,u,weights),predict(g,v,weights))
    alt=x.copy(); alt[acq&target] += 91+7j
    assert masked_mse(predict(h,u,weights),alt,acq,target)!=masked_mse(predict(h,u,weights),x,acq,target)

def test_ordered_cross_region_changes_sign_at_equal_power():
    x=np.zeros(512,complex); x[80:96]=1; x[330:346]=1j
    a=np.ones(512,bool)
    h,_=encode(x,a); k,_=encode(x.conj(),a)
    # Region 5 relative to region 1: lag 4, DC channel 0; positive after-minus-before.
    j=32+16*3
    assert h[5,j+1]>1e-4 and k[5,j+1]<-1e-4
    assert_allclose(h[:,:8],k[:,:8],atol=1e-14)
    # Later-vs-earlier toy witness; no C5 labels in encoder.
    y=np.zeros_like(x); y[80:96]=1j; y[330:346]=1
    r,_=encode(y,a)
    assert_allclose(h[5,j:j+2],r[5,j:j+2]*[1,-1],atol=1e-14)

def test_nonperiodic_translation_and_boundary():
    x,m=sample(12); x[:64]=x[-128:]=0; m[:64]=m[-128:]=False
    k=64
    h,u=encode(x,m)
    y=np.r_[np.zeros(k,complex),x[:-k]]
    v=np.r_[np.zeros(k,bool),m[:-k]]
    g,w=encode(y,v)
    h=h.reshape(3,8,192); g=g.reshape(3,8,192)
    assert_allclose(g[:,1:],h[:,:-1],atol=1e-12)
    assert_allclose(g[:,0],0); assert_allclose(u,w)
    # last-bin signal must disappear, not reappear at time zero.
    x[:]=0; x[-4:]=1+1j; shifted=np.r_[np.zeros(k),x[:-k]]
    t,_=encode(shifted,np.ones(len(x),bool))
    assert np.max(np.abs(t[:,:8]))==0

def test_fully_unobserved_and_unpredictable():
    x,m=sample(3)
    h,u=encode(x,np.zeros_like(m))
    assert u==0 and not h.any()
    w=[np.ones((12,len(x)//8))]*2
    p=predict(h,u,w)
    assert np.all(p==0) and masked_mse(p,x,np.ones_like(m),np.ones_like(m))>0
    a=x.copy(); q=np.ones_like(m)
    a[-1]=2+3j; b=a.copy(); b[-1]=-2-3j; q[-1]=False
    ha,ua=encode(a,q); hb,ub=encode(b,q)
    assert np.array_equal(ha,hb) and ua==ub
    assert abs(a[-1]-b[-1])>1 and np.array_equal(predict(ha,ua,w),predict(hb,ub,w))

def test_pure_masked_complex_fit_and_rotation():
    rng=np.random.default_rng(66); n=256
    rec=[]
    for i in range(18):
        theta=rng.uniform(-np.pi,np.pi)
        a=np.ones(n,bool); t=rng.random(n)<.18
        x=(1+0.15*np.cos(np.arange(n)*np.pi/32))*np.exp(1j*(theta+np.arange(n)*.013))
        rec.append((x,a,t))
    w=fit_masked(rec)
    x,a,t=rec[0]; m=a&~t
    h,u=encode(x,m); p=predict(h,u,w)
    old=sum(masked_mse(0*r,r,ac,ta)*np.sum(ac&ta) for r,ac,ta in rec)
    new=sum(masked_mse(predict(*encode(r,ac&~ta),w),r,ac,ta)*np.sum(ac&ta) for r,ac,ta in rec)
    assert np.isfinite(new) and new<.99*old    # fit/smoke, not held-out evidence
    c=np.exp(.53j); g,v=encode(c*x,m); z=predict(g,v,w)
    assert_allclose(z,c*p,atol=1e-8); assert_allclose(masked_mse(z,c*x,a,t),masked_mse(p,x,a,t))
    g,v=encode(x.conj(),m); assert_allclose(predict(g,v,w),p.conj(),atol=1e-8)

def test_partial_shift_not_promised_and_no_hidden_rms_leak():
    x=np.zeros(512,complex); x[63]=3j; m=np.ones(512,bool)
    g,_=encode(x,m)
    r=np.r_[0j,x[:-1]]; z,_=encode(r,m)
    assert g[0,:8].sum()>0 and z[0,:8].sum()==0 and z[1,:8].sum()>0
    a=np.ones_like(m); a[64]=False
    p,u=encode(r,a); r[64]*=1e12; q,v=encode(r,a)
    assert np.array_equal(p,q) and u==v


def test_antipodal_is_not_reflection():
    # Held-out endpoint geometry is theta vs theta+pi. Signed reflection is a separate dev test.
    def rows(theta):
        x=np.zeros(512,complex); x[80:96]=1; x[330:346]=np.exp(1j*theta)
        h,_=encode(x,np.ones(len(x),bool))
        return h[5,80:82]  # g=5, lag=4, DC channel
    t=.37
    assert_allclose(rows(t+np.pi),-rows(t),atol=1e-14)
    assert_allclose(rows(-np.pi/3),rows(np.pi/3)*[1,-1],atol=1e-14)
    assert abs(rows(np.pi/3)[1])>1e-4

if __name__=='__main__':
    tests=[v for k,v in list(globals().items()) if k.startswith('test_')]
    for f in tests: f(); print('PASS', f.__name__)
    print(f'{len(tests)} synthetic contract checks passed')
```

### 文件 SHA-256
SPEC_ZH.md: 6a442051fa356e9baf2a9398f3ca1aa3bd72c3206eed698212b876b83d4a34a5
v2b.py: b027a9504b3e1cb800d249ac402a9d8fb4692b54667604d7fe0d65af96a1ed96
test_v2b.py: 01567ea5c710b6ca88f388df3a307455b47c2faecd7b98a5a8e36da9fc038888