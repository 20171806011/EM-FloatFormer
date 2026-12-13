# Phase 2 v2-A：保护原 QR 的零初始化残差接口

**建议先做固定 92-token 加性接口，不晋级 Phase 3A。** 试验臂是 `[raw, beta_s Q_s s + U d, meta]`，不是 `sqrt(1-rho^2)·QR + rho·U h`。这一改动消除对 QR 的主动衰减，并提供精确的零残差回退；**不能保证任何未修改浅读出器对非零残差都不退化**。在给定报告中，幅度在直接 h 510/512、混合线性 478/512（93.36%，按提供报告舍入），混合浅读出只有 1/512。频偏常量臂在独立频谱仪器中 321/512 对 QR 407/512，能否满足绝对容差和符号是不同问题。以上是委托附带的单种子诊断，不是本次复跑或独立确证。此批次不宣称 C5 或时间已修复。

## 实际源码与因果结论

基线 [eff5d5f](https://github.com/20171806011/EM-FloatFormer/commit/eff5d5f08f3f39185478efd8acab157f76599fcd)：
- [iq_frontend.py §644 起](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/iq_frontend.py#L644-L724)：64 raw、24 spectral、4 meta，原投影后拼接，再可选转 dtype。raw 重建只读前 64；power_only 关闭原 raw 并调用 power-only 谱特征。meta/掩码合同必须由旧实现沿用。
- [phase2_relational_encoder.py §1144 起](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_relational_encoder.py#L1144-L1195)：早退到 legacy；full 先拼两个正交方向，QR 前置衰减，最终统一转 dtype。补丁必须同时覆盖单页与多页集成，当前原型仅是单页批量接口。
- [Phase1ShallowProbe](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase1_legibility_probe.py#L1567-L1619) 及 [CalibratedPhase1ShallowProbe](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase1_option_a_probe.py#L848-L930)：宽 64 的 token 投影，叠加坐标投影及偏置，再 LN、带掩码的自注意力、查询池化及 MLP；并非单一 LN。

令 q=beta_s Q_s s，u=beta_s rho U h，a=sqrt(1-rho²)，p=C(aWq+Wu+b+W_c c)，C=I−11ᵀ/64。忽略最后仿射时 LN=p/σ，σ²=||p||²/64+ε；雅可比 J=(C−ppᵀ/(64σ²))/σ。即使 Q_sᵀU=0，也不推出 (CWQ_s)ᵀ(CWU)=0。输出扰动经过投影的核、LN 去均值及近径向抑制，再进入共享注意力；相同残差也能改变两例的 σ、雅可比与注意力权重。纯衰减仅在没有未同步缩放的坐标/偏置且 ε 可忽略等特殊情形近似被抵消。例：取 WQ_s、WU 映射到同一输出轴，说明正交输入不保证任何冻结读出时的无干扰。反之若诊断 WU=0 且关闭/配平坐标等，看到的收益只能说明某个控制下的瓶颈。16.80 pp 不等于 25% 的能量；LN、投影、池化和同号阈值尚未因果分解。

## 合同及方案权衡

- `d = normclip(tanh(g) ⊙ center_valid(h))` 在 U 坐标中生成，原型在投影后按 ||Ud||≤c||q|| 裁剪，c 初始建议 1/8，逐通道 g 从零开始；中心化先减有效锚再减均值，消掉跨同页有效 token 完全常量的 h，空页与无效槽贡献为零。对位置依赖常量模板另设训练集确定的冻结模板 null 对照，不可声称页中心化会消除所有 nuisance。含信息的页平均也会被去除：将去中心、固定 null、全页 DC 容量做成开发消融，不把 (h) 中的幅度可读性当作该接口已保住的结论。
- 首选持有同一原始 legacy FP32 基线与单次转换；`power_only/raw_only/meta_only` 完全绕过 summarize 和 gate，使用各独立冻结的正确旧模式，不在共享对象上反复切换其状态。严格 `torch.equal` 的实际 C5 对照必须用原生成器构造 matched metadata/mask、完整 92×2560 检查；包装器只承诺忠实保留旧模式输出，它既不会修复旧模式泄露，也不会把非相等假造为相等。未启用/推理零 gate 返回旧基线；训练零 gate 仍走可微加法以学习 gate，不能同时把残差投影和 gate 初始化为零；不承诺浮点 −0 的二进制符号位。Torch dtype 一律 FP32 basis/gate 再统一 BF16，锁权和哈希；若更换 Q_s 必须重做 U 的补空间和监测。
- 正交与逆：设 Q=Q_s、β>0；投影误差 `Qᵀ BF16(q+Ud)/β−s` 的范数 ≤ `||QᵀQ−I||·||s|| + ||QᵀU||·||d||/β + ||Q||·2^-8·||q+Ud||/β`（有限、正常数值范围、逐元素 round-to-nearest、忽略 FP32 运算项；审计时另外记后者和次正规数）。相对精确 QR 方向的量化误差不必为零，不能从此证明端点 BF16 pass-rate；raw/meta 逐位保持且旧 raw inverse 仅读 raw，所以在固定旧逆算器和指标下 raw NRMSE 与以同一 raw inverse 为输入的物理参考应完全相同。任何谱逆或更广的数据依赖 P0 用真实 manifest、基线/候选同例跑相对 gate。实际验收：raw/meta BF16 等值、原 NRMSE 门槛原封不动、报告绝对/相对 NRMSE、P0 成功率非劣不超过 2 pp（不要把 NRMSE 当百分点）。要对固定读出取得全输入非退化，普遍可行的是保留未修改支路作显式回退；任何非零的新嵌入必须实测。
- 双路分别投影/归一化能把残差竞争移到前端各自分支，仍须压回同一个 2560 维 token 给**锁定**仪器；任意联合前归一化会破坏正交逆，禁止。槽位重分配若覆盖 64+24+4 中任一条旧信息，不再自动有同路径 P0/无损回退，更不是零膨胀。首轮排除。只用已有 24 个谱槽的通用子空间，不新增文本、endpoint、prompt、标签、答案相关坐标。仅在因果对照中离线输出 U/QR 诊断，不向宿主或晋级探针暴露 lane 元数据。

## 锁定对照（每个臂相同样本顺序、掩码、BF16 边界和锁定探针）

1. QR；a·QR；等范数 QR（按事先锁定的公共开发集尺度，或用仅由 QR 给出的预定目标范数）。不能拿同一样本 `||h||` 调 QR 的缩放充当无信息对照，除非另把它明确标为有泄露风险的诊断。
2. 同 rho ∈ {0, 0.125, 0.25, 0.5} 的旧混合，分别用常量、严格分组内去身份配对乱序、真实对齐、独立同范数随机 h；先匹配注入径向分布/处理掩码，使用相同底座。既报告未匹配幅度臂也报告这些对照，不能事后挑每个 endpoint 的 rho。
3. 受保护加性接口：禁用、零 gate、冻结常量、分组 shuffle、aligned；冻结 Q/旧投影，给定同等参数与训练预算。报告每层投影/LN/pool 的差向量、同号/相反号与频率误差超标表，先用不重训的相同读出做因果诊断，再按原定相同训练协议比候选读出（不改变结构、容量或输入合同）。复验旧 P0 和真实 BF16 parity 方可进入新封存 P1；历史切片不是晋级证据。
4. 当频率不劣而幅度无收益，就不要宣称解瓶颈；改问中心化是否移除了有用 DC。只有接口和频率都达门槛，才接 B 的通用复数表征。若新封存和独立 seed 的 blocking endpoints 有任何失败，保留 QR，拒绝 Phase 3A。

## 文件和验证分界

建议位置：`research/stage14_open_signal/PHASE2_V2_INTERFACE_SPEC.md`、`research/stage14_open_signal/phase2_v2_interface.py`、`research/stage14_open_signal/tests/test_phase2_v2_interface.py`。本答复提供源码，由拥有合适权限的操作者整合。运行 `PYTHONPATH=research/stage14_open_signal python -m pytest -q research/stage14_open_signal/tests/test_phase2_v2_interface.py`。当前云环境没有 Torch/pytest，只成功通过 Python 语法编译及独立 NumPy BF16 round-to-nearest 数值夹具；附带 pytest 未运行。真实旧前端、电磁 C5、checkpoint、CUDA、整套 P0/P1、预算和晋级均未运行或批准。


校验补充：96 个 NumPy 合成谱槽的最大相对 QR 投影误差为 0.00016864355791565614；这是 BF16 舍入仿真，不是 Torch 测试或项目实测。结论仅回传科研文本，未写 GitHub。

## phase2_v2_interface.py
```python
"""Development prototype: frozen QR + bounded, task-blind orthogonal residual."""
import math
import torch
from torch import nn
from torch.nn import functional as F

RAW, SPEC, TOTAL, WIDTH = 64, 24, 92, 2560
MODES = {"full", "power_only", "raw_only", "meta_only"}

class ProtectedRouter(nn.Module):
    def __init__(self, q_s, u, cap=0.125, tol=2e-5):
        super().__init__()
        if q_s.ndim != 2 or u.ndim != 2 or q_s.shape[0] != WIDTH or u.shape[0] != WIDTH:
            raise ValueError("invalid bases")
        if not (math.isfinite(cap) and cap >= 0 and math.isfinite(tol) and tol > 0):
            raise ValueError("invalid cap/tolerance")
        q, v = q_s.detach().float().clone(), u.detach().float().clone()
        q64, v64 = q.double(), v.double()
        def defect(x):
            return torch.linalg.matrix_norm(
                x.T @ x - torch.eye(x.shape[1], device=x.device, dtype=x.dtype), ord=2
            )
        if not q.shape[1] or not v.shape[1] or not bool(
            (defect(q64) <= tol) & (defect(v64) <= tol)
            & (torch.linalg.matrix_norm(q64.T @ v64, ord=2) <= tol)
        ):
            raise ValueError("basis not adequately isometric/orthogonal")
        self.register_buffer("q_s", q)
        self.register_buffer("u", v)
        self.gate = nn.Parameter(torch.zeros(v.shape[1], device=v.device))
        self.cap = float(cap)

    def forward(self, base, mode, summary=None, valid=None, *, enabled=True, out_dtype=torch.bfloat16):
        if mode not in MODES or base.ndim != 3 or base.shape[1:] != (TOTAL, WIDTH):
            raise ValueError("invalid mode or packet")
        if base.dtype != torch.float32:
            raise ValueError("base must be original FP32 packet, cast only at export")
        if mode != "full" or not enabled or self.cap == 0:
            return base.to(dtype=out_dtype)
        if not self.training and not bool(torch.count_nonzero(self.gate)):
            return base.to(dtype=out_dtype)
        if summary is None or valid is None:
            raise ValueError("full arm requires pre-question summaries and acquisition mask")
        with torch.autocast(device_type=base.device.type, enabled=False):
            h = summary().float()
            if h.shape != (base.shape[0], SPEC, self.u.shape[1]):
                raise ValueError("invalid summary shape")
            if valid.dtype != torch.bool or valid.shape != h.shape[:2]:
                raise ValueError("invalid spectral mask")
            if not bool(torch.isfinite(h[valid]).all()):
                raise ValueError("nonfinite valid summary")
            # Difference before mean: an exactly identical slot vector cancels bit-exactly,
            # rather than depending on summation of 24 copies in FP32.
            clean = torch.where(valid[..., None], h, 0.)
            first = valid.to(torch.int64).argmax(dim=1)
            anch = clean[torch.arange(len(clean), device=h.device), first, None, :]
            d = torch.where(valid[..., None], clean - anch, 0.)
            n = valid.sum(dim=1, keepdim=True).clamp_min(1)[..., None]
            z = torch.where(valid[..., None], d - d.sum(dim=1, keepdim=True)/n, 0.)
            coeff = z * self.gate.float().tanh()
            delta = F.linear(coeff, self.u.float())
            s = base[:, RAW:RAW+SPEC]
            bound = self.cap * torch.linalg.vector_norm(s, dim=-1, keepdim=True)
            norm = torch.linalg.vector_norm(delta, dim=-1, keepdim=True)
            f = torch.minimum(torch.ones_like(norm), bound/norm.clamp_min(1e-12))
            spec = s + delta*f
        return torch.cat((base[:, :RAW], spec, base[:, RAW+SPEC:]), dim=1).to(dtype=out_dtype)

def diagnostic_coeff(tokens, q_s, beta):
    """Diagnostic QR recovery only; do not feed this to the locked external reader."""
    if not (math.isfinite(beta) and beta > 0):
        raise ValueError("invalid QR scale")
    return (tokens[:, RAW:RAW+SPEC].float() @ q_s.float()) / beta

def encode_page(router, iq, metadata, *, legacy_by_mode, summarize, spectral_valid,
                mode="full", enabled=True, out_dtype=torch.bfloat16):
    """legacy_by_mode maps names to independently configured frozen legacy callables."""
    if mode not in MODES:
        raise ValueError("invalid mode")
    base = legacy_by_mode[mode](iq, metadata, out_dtype=torch.float32)
    return router(base, mode, lambda: summarize(iq, metadata), spectral_valid,
                  enabled=enabled, out_dtype=out_dtype)

```

## tests/test_phase2_v2_interface.py
```python
import torch
from phase2_v2_interface import ProtectedRouter, diagnostic_coeff

def fixture():
    torch.manual_seed(31)
    q, _ = torch.linalg.qr(torch.randn(2560, 12))
    q_s, u = q[:, :8], q[:, 8:]
    base = torch.randn(2, 92, 2560)
    base[:,64:88] = torch.randn(2,24,8) @ q_s.T
    h = torch.randn(2,24,4)
    v = torch.ones(2,24,dtype=torch.bool)
    v[0,0] = False
    return ProtectedRouter(q_s,u), base, h, v

def test_zero_equality_and_trainability():
    r,x,h,v = fixture()
    y = r(x,"full",lambda:h,v)
    assert torch.equal(y, x.bfloat16())
    z = r(x,"full",lambda:h,v,out_dtype=torch.float32)
    (z[:,64:88] * (h @ r.u.T)).sum().backward()
    assert r.gate.grad.abs().sum() > 0
    r.eval()
    assert torch.equal(r(x,"full"),x.bfloat16())

def test_early_power_only_and_constant():
    r,x,h,v = fixture()
    with torch.no_grad():
        r.gate.fill_(0.8)
    def forbidden():
        raise AssertionError("ablation evaluated phase lane")
    p = x.clone()
    # Synthetic contract stub: a real frontend twin test is still mandatory.
    p[:, :64].zero_()
    p[1].copy_(p[0])
    y = r(p,"power_only",forbidden,v)
    assert torch.equal(y,p.bfloat16()) and torch.equal(y[0],y[1])
    const = h[:,7:8].expand(-1,24,-1)
    assert torch.equal(r(x,"full",lambda:const,v),x.bfloat16())
    assert torch.equal(r(x,"full",lambda:h,v,enabled=False),x.bfloat16())

def test_protected_slices_and_bounded_inversion():
    r,x,h,v = fixture()
    with torch.no_grad():
        r.gate.fill_(1.)
    y = r(x,"full",lambda:h,v)
    assert torch.equal(y[:,:64],x[:,:64].bfloat16())
    assert torch.equal(y[:,88:],x[:,88:].bfloat16())
    target = diagnostic_coeff(x,r.q_s,1.)
    delta = diagnostic_coeff(y,r.q_s,1.) - target
    assert (delta.norm(dim=-1)/target.norm(dim=-1)).max() < .007
    z = r(x,"full",lambda:h,v,out_dtype=torch.float32)
    assert torch.allclose(diagnostic_coeff(z,r.q_s,1.),target,atol=5e-6,rtol=0)
    assert torch.equal(z[0,64],x[0,64])

```