# 通用形式化与数值双认证数学工具库（Universal Mathematical Toolkit）

本目录将连续相位证据路由、自适应感知边界相变及非交换递归前缀路由中的核心推导方法，提炼并泛化为四个独立于具体算例、兼具 **Lean 4.36.0 + Mathlib4 机器证明** 与 **Python 区间有理证书 / 轨迹探针** 的可复用数学引擎。

---

## 一、四大核心模块与形式化覆盖表

全部 4 个 Lean 4 模块共 **24 条公开根定理**，均在 `Lean 4.36.0 + Mathlib v4.36.0` 下通过零 `sorry`、零 `admit`、零自定义公理审计（完整内核输出见 [`lean4/AXIOM_MANIFEST.txt`](lean4/AXIOM_MANIFEST.txt)）。

| 模块支柱 | Lean 4 形式化核 | Python 可执行引擎 | 解决的通用数学与诊断问题 |
| :--- | :--- | :--- | :--- |
| **1. 非交换二次通量与精确轨迹归因** | [`lean4/QuadraticFlux.lean`](lean4/QuadraticFlux.lean)（6 条根定理） | [`u_math_toolkit/quadratic_flux.py`](u_math_toolkit/quadratic_flux.py) | 任意时变非交换递归 $S_{t+1}=S_t A_t+B_t$ 在广义度量 $M\succ 0$ 下的拉回耗散伸缩恒等式 $M-P_{0:K}MP_{0:K}^\top$、免正规性窗口一致指数稳定谱检测、**零截断误差**的有限差反事实归因账本（精确守恒拆分衰减门 $\delta\alpha$、步长门 $\delta\beta$、键旋转 $\delta K$ 与写入 $\delta B$），以及乘性/加性量化噪声二阶矩选层优化器。 |
| **2. 群商空间调和盲点筛与率失真包络** | [`lean4/QuotientHarmonicSieve.lean`](lean4/QuotientHarmonicSieve.lean)（5 条根定理） | [`u_math_toolkit/harmonic_sieve.py`](u_math_toolkit/harmonic_sieve.py) | 推广至任意对称阶星座（连续 $U(1)$、BPSK $M=2$、QPSK $M=4$、一般 $M$-PSK）与多导频排布的整数格陪集盲点自动判定、跨窗 $M$ 次非线性去调制借桥检测（如 $Z_j\overline{Z_i}^M Y_0^{M-1}$ 频偏相消）、无噪 Dirichlet 周跳地板计算，以及带严格上下有理分数证书的 Bessel / Legendre 率失真求解器。 |
| **3. 极大测度筛与曲率关联逆定理机器** | [`lean4/IncidenceCulling.lean`](lean4/IncidenceCulling.lean)（6 条根定理） | [`u_math_toolkit/incidence_converse.py`](u_math_toolkit/incidence_converse.py) | 无根号三次 Hölder 不交坏区间剔除界 $(\sum \mu_k)^3 \le A^2 H^2 V$、确定性上下黎曼和 + 解析尾界包络的两态高斯平移贝叶斯核 $H(c)$ 与 $C_2(c)$ 有理证书生成器、任意光滑单调感知族 $T_t = z - t F(s)$ 的高低噪临界相图与薄层分源混合边界，以及斜率分离曲线管关联 Kővári–Sós–Turán 核验器。 |
| **4. 上线 GPU 前的四维架构复杂度预检门** | [`lean4/ArchitectureGate.lean`](lean4/ArchitectureGate.lean)（7 条根定理） | [`u_math_toolkit/architecture_gate.py`](u_math_toolkit/architecture_gate.py) | 投产 GPU 训练前对任务数据进行四轴静态数学预检：① 末端观测原像纤维异值碰撞率硬下限；② Borsuk–Ulam 对径奇映射连续瓶颈维数阻塞；③ 标量题码排序异号跳变数与深度 $D$ 无共享 ReLU 最小宽度下界；④ 跨信道未知符号约定极小极大样本律 $\tfrac12(1-1/n)^m$ 与二维广义反射宇称复合算子合成器。 |

---

## 二、快速复现与证书核验

### 1. 运行 Python 全量单元测试与有理证书导出

```sh
python research/universal_math_toolkit/run_all_checks.py
```

该脚本自动执行 `tests/test_universal_toolkit.py` 中的全部 8 组不变式与推广测试（包括高维随机 Gated-DeltaNet 零残差守恒对拍、QPSK 四阶跨频偏借桥蒙特卡洛核验、二次非线性感知族相图推导、以及 1024 词标量题码变号审计），并生成带精确有理分数上下界（可直接粘贴为 Lean 4 不等式）的 [`certificates/certified_constants.json`](certificates/certified_constants.json)。

### 2. 运行 Lean 4 内核验证

在配置了固定版本 `Lean 4.36.0 + Mathlib v4.36.0` 的工程根目录下，分别核验四个模块：

```sh
lake env lean research/universal_math_toolkit/lean4/QuadraticFlux.lean
lake env lean research/universal_math_toolkit/lean4/QuotientHarmonicSieve.lean
lake env lean research/universal_math_toolkit/lean4/IncidenceCulling.lean
lake env lean research/universal_math_toolkit/lean4/ArchitectureGate.lean
```

---

## 三、典型调用示例

```python
import math
import numpy as np
from u_math_toolkit import (
    analyze_coset_blindness,
    audit_task_architecture,
    build_gated_householder,
    exact_counterfactual_attribution,
)

# 1. 判定 QPSK 多窗口在未知频偏 [-pi, pi] 下哪些窗口可借 4 次谐波跨频偏恢复
sieve = analyze_coset_blindness(
    pilot_times=[0.0],
    payload_times=[1.0, 2.0, 4.0],
    omega_max=math.pi,
    mod_orders=[4, 4, 4],
)
for w in sieve["windows"]:
    print(w.window_index, w.multi_window_coset_blind, w.bridge_witness_description)

# 2. 对任意非交换递归模型的基线与残差轨迹做 100% 精确守恒归因
A0 = [build_gated_householder(0.95, 1.1, np.array([1.0, 0.0]))]
A1 = [build_gated_householder(0.92, 1.3, np.array([0.8, 0.6]))]
B0 = [np.zeros((1, 2))]
ledger = exact_counterfactual_attribution(
    np.array([[1.0, 0.0]]), A0, B0,
    np.array([[1.0, 0.0]]), A1, B0,
    alpha_seq=[0.95], alpha_bar_seq=[0.92],
    beta_seq=[1.1], beta_bar_seq=[1.3],
    k_seq=[np.array([1.0, 0.0])], k_bar_seq=[np.array([0.8, 0.6])],
)
assert ledger.conservation_residual_fro < 1e-14
```

---

## 四、适用边界说明

- **形式化与数值分工**：24 条 Lean 4 根定理覆盖全部矩阵伸缩、实内积空间耗散、可测码本包络、Gibbs 对偶、丢番图陪集锁定、无根号三次 Hölder 筛、Kővári–Sós–Turán 柯西界与广义反射 Cayley–Hamilton 负标量复合；超越函数定积分（修正 Bessel 比值与双曲正割高斯核）由确定性单调上下黎曼和加解析尾界生成精确有理区间包络，存于 `certificates/certified_constants.json`。
- **模型与真实硬件衔接**：`quadratic_flux` 在给定冻结或干预后的门/键/写入轨迹上提供精确代数分解；要在真实多模态宿主上做完整因果归因，仍需配合下游层重前向干预实验。
