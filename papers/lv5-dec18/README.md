# LV5 (R1–R303 + R201-Persistent) · Five Standalone Monographs (English PDF + LaTeX + Markdown)

**Snapshot date: 19 December 2026 (UTC+8).**  
This directory delivers the complete `research/lv5-open-dec17/` mathematical program (Rounds R1–R303 plus our complete resolution of the R200 Priority Open Question in `r201_noisy_amortization_persistent/`) as **five standalone, publication-grade English monograph PDFs** totaling 139 monograph pages (with full self-contained LaTeX `.tex` sources, complete proofs, and 14 vector TikZ figures), plus a 4-page English suite overview PDF (`00-overview.pdf`), synchronized bilingual Markdown editions, exact commit-pinned provenance, zero-dependency Python exact rational replays, and **cloud GitHub Actions Lean 4 formal verification** covering all 41 zero-`sorry` Lean 4 files in the research tree.

---

## English PDF Suite & Five-Paper Index

**Suite Overview PDF:** [`00-overview.pdf`](00-overview.pdf) ([LaTeX](00-overview.tex), 4 pages)

| # | English PDF | LaTeX / Markdown | English Title / 中文标题（严格一一对应） | Pages | Primary Sources |
|---|---|---|---|---:|---|
| **01** | [`01-calibration-timing-and-credit-accounting.pdf`](01-calibration-timing-and-credit-accounting.pdf) | [`.tex`](01-calibration-timing-and-credit-accounting.tex) · [`.md`](01-calibration-timing-and-credit-accounting.md) | *Calibration Timing, Private Timing Randomization, and Online Credit Accounting Under Irreversible Memory Bottlenecks*<br>《不可逆记忆瓶颈下的校准时机、私有随机化选时与在线额度记账》 | 30 | R1–R25 · `information/`, `intervention/`, `adaptation/`, `MenuBinaryCore.lean`, 10 `information/*.lean`, 3 `information/matrix-chain/*.lean`, `adaptation/Credit.lean` (15 Lean 4.19.0 files) |
| **02** | [`02-causal-erasure-recorders-and-support-complexity.pdf`](02-causal-erasure-recorders-and-support-complexity.pdf) | [`.tex`](02-causal-erasure-recorders-and-support-complexity.tex) · [`.md`](02-causal-erasure-recorders-and-support-complexity.md) | *Pointwise-Optimal Causal Erasure Recorders on Public Control Trees and the Complexity of Support Discovery*<br>《公开控制树上的逐点最优因果擦除记录器与支持集发现复杂度》 | 24 | R26–R65, R215–R230 · `synthesis/WHEN_MAY_A_RECORDER_FORGET.md`, `information/tree-unequal/`, `information/gf-compiler/`, `information/conditional-audit/`, `information/succinct-support-complexity/`, `resource-nonsubstitutability/`, `r230_cognitive_resource_contract/` |
| **03** | [`03-coherent-aperture-and-harmonic-archives.pdf`](03-coherent-aperture-and-harmonic-archives.pdf) | [`.tex`](03-coherent-aperture-and-harmonic-archives.tex) · [`.md`](03-coherent-aperture-and-harmonic-archives.md) | *Minimax Coherent-Aperture Delay Limits and Non-Divisible Multi-Block Harmonic Archives*<br>《相干孔径延迟的极小极大极限与非整除多块谐波档案》 | 25 | R82–R100 · `fourier-exposure/`, `harmonic-block-archive/`, `r96`–`r99`, `r100_timing_milestone/` |
| **04** | [`04-archive-certificates-coupled-destructive-frontiers.pdf`](04-archive-certificates-coupled-destructive-frontiers.pdf) | [`.tex`](04-archive-certificates-coupled-destructive-frontiers.tex) · [`.md`](04-archive-certificates-coupled-destructive-frontiers.md) | *Operational Archive Certificates, Paid Continuation Covers, Coupled Destructive Frontiers, and Irreversible Rollback*<br>《可操作归档证书、付费延续覆盖、耦合破坏性前沿与不可逆回滚》 | 27 | R140–R150, R184–R200, R279–R303 · `r141`, `r191`, `r195`, `r200`, `r279..r302/Finite.lean`, `r303_coupled_destructive_frontier/` (`CoupledDestructiveCore.lean` — 25 Lean 4.37.0 files) |
| **05** | [`05-amortized-noisy-law-acquisition.pdf`](05-amortized-noisy-law-acquisition.pdf) | [`.tex`](05-amortized-noisy-law-acquisition.tex) · [`.md`](05-amortized-noisy-law-acquisition.md) | *Amortized Noisy Linear Law Acquisition Under Hard Persistent Memory and Autonomous Clocks*<br>《硬持久记忆与自主时钟下的带噪线性规律摊销获取》 | 33 | R201-Persistent (`6101389d`) · `r201_noisy_amortization_persistent/` (`NOISY_AMORTIZATION_FRONTIER.md`, `PREDICTIONS.md`, `audit.py`, `NoisyAmortizationCore.lean` — 162 Lean 4.36.0 theorems) |

The original suite was built with MiKTeX 24.1. Papers 01, 02 and 05 were rebuilt with pdfLaTeX (TeX Live 2025) after correcting the calibration rates in 01 (p. 19), the coordinate convention and bit-width statement in 02 (pp. 4–5), and the zero-budget case of the recurrence in 05 (p. 25). The page counts and reported benchmark values are unchanged.

To rebuild a manuscript, run the following command until cross-references stabilize (typically two or three passes).

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error <file>.tex
```

## 中文导读与推荐阅读顺序

本目录同时提供 **纯英文出版级专著 PDF（共 6 份：4 页总览 + 论文 01–05 共 139 页，含完整推导证明、独立 LaTeX 源码与原生 TikZ 矢量图）** 与中英对照 Markdown 版：

1. **论文 01（30 页，基础三支柱）**：系统展开四轴非可坍缩资源账本，完整证明私有硬币 RAC 构造、Adaptive Replay 引理、$p = 2\epsilon + c/\sqrt{K}$ 临界相变与等互信息/等 MAP 下的多项式记忆分离（含 $n=k=7$ 有限见证与流式算法）；给出单次主动校准的菜单打包律、周期破坏逆界与私有随机化选时严格优势（$<0.29945$）；并通过单包 LP 对偶、$O(b^{3/4})$ 虚拟债务最大不等式、多比特阈值跃迁（$3/4 \to 7/8$）与内容依赖表征价值（$1/20$ 对比 $5/82$）完整建立在线额度记账理论，附全部 15 个 R1–R47 Lean 4.19.0 形式化文件清单。
2. **论文 02（24 页，因果记录器与支持集复杂度）**：在四地址高斯抖动模型上完整证明 $7/9/10$ 比特访问契约分离与 Mills 尾界审计；从非线性区间装填逆界出发，经由 Constructions I–III 完整构造并证明公开控制树上**逐点同时最优**的单一线性因果记录器（含嵌套 Hall 匹配与 $LN(2^L+1)$ 根界）；给出 $\mathbb{F}_{2^\kappa}$ 多项式时间可执行认证编译器与寄存器分离、R41 支持集发现的 $\mathrm{NP}/\mathrm{FP}^{\mathrm{NP}[\log]}$-完全性归约、Shamir 二次隐身与 $\Theta(L/\lambda^2)$ 主动上下文审计、等互信息下的 $2^{A-2}$ 对比 $A$ 资源不可替代性，以及签名读取因式分解与 $1$ 比特终端档案下的 $\Theta(\log N/N)$ 对比 $\Theta(1/N)$ 写入器分离和失败闭环物理准入门。
3. **论文 03（25 页，连续孔径、谐波档案与改写时机）**：利用正交不变性与布朗嵌入完整证明相干孔径时延估计的极小极大常数 $(4/\pi^2)[\Phi^{-1}(1-\epsilon)]^2\sigma^2/(L^2\delta^2)$ 与 Rayleigh 尾界；通过 Parseval 碰撞与最大耦合区间细化，无须整除假设即证明非整除多块谐波档案的 $\Theta_\tau(K\log_2(H+1))$ 界与素数幂反例 $d_j=q^{j-1}$；并在射影关联模型 $\mathrm{PG}(r,q)$ 上统一无损公共细化、校准全支持提示 $D_2$ 速率、流式小块编解码器、Equitz–Cover 延迟改写前沿（$7/8$ 对比 $11/16$）与 $3^4=81$ 穷举审计。
4. **论文 04（27 页，操作证书、耦合破坏性前沿与回滚）**：完整串联 R141 交叉参考覆写律与块反例、R184–R195 延续覆盖、$C_5$ 乘积盒分离（$5$ 对比 $\ge 7$，含严格原始文献归属）、冷寻址坍塌、可空辅助票据与噪声自适应回滚停止（$1/16$ 对比 $7/80$）、R198–R200 规律/地址/路由三元分离，直至 R279–R303 的子空间读取指数（$1$ 对比 $m/(m+1)$）、未认证极性多世界风险凸包、R301 指数向任意非线性破坏性归档的端到端迁移（R303-B2），以及真实持久态截断屏障的种子下界（$11/32 > 1/3$），附全部 25 个 Lean 4.37.0 文件清单。
5. **论文 05（33 页，R200 优先开放问题总攻，旗舰专著）**：系统展开 R200 优先开放问题的完整解答，完整涵盖原专著全部 13 章与 162 条 Lean 4.36.0 定理、482 KB 零浮点精确有理数复算——包括主动二元实验引理、精确有限端点切换 $N_*$ 与五次查询反转、强制全局规律提取器；温/冷容量跃迁、二次方记忆阈值（$q=1,2$）与 Burnashev 零速率反馈指数；亚规律记忆（$W < k$）时钟指数、$(2,2,4,2,1,1/4)$ 四路极小极大层级（$177/1024 < 1419/8192 < 3739/21504 < 11631/65536 < 3/16 < R_A$）、单次查询 2 自治比特全局最优、全参数空间冷启动容量过渡统一相图公式 $V_W$、$(1+\epsilon)$ 近似动态规划、Matveev 渐近消失偏置障碍，以及 §13 三十余篇一次文献压力测试。

建议阅读顺序：**先读论文 05（33 页，最新核心总攻）或论文 01（30 页，奠基三支柱）**，再按需依次阅读 **论文 02（24 页）**、**论文 03（25 页）** 和 **论文 04（27 页）**。

---

## Commit-Pinned Provenance & Cloud Verification

| Milestone | Commit SHA | Verified Assets |
|---|---|---|
| R47 cumulative reviewed snapshot | `4c1b98ff370788700efce501eaadc9eea8fb0e3c` | `information/`, `intervention/`, `adaptation/`, `synthesis/`, `MenuBinaryCore.lean` |
| R191 resource certificate synthesis | `87243cced10ab6ec2daa0e1588b54f789f712d21` | `r191_resource_certificate_manuscript/` |
| R195 primary-literature stress test | `c00373331f30fb88d03bc0786dcfe5f6a4e81a6d` | `r195_primary_literature_stress_test/` |
| R200 law–address milestone | `578dac7a2b57246967544f78846271db0684f7e0` | `r200_law_address_milestone/` |
| R201 `persistent` noisy amortization monograph | `6101389dd599840d71d4200e833f35579a632027` | `r201_noisy_amortization_persistent/` (`NOISY_AMORTIZATION_FRONTIER.md`, `audit.py`, `NoisyAmortizationCore.lean` — 162 theorems, 0 `sorry`) |
| R301 read error exponents | `ab0fdccd80e59433bdc9b018d248be7b067f263b` | `r301_read_error_exponents/` (`Finite.lean`) |
| R302 destructive archive frontier | `4245d996d96d82a70faff6c6483475fa8f994fbe` | `r302_destructive_archive_frontier/` (`Finite.lean`) |
| R303 coupled destructive frontier | `c8ca8d105651fff7da37dbf5b199cca4ce321480` | `r303_coupled_destructive_frontier/` (`CoupledDestructiveCore.lean` — 6 theorems, 0 `sorry`) |
| Unified R1–R303 + R201-Persistent merge | `882c3a5fa161b5ad8a3f8046f8592fd9bf69a93e` | Conflict-free unification of all 41 zero-`sorry` Lean 4 files and audits |

### Cloud GitHub Actions Verification (Zero Local Lean CPU Burn)

All 41 Lean 4 files in `research/lv5-open-dec17/` depend **only** on Lean core (`import Std`, `import Lean`, `Std.Tactic.BVDecide`, and sibling local modules `SafeTree`/`XorBasis`) with **zero Mathlib dependency** and **zero `sorry`**. Cloud verification is automated by [`.github/workflows/lv5-dec18-lean-and-audit.yml`](../../.github/workflows/lv5-dec18-lean-and-audit.yml) (see the [Actions workflow page](https://github.com/20171806011/EM-FloatFormer/actions/workflows/lv5-dec18-lean-and-audit.yml)):
1. Zero occurrences of `sorry` or `admit` across all 41 `.lean` files under `research/lv5-open-dec17/`;
2. Full Lean 4 kernel type-checking of `NoisyAmortizationCore.lean` (162 theorems, Lean 4.36.0), `CoupledDestructiveCore.lean` (6 theorems) + 24 `r279..r302/Finite.lean` (Lean 4.37.0), and 15 R1–R47 core Lean files (Lean 4.19.0);
3. Exact byte-for-byte Python 3.12 stdlib replay of `r201_noisy_amortization_persistent/audit.py --check`, `r191`, `r195`, `r200`, `r230`, `r301`, `r302`, `r303`, and SHA-256 verification of `papers/lv5-dec18/SHA256SUMS.txt`.

### Strict Scope and Non-Claims

Every theorem, fraction, and audit in these papers applies strictly to its explicitly declared finite or asymptotic mathematical interface. Classical theorems are explicitly attributed to their primary authors; Lean 4 proofs verify discrete structural, combinatorial, algebraic, and integer-arithmetic cores rather than continuous entropy or asymptotic limits. **No** physical RF waveform experiment, hardware energy measurement, or native Qwen/LLM empirical evaluation is claimed.

File integrity digests are recorded in [`SHA256SUMS.txt`](SHA256SUMS.txt).
