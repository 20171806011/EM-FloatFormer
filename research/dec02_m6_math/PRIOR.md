# M6 远端证据核对

本轮从 `main` 的 `26174d029899674a6e0844bcbc3f8ab0b060073e` 另建工作树。2026-12-02 UTC 先执行下列 fetch，再按分支、文件及定理入口核对。快照中共有 79 个 heads，目标分支当时不存在。[远端 heads 快照](evidence/heads-before.tsv) · [总索引 M6](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md#L66)

```bash
git fetch --no-tags origin '+refs/heads/*:refs/remotes/origin/*'
git ls-remote --heads origin | LC_ALL=C sort -k2
```

提交前第二次 fetch 得到 82 个 heads；与快照相比只新增 M7、M8、M9 三条同时开展的研究线，M6 相关旧分支和 main 的 SHA 均相同。新分支的提交目录分别涉及主动窗口选择、状态寿命、反馈迁移。[M7](https://github.com/20171806011/EM-FloatFormer/commit/0e42dfb208d572ac2867ffe05b7ccb932d45dd43) · [M8](https://github.com/20171806011/EM-FloatFormer/commit/47f8d715bb05776da5f959a8ab95f12647b70735) · [M9](https://github.com/20171806011/EM-FloatFormer/commit/c945b0f2dcf2597abccf47e4ab7f4f23dd7c3104)

| 已有证据 | 本轮沿用的口径 |
|---|---|
| [固定缓存的多项式读出](https://github.com/20171806011/EM-FloatFormer/blob/26ad918a6271e9748bd0c623c00ce19a00f9e77a/research/polynomial_address_degree/README.md) · [任意编码的阶数界](https://github.com/20171806011/EM-FloatFormer/blob/802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996/research/joint_cache_degree/README.md) | 后一分支允许任意可测的 $N$ 消息编码、按消息和题目选动作，以及整个高斯轴上的原始多项式。两端点必有 $N\varepsilon[1+\log(1/\varepsilon)+\sqrt d]\ge c$。三题构造在 $7/8\le\beta\le1$ 达到首项指数 $\gamma=2(1-\beta)$，其中 $\beta$ 按 $\log_2(1/\varepsilon)$ 计持久位，$\gamma$ 为多项式阶数的幂指数。端点已是 $1/4$。Fourier 到总体风险为书面证明。 |
| [有限精度读出的物理接口](https://github.com/20171806011/EM-FloatFormer/blob/468a5379bf9cf2fbaa841360d5e42398ec82e0d2/research/finite_precision_probes/MACHINE.md) | 在指定 Chebyshev 基中每系数 $O(\log(1/\varepsilon))$ 位，生成系数表占 $O(d\log(1/\varepsilon))$ 临时位。区间外置零的实现另付尾部风险。其已执行实例 $r=2^{-14}$ 用 44 位系数、128 位寄存器、256 位乘积。 |
| [固定 Stage 8 报告](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/REPORT.md) · [理论 §1](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M6_M7_T11_HOST_FRONTIER.md) · [Lean 入口](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/lean4/Stage8Math/M6M7HostFrontier.lean#L1336) | 在一致有界的读斜率下，M6.1 给出 $Nr^2\sqrt{S+1}\ge c$，$S$ 是高斯平滑后**二阶导的符号变化数**。M6.2 给出不限制数字读出的端点对数修正。M6.3–4 分析浅层宽度、深层二进制读出、连续区间 ADC 和活寄存器。旧 Lean 入口包括指数零点、Rolle 操作及 `deep_relu_binary_mod_exact/bounded`。完整连续风险前沿以及机器运行账目沿用书面结果。 |
| [比固定报告晚的 Stage 8A 摘要](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/REPORT.md) · [实际运行入口](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/run_8a3_m6_m7.py#L1171) · [原始 JSON](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8a/results/results_8a3.json#L1438) | 在 $\varepsilon=10^{-8}$ 的 64 状态例，深层 14 个 ReLU；同一网格的浅层计数是 **126**。摘要所用的 **254** 是另一栏的 128 状态审计口径。1,024 状态的对照为 22 与 2,046。只读核对既有数字，计数单位都是标量 ReLU。 |
| [较新的标量查询 ReLU 深宽界](https://github.com/20171806011/EM-FloatFormer/blob/eee724f421fdd0b3e692f554a1f27aae96c8b98e/research/prefix_routing_dynamics/HEAD_DEPTH.md) · [Stage 10 持久位预算](https://github.com/20171806011/EM-FloatFormer/blob/a2f665f2eed0fc1735e5d210b6b3b1c7583613f8/research/observation_to_operator/BIT_BUDGET.md) | 无损标量查询中的奇偶性已有 ReLU 深宽下界；支持集和字母表的持久位计数也有独立推导。这两种模型的成本单位都不同于比较时钟的活控制状态。 |

二分与斜坡扫描混用是已有 ADC 设计。这里新增的是给定明确状态机后对**所有**合法读出的最坏情形最优性、同一缓存服务迟到问题的位预算，以及到 M6 既有高斯模型的条件推论。新颖性比较限于已核对的仓库证据。[既有 SAR / 单斜坡混合设计](https://patents.google.com/patent/EP3496275A1/en)
