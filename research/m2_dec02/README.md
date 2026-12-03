# M2 临界射线上的连续查询与最优记忆

对任意可测单读协议，**缓存斜率 1** 的充分门槛现为 $\kappa D_\delta\ge1.621026597$；更强的 **$N_*(r)=\Theta(r^{-2})$** 的充分门槛为 $\kappa D_\delta\ge1.846213033$。改进前分别为 $1.62130$ 和 $1.933$。结论适用于仿射、曲线目标及两种 $V$ 先验。前一数值来自逆重叠权的精细积分包围，后一数值使用两个不同的风险权重和一次共同选色。[全局证明](PROOF.md) · [变分公式及严格证书](VARIATION.md)

这里 $r=\sqrt\varepsilon$ 是目标均方根误差，$\sigma=\kappa r$ 是单次高斯读数的噪声标准差。$D_0=1$，$D_1=\sqrt{19/3}$。编码器先存一份消息，查询揭晓后才选择动作和读出。斜率指最优位数除以 $\log_2(1/\varepsilon)$ 的极限。表中的区间分别给出下极限的下界和上极限的上界。

| 固定 $\kappa D_\delta$，连续查询 | 曲线 $\delta=1$ | 仿射 $\delta=0$ | 消息数精度或来源 |
| --- | --- | --- | --- |
| $<1$ | $3/4$ | $1/2$ | 既有匹配结果 |
| $=1$ | $[3/4,6/7]$ | $[1/2,2/3]$ | 一般协议的临界等号仍开放 |
| $(1,1.621026597)$ | $[3/4,1]$ | $[1/2,1]$ | 动作集中的协议还满足下文的额外下界 |
| $[1.621026597,1.846213033)$ | **1** | **1** | $c\,r^{-2}/(1+\log(1/r))^B\le N_*\le C r^{-2}$ |
| $\ge1.846213033$ | **1** | **1** | $c\,r^{-2}\le N_*\le C r^{-2}$ |

表列出取整后便于使用的充分门槛。两个有理积分证书均有严格余量，因此包含所列左端点。上两条新下界的 $c,C,B,r_0$ 可分别在对应的整个高噪声半射线上统一选取。理由是低噪声读者可以另加独立高斯噪声来模拟高噪声读者。临界等号处，曲线 $6/7$ 和仿射 $2/3$ 的已有匹配下界依赖额外的端点读出限制。[适用条件与旧结果](../m2_stein_closure/README.md)

若两端风险均接近常密度，逆重叠权在文中定义的单一标量加权方差松弛里最优。若只有一端风险接近常密度，对另一端保留筛选的三角权，以不等权高斯重叠控制两者。此时远碰撞的尺度必须同时出现在两个状态的坏层表中。对所有状态使用同一套随机层颜色，至少保留 $3^{-B}$ 比例的质量，从而消去该门槛上的对数损失。变分最优性的范围限于相应的测试族。[多尺度能量](FLATNESS.md) · [加权与共同选色](VARIATION.md)

**临界点及过渡区的动作分散性。** 若以至少固定正概率，某个宽 $O(r^a)$ 的动作区间容纳固定正比例的均匀查询，$0\le a\le1$，则任意读出的归一化位数下极限至少为 $(1+a)/2$。因此达到已知临界上界的协议，如要在正比例的状态上集中正比例的查询，区间宽度在曲线及仿射模型中必须分别至少是 $\Omega(r^{5/7})$ 和 $\Omega(r^{1/3})$。证明给出含 $\kappa$、集中概率、查询间隔及先验密度上界的显式有限分辨率不等式。[完整推导](DISPERSION.md)

## 远端证据核对

2026-12-02 UTC，先用原仓库 HTTPS 远端执行下面的读取命令。首次读取共取得 79 个分支头、3 个 PR 头、1 个标签。22:43 UTC 推送前再次 fetch，分支头增至 83 个，新增的四个提交分别只改动 M6、M7、M8、M9 材料。3 个 PR 头均与 P6 分支头重合。又检查了全部分支可达历史中的研究文件路径、提交主题和相关论文。以下是影响本题结论的版本。

| 远端证据 | 已有结论 |
| --- | --- |
| [cf5cc23 的精确边界](https://github.com/20171806011/EM-FloatFormer/tree/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier) | 无对数网格改进针对 M3 的另一噪声尺度。M2 已有临界等号处的上界，以及子临界匹配。 |
| [9a38f46 的临界带及受限读出](https://github.com/20171806011/EM-FloatFormer/tree/9a38f46b3780847b35eae28e5edb62718181ed03/research/m2_m3_sharp_closure) | 临界带 $N\le C(n_\delta+e/r^2)$，$e=(\kappa D_\delta)^2-1$；受限端点读出有匹配下界。旧的一般协议充分门槛为 4.09。 |
| [固定起点 a5de408](https://github.com/20171806011/EM-FloatFormer/tree/a5de4085c5e3e9613225421c58bed5d60c198231/research/m2_stein_closure) | 2.289981080 的任意可测协议 $\Theta$ 下界。稀疏有限题库的模余数反例也已存在。本轮沿用其高斯二点风险、三角筛选及一次粗三次矩界。 |
| [主分支新增预印本 0b977be](https://github.com/20171806011/EM-FloatFormer/tree/0b977be114b9a0c3be791788ff930c436d065798/papers/finite_continuum_memory) | 仿射等距题库在固定 $\kappa>2.289981080$ 时，对所有整数 $P\ge1$ 一致有 $N=\Theta_\kappa(\min(P/r,r^{-2}))$。附录已给出旧门槛舍入前的有理精度。 |
| [主分支索引 26174d0](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md) | 用于定位原题、固定问题的范围。固定起点与主分支各有独立材料。 |

~~~sh
git fetch origin '+refs/heads/*:refs/remotes/origin/*'
git ls-remote --heads origin
git ls-remote origin 'refs/pull/*/head' 'refs/tags/*'
git log --all --oneline -- research/m2_stein_closure research/m2_m3_sharp_closure research/m2_m3_exact_frontier papers/finite_continuum_memory
~~~

## 复核入口

GitHub Actions 在 Ubuntu 24.04 上使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。编译（`-DwarningAsError=true`）与逐模块 `leanchecker -v` 重放均为串行。下面是该工作流中使用的复核入口，Python 仅需标准库。

~~~sh
python3 -B verify_all.py --log LEAN_CHECK.txt
~~~

全量云端核验已于 [GitHub Actions Run 47018405234](https://github.com/20171806011/EM-FloatFormer/actions/runs/47018405234)（提交 `c2d0fc8`）100% 通过：串行编译、公理审计（仅限标准公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry`/自定义公理）并 `leanchecker -v` 重放全部 **36 个跟踪模块与 34 个生成模块（共 70 个模块、483 条定理）**，其中包括内层 3,072 步梯形递推到真实高斯重叠 $H$ 的连接（`InnerReduction`/`InnerNode`）、历史壳/三角实积分定理（`HistoricalClosure`、`InnerDataZZHistorical.historical_shell_integral` / `historical_tent_integral`）、新壳 1,025 节点实积分严格余量定理（`CertifiedShell`/`AuditedShell`、`InnerDataZZRay.actual_integral` / `actual_strict_margin`）、非对称单格实解释（`HybridCell`）及连续源组合下界（`AssemblyM2`）。

各项 Lean 定理的输入、连续模型的书面环节及整数积分的核验边界详见覆盖表。[核验范围](COVERAGE.md) · [逐模块运行记录](LEAN_CHECK.txt) · [工作流](../../.github/workflows/dec03-m2-lean-ci.yml)
