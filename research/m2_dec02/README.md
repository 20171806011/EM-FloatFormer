# M2 临界射线上的连续查询与最优记忆

一般可测协议的**缓存斜率 1** 已有充分门槛 $\kappa D_\delta\ge 2.289981080$。本轮书面证明把这个门槛降至 **1.62130**。如果要求更强的消息数匹配 $N_*=\Theta(r^{-2})$，本轮证明的充分门槛为 **1.933**。这同时适用于仿射目标、曲线目标及原题两种 $V$ 先验。直接量化给出共同上界。[全局证明](PROOF.md) · [逆重叠加权的局部证明](SHELL.md)

这里 $r=\sqrt\varepsilon$ 是目标均方根误差，$\sigma=\kappa r$ 是单次高斯读数的噪声标准差。$D_0=1$，$D_1=\sqrt{19/3}$。编码器先存一份消息，查询揭晓后才选择动作和读出。斜率指最优位数除以 $\log_2(1/\varepsilon)$ 的极限。表中的区间分别给出下极限的下界和上极限的上界。

| 固定 $\kappa D_\delta$，连续查询 | 曲线 $\delta=1$ | 仿射 $\delta=0$ | 消息数精度或来源 |
| --- | --- | --- | --- |
| $<1$ | $3/4$ | $1/2$ | 既有匹配结果 |
| $=1$ | $[3/4,6/7]$ | $[1/2,2/3]$ | 一般协议的临界等号仍开放 |
| $(1,1.62130)$ | $[3/4,1]$ | $[1/2,1]$ | 未确定相变位置及中间斜率 |
| $[1.62130,1.933)$ | **1** | **1** | $c\,r^{-2}/(1+\log(1/r))^B\le N_*\le C r^{-2}$ |
| $\ge1.933$ | **1** | **1** | $c\,r^{-2}\le N_*\le C r^{-2}$ |

表列出取整后便于使用的充分门槛。两个有理积分证书均有严格余量，因此包含所列左端点。上两条新下界的 $c,C,B,r_0$ 可分别在对应的整个高噪声半射线上统一选取。理由是低噪声读者可以另加独立高斯噪声来模拟高噪声读者。临界等号处，曲线 $6/7$ 和仿射 $2/3$ 的已有匹配下界依赖额外的端点读出限制。[适用条件与旧结果](../m2_stein_closure/README.md)

**为什么多看几个尺度能改进门槛。** 两个相距较远的源状态若共用一条消息，且在某个主查询上产生接近的传感器均值，那么其他查询的均方风险限制了它们能有多远。旧证明允许每次碰撞的动作分布都有最不利的形状。新证明用有限尺度上的凸函数能量估算，在保留下来的中心，只有有限个尺度可能显著偏离常密度。按这些例外尺度给点分组后，其余尺度的碰撞可以按接近常密度的分布计算。若还同时跟踪每个状态的风险分布，允许的碰撞范围进一步缩小，但例外尺度的编号会随状态变化，这给计数带来了对数幂因子。[能量估计](FLATNESS.md) · [两种计数的区别](PROOF.md#5-将例外尺度转换为消息成本)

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

在本目录运行以下命令。Lean 版本固定为 4.36.0，仅导入随发行版提供的 Std。两个 Python 脚本只用标准库，复用固定起点的向外舍入高斯重叠积分。积分网格用于有理包围，结论覆盖连续查询和连续源。

~~~sh
./verify_lean.sh
python -B flat_certificate.py
python -B shell_certificate.py
~~~

本地完成 7 个 Lean 模块的编译和逐模块内核重放，共 62 条定理的完整公理输出已保存。全局概率模型、连续积分与源测度计数的拼接尚未端到端形式化。覆盖表区分内核定理、整数证书和书面环节。[覆盖映射](COVERAGE.md) · [Lean 全部输出](LEAN_CHECK.txt) · [1.933 证书输出](FLAT_CHECK.txt) · [1.62130 证书输出](SHELL_CHECK.txt)
