# 复核说明

## 运行

在解包后的 `causal-coin-blind` 内执行，保持源文件与 `records/` 不变。CPU 检验只用 Python 3.10 以上标准库。完整核验使用已经存在的 Lean 4.36.0、leanchecker 与编译好的 mathlib，不会安装、下载或联网。

```bash
bash verify.sh --cpu
bash verify.sh --lean
bash verify.sh
python3 -B trace.py 5 11101 11110 11010 11100
```

前两条可单独运行，第三条包含前两项。最后一条逐步输出四个控制器的标签和报告。`truth` 是独立参照列，不参与写入。`pack` 是最少逐切口名字，`cover` 是小误差区间的最优宽度构造，`mean` 是固定三状态程序。这里 `cover` 按主问题的宽度运行，在 $T=5$ 也能满足更紧容差 $3/56$。

[入口脚本](verify.sh) 默认读取 `../m2-tools/lean-4.36.0-linux/bin` 和 `../m2-tools/mathlib4`。不同位置可用以下命令。

```bash
M2_TOOLS=/path/to/m2-tools bash verify.sh
```

也可将 `lean` 和 `leanchecker` 放入 `PATH`，把 `MATHLIB_ROOT` 指向含 `.lake/build/lib/lean` 和 `.lake/packages` 的 mathlib 目录。若上述 mathlib 路径都不存在，可自行预置 `LEAN_PATH`。[核验程序](verify.py) 先检查冻结文件的固定 SHA-256 和 [SHA256SUMS](SHA256SUMS)，再按指定模式复跑。运行不依赖本包内旧的编译产物。需要一个可写临时目录，不要求写本包目录。

## Lean 证据和信任范围

所有自有模块从 [CoinAll.lean](CoinAll.lean) 的依赖图按序重建。对每个模块 `M`，在新的临时工作目录运行

```bash
lean -j2 --trust=0 -DwarningAsError=true -o M.olean M.lean
leanchecker -v M
```

最后另运行 `leanchecker --fresh -v CoinAll`。每条命令有退出码，所有具名定理都有 `#print axioms`。脚本检查源文件清单、每个具名定理和公理输出逐项一致、无漏编模块。输出与[原始记录](records/lean.txt)逐字节比较。单独 `bash verify.sh --emit-lean` 可以重新输出原始日志供审计，这一开发选项不比较已有记录。

| Lean 报告的依赖集合 | 源码具名定理数 |
|---|---:|
| 无公理 | 1 |
| `propext` | 5 |
| `propext`、`Quot.sound` | 12 |
| 上两项及 `Classical.choice` | 293 |

合计 51 个本包模块、311 个具名定理，包含递推辅助引理与聚合声明。没有 `sorry`、`admit`、自设 `axiom`、`unsafe` 或 `native_decide`。这项工作使用随 Lean 发布的内核和回放工具，复用基础库与 mathlib。数学证据来自定理类型与完整证明，模块数只用于核对覆盖。Lean 日志 SHA-256 为 `3ed6f1b4bc6068f8ed773c268bce4d3ea24034843827d1156d34d5e4b24d8283`。

核验配置为 Linux x86_64、Python 3.12.16、Lean 4.36.0 发布版，提交号 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。现有 mathlib 源归档顶层目录标记 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。以下是本次实际二进制与本机依赖文件的 SHA-256，供版本差异排查。

```text
db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00  lean-4.36.0-linux/bin/lean
2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798  lean-4.36.0-linux/bin/leanchecker
11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5  mathlib4/lake-manifest.json
0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f  mathlib.tar.gz
```

## CPU 精确检验

所有概率、风险、排序和比较用整数或 `fractions.Fraction`。无浮点容差、随机抽样或优化器。`upper_ppm` 仅把记录中部分很长的有理数向上取整显示为百万分数，`learning.py` 中的 `upper_ppb` 类似地用十亿分数，判定在取整前使用整数。不得用 `python -O` 关闭断言。

| 程序与原始输出 | 复核内容 |
|---|---|
| [constructions.py](constructions.py) · [输出](records/constructions.json) | 执行写入表。对 $T=0,\ldots,40$ 检查 1,221,759 个块像，对 $T\le22$ 检查 1,558,480 个非空块的全部二段拆分实例。对 $T\le72$ 的有效构造域检查 132,908 个可达正面数与标签对。三态逐期风险核至 160，稀有条件例核至 64 |
| [oracle.py](oracle.py) · [输出](records/oracle.json) | 不导入上述构造。由每个单词的生成概率比计算条件值。对 $T=0,\ldots,8$ 全宽度求精确逐历史价格，检查重读最小数、直接后续比较、末次同报的碰撞下界。全试两状态三步写入。两模型分别对 $0,\ldots,5$ 的全部过去与未来块长组合做有理数消元 |
| [symmetry.py](symmetry.py) · [输出](records/symmetry.json) | 独立生成整数二项分布。14,760 个基向量差分恒等式，四位多项式，单侧饱和读者、模数及窗口构造，碰撞强制相等后的最大报告均值差。按实际碰撞图直接分组，含 192 对碰撞的多切口选择检验，时刻最高 4,240。另对阈值构造测到 10,000 |
| [learning.py](learning.py) · [输出](records/learning.json) | 有界停止的精确子树最优值核至 101 位，枚举长度 8 至 12 的全部二元块，按两侧硬币分别用整数矩阵乘方，阶段边界核至 177,157 位 |
| [audit.py](audit.py) · [输出](records/audit.txt) | 不导入以上数值程序。核对原始结果，另做保留全部可达计数集合的正向搜索、直接单词三态损失、13 位完整停止树、101 位端点条件律、2,047 个 Markov 历史的平稳性与准确预测 |
| [trace.py](trace.py) · [输出](records/trace.txt) | 调用构造程序，展示两组相同后验而不同报告的具体轨迹，另有[跨两块的读写](records/blocks.txt) |

核验脚本先将前四份新输出分别与归档逐字节比较，再调用读取这些归档的 `audit.py`。它们是同一研究过程编写的算法交叉检验，未声称已有第三方复核。

### 有限时域的第二条逐历史求解路线

为避免把公式重新写一遍当作独立检验，[oracle.py](oracle.py) 从允许的状态集合出发。固定切口，每个可达标签记录所有抵达它的正面数集合 $S_i$。

1. 目标随正面数单调。把每个 $S_i$ 扩成其最小整数区间不会改变所需的目标直径。旧表读一位 $b$ 后把 $S_i+b$ 送进某 $S_j$，取区间包后仍有同样的包含关系。
2. 若一个区间被另一个包含，可移除较小者，把所有指向它的上一步转移重定向到较大者。较大者已有两条合法后继。逐层保留极大区间不增加价格和宽度。反向地，任意从起点覆盖开始、逐位都可送到单一后继区间的覆盖链，可任选这样的后继，在每格读出两端预测中点。归纳保证实际正面数一直落在所用格内。
3. 每层枚举极大区间组成的覆盖，按左端点递增排列，右端点亦严格递增，相邻格不能漏掉正面数。一个格的价格是端点目标半差。一层价格为最贵格的价格。通过位掩码核验全部格的两个后继包容条件，再逐层取最小可能的未来峰值。$T=8$ 的末层共 4,862 个这样的覆盖。
4. 独立的 `audit.py` 另以精确集合代替区间包，可保留不连续、重复、相互包含的标签，只消除名字重排。宽度 1、2 核到 $T=8$，宽度 3 核到 $T=6$，宽度 4 核到 $T=4$，在交集上完全相同。两条路线都允许相同正面数抵达不同状态。

这个验证算法随层宽和时域快速增长，未用作一般定理的证明。对附加的末次对称条件，另由一对碰撞生成强制相等图，对每个连通分量求端点目标半差，再对所有碰撞位置取最小下界，与单侧饱和构造直接核对。
