# 核验范围与离线命令

目标是 [固定三切口原包](https://github.com/20171806011/EM-FloatFormer/tree/40cd7abaaf9f60e4455bf6a8d72e4e24dd0c2aba/research/causal-three-ebq) 的 RISK.md 第 4 节私币区间，仅难设备 (2,2,2)。父清单 SHA-256：027b6a137da7e510e4dea23bd4d238f25b6f002ab8f7a20506943c0b8f332b6e。本附录自带支持表和计算，**无需父目录或网络**；不重写父包。原协议的参照、公共最优值和物理条件矩使用原定理。

## 复跑

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py --cpu
M2_TOOLS=/path/to/m2-tools python3 -B verify.py
~~~

Python 3.10+ 标准库，最后一条还需工具目录下的 lean-4.36.0-linux/bin 和已构建 mathlib4（含依赖）。版本提交 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9，Mathlib 的 lake-manifest.json SHA-256 为 11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5。验证入口检查包内文件集合、[六个直接导入源文件](records/imports.sha256) 和版本，在临时目录只重编本轮模块，不重建或重新认证依赖。核心命令如下：

~~~sh
python3 -B -I -S exact.py
LEAN_NUM_THREADS=1 lean -j1 -t0 -DwarningAsError=true -o PrivateEBQ.olean PrivateEBQ.lean
leanchecker -v PrivateEBQ
~~~

[精确 CPU 记录](records/exact.json)、[逐条公理](records/axioms.txt) 和 [checker 输出](records/checker.txt) 均须逐字节匹配。CPU 路径不声称在本次重跑内核。完整路径会比对新生成的内核记录。

## 分层证据

* [exact.py](exact.py)：在 $\mathbb Q(\sqrt5)$ 用有理对表示 $a+bx$，$x^2=1-x$。比较符号时判断 $2a-b+b\sqrt5$，异号项才平方比较。原支持表直接算可用质量。合并 01、02 时各 4 顶点，0 独占但两导频同名的 2 个定点，合并 12 的两段各 4 顶点；共 18 个，180 次单名、234 次同轴、216 次异轴核查。低段 13 个同轴最大和（双倍口径）另在输出中列出。连续域靠仿射插值和下列 Lean 代数，不从网格拟合外推。
* 同一脚本还从原始 $X,Y,U,b,t$ 及两个相互独立的偏置币直接计算构造，共 6 个固定历史与题、每个 128 个原子。原子物理权为 $(3\text{ 或 }1)(4+t(3I(h,U,a)-I(h,-U,a))X)/256$，再乘两币各自的概率。使用的都是 X 轴探头。检查总质量、可用率、次读严格正、逐题超额，未从缩放后账本倒推结果。
* [PrivateEBQ.lean](PrivateEBQ.lean) 实际内核重放 23 条新定理。1–7：根式、配方含空名端点、单分开与异轴上界以及合并的信号界。8–12：四种写入模式、正负方向、双轴和单轴、任意实数对的逐槽账单及 **realized**；给定总质量、可用质量和同轴/单名上界，直接推出任意两个写入和解码的费用下界。13–19：共同首名的支持冲突及任意随机双路混合，12 合并的原表到仿射表达式，两段所有实数概率 $z,w$ 的逐探头与同轴上界、同一先验存在。20：**same_prior** 由每张表同一权重下界和每历史平均上界推出最坏下界。21–23：收缩读出、平衡率、与旧区间两端严格比较。公理均只在 propext、Classical.choice、Quot.sound 中。
* **书面衔接，不是端到端机器定理**：从原协议到条件风险、连续私币的均值替换及有限预抽表，保持逐历史两题均值的首名确定化，分组与中名重编号，先验表界到槽质量并代入费用、独立性到共同权重的使用、上界策略实现、有限公平位逼近。CPU 原子枚举与 Lean 定理是两条互补证据。没有宣称求解更一般的随机核优化。

开发时自定义枚举类型推导和分支化简曾出现编译失败，未使用失败输出作为回执。现在枚举由直接分支判定，未加入额外公理，也未关闭警告。
