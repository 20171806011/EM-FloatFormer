# 复核路径与证明边界

Python 3.10 以上，标准库。源码不下载模型、样本或依赖。先在本目录执行：

~~~sh
python3 -B verify.py --cpu
~~~

全量检查需已编译的 Mathlib 和 Lean 4.36.0（Linux，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）。`M2_TOOLS` 下放 `lean-4.36.0-linux/bin`、`mathlib4/.lake/build/lib/lean` 以及该项目 `.lake/packages` 的相应构建。`mathlib4/lake-manifest.json` 的 SHA-256 是 `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`；直接导入源码摘要见 [imports.sha256](records/imports.sha256)。源文件与锁文件哈希不等价于验证每一项预编译依赖的二进制。

~~~sh
M2_TOOLS=/path/to/tools python3 -B verify.py
~~~

验证器在独立临时目录仅复制 `Selector.lean`，置 `LEAN_NUM_THREADS=1`，将当前临时目录、依赖构建路径、Mathlib 构建路径依次加入 `LEAN_PATH`。实际内核命令：

~~~sh
lean -j1 -t0 -DwarningAsError=true -o Selector.olean Selector.lean
leanchecker -v Selector
~~~

一份成功内核运行的原始输出：[22 个定理与 1 个定义的逐项公理集](records/axioms.txt)、[检查器回放](records/checker.txt)。仅标准公理 `propext`、`Quot.sound`、`Classical.choice` 的子集，部分项不需要公理。**只重编和回放本模块**，导入库复用；不将原先固定序包说成本轮重建。CPU 选项只比对记录，不启动 Lean。

## 实际覆盖

| 模块中的声明 | 证明了什么 | 输入条件 / 仍需书面论证 |
|:---|:---|:---|
| `same_inventory`、`pivotPerm` | 给定合法零后续读集确定相同已读集合；给定翻转不改选址，构造可逆配对 | 控制器时序为何满足这两项；首次降秩的非零对偶形式和标记持续 |
| `paired_fee` 至 `latch_barrier` | 对有限全集、翻转配对和每槽容积二分假设，证明加权总界、严格整数位界，以及物理槽不带拍号时的下界 | 将单个物理协议化成瓶颈拍、槽映射、`UnitCap`，包括任意动态分支与商空间的计数 |
| `pack_inj`、`pack_select` | 两组有限编号合成一组，阈值恢复标签 | 具体三元组字典、寄存器编解码的物理解释 |
| `fullTag_inj`、`fullTag_cap` | 在行特征可注入时，翻转支撑记录与配对结果可恢复全部校准和包，推出终端下界 | 实际行特征 $uG$ 可注入，支撑可读出该行 |
| `anchor_exact` 至 `live_lower` | 固定后验行矩阵的归零掩码标签转移、像集闭合和输出反演，任意编码的像集基数下界 | 按矩阵子列秩求出像集精确基数；同一寄存器的跨拍复用 |
| `fixed_fork`、`profiles`、`raw_receipt`、`two_routes` | 给出几何分叉和降秩拍表后的 20 拍整数上限、原始包附加位数及反向阈值 | 具体列的几何与分支条件化减半；并非遍历每个可能的控制器 |

## 两种独立的整数检查

[exact.py](exact.py) 输出完整 [exact.json](records/exact.json)，逐字节核验。

1. 主例直接枚举 651 个四维子空间和关键空间内 15 个超平面；另独立按所有已见锚点子集、已读配对包位数 $j$ 做最小峰值递推，262,144 个切口、2,293,760 条前驱边，包含配对包位与锚点的全部穿插。每步在所有合法最后一位中选最小先前峰，再与本地名字数取大。配对位按数目合并，只因固定序成本对它们的编号对称。各拍原始计数表的列是 $t,q_\text{甲},W_\text{甲},q_\text{乙},W_\text{乙},W_\text{双序}$。主例**没有**逐项枚举 $2^{37}$ 个历史或所有自适应控制器。
2. 更小的 $d=3,r=2,m=1$ 例上直接逐世界按混合源似然校验：64 个 $(U,Y)$、2,048 个正质量事件、2,048 个后验检查、翻转与归零各 8,192 次，并核对可复用转移和单次二元选择。另一个既依赖校准又依赖已读内容的选择规则生成 6 种读序；逐项验证 32/64 重标和翻转配对。小实例不是 25 对 24 位差的来源。

文字证明、独立整数检查、条件化 Lean 定理三者有意分列。没有将整套概率模型、几何、硬件实现或全部端到端定理标成已形式化。
