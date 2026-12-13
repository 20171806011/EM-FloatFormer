# C 续证｜容差最短失配的任意阶紧界

**本包新增了什么？** 上一包证明了“显式列表给出上界”和三态取等。本包对任意整数 **1 ≤ m < N**，把真实投影计数、所有输入词的下界和达到等号的词接在同一套 Lean 定义上。没有用 Python 样本或数值穷举代替一般证明。

## 核验声明

两路从同投影状态开始，喂入同一输入词。若当步自然数标量输出绝对差严格大于固定容差，或新投影不再相同，即发生失配。计入失配当步。令 B = C(N−m+1, 2)。

1. **任意机器的上界。** `all_machines_upper`：对具有 N 个状态、投影恰有 m 个非空值的任意确定性机器和任意自然数容差，若某状态对会失配，就存在长度 ≤ B 的失配词。Lean 按投影真实枚举各纤维，`group_total` 证明每个状态只计一次，总长度恰为 N，然后应用上一包的 `Machine.fibre_bound`。
2. **某台机器的下界。** `lower` 和 `padded_attained`：对每组参数，构造一台具体机器和一个同投影初态对，**所有**能让这对状态失配的词长度均 ≥ B。不是只沿选定轨道验证。
3. **存在取等词。** `directed_witness`、`exact_rank` 及 `extremal` 证明对应长度的词确实存在。`tight_family` 将这三个约束放在同一台 `Machine (Fin N) Act (Fin m)` 上：投影满射、每一可失败对有 ≤ B 的词、指定对的最短词恰为 B。该构造只用两个输入符号和容差 1。

## 证明中的关键简化

令 n=N−m+1。在大纤维内，a 循环前进一步、输出恒为 1；b 把末态 n−1 送到 0，其余固定，按旧态 0、末态、其他分别输出 0、2、1。其余 m−1 个状态各自形成单例纤维并自环。初态可以任选，不要求从一个共同初态到达所有状态。

对不同端点 x,y，令 d(x,y) 为从 x 正向到 y 的圆周距离，定义

> p(x,y) = n·d(x,y) − x，　r(x,y) = min{p(x,y), p(y,x)}。

`directed_step`、`rank_step` 证明任一符号至多使势下降 1；`reject_rank` 证明失配当步之前 r 必为 1。所以每个能触发失配的词至少长 r。定义在相同端点时把 d 延拓为 n，仅用于无条件的一步不等式；不声称相同端点会失配。

反向先选择势较小的方向。第一个端点未到末态就用 a，否则用 b。`greedy` 证明要么最后一步 b 失配且定向势为 1，要么**这步不失配、后继仍不同且定向势恰降 1**。强归纳给出取等词；`proper_prefix_safe` 排除等长词的严格前缀先行失配。对 {0,⌊n/2⌋}，`far_rank` 分奇偶证明 r = C(n,2)。整个论证不依赖“轨道枚举所有状态对不重不漏”。

`stretch_reject`、`stretch_words` 还证明：对任意自然数输出的机器，全部输出乘 3、容差从 1 改为 4 后，任一词的判定不变，且逐步差值不触及 4。因而取等不依赖阈值边界。

**范围**：这是有限确定性机、逐步对齐、自然数标量绝对差的最坏界，不是相对向量误差、累计误差或只看最终答案。B 是某条最短见证的长度界，不是穷尽一切输入所需的总工作量。没有给实际宿主指定状态数、证明任何模型通过验收，或形式化其他状态空间的推广。

## 独立复核

Linux 上安装与 [lean-toolchain](lean-toolchain) 相同的 Lean 4.36.0（Git 提交 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9），在本目录运行：

```bash
bash verify.sh --fresh
```

若不在 PATH，设置 `LEAN_BIN_DIR=/path/to/lean-4.36.0-linux/bin`。可选 `--quick` 仅相对已加载导入重放各模块；默认 `--fresh` 用官方 leanchecker 从空环境重放最终模块及导入。这是单独进程的同一 Lean 内核，不是另一种证明器。需要 bash、coreutils、awk、grep、cmp、taskset、prlimit，不访问网络，不用 Mathlib。

- [ForkCert.lean](ForkCert.lean) 是前包原样复制的 24 条定理，SHA256 f219a35a26d4c259fe4b97767e100d9594c1edf9f07a6c5aed4cebe99ac316fb。
- [ForkRank.lean](ForkRank.lean) 是新 30 条命名定理（含辅助引理），不是 54 条新结果。
- [原公理报告](AXIOMS_ForkCert.txt)、[新增公理报告](AXIOMS_ForkRank.txt)、[首次完整重放记录](FRESH.log)。全部定理逐条检查，只允许 propext、Classical.choice、Quot.sound。无 sorry、admit、自设公理或 native_decide。
- 编译使用 `-j1 -s4096 -M1536 -t0 -DwarningAsError=true`，每次从空临时目录生成目标文件。单逻辑 CPU、进程地址空间上限 2,999,984,128 字节。
