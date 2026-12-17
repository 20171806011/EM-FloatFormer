# C 补证｜有限状态对上界与三态最短失配词

**新证据：** Lean 4.36.0 已核验 24 条命名定理（含辅助引理），并由官方 leanchecker 在单独进程中从空环境重放。本包独立于原先的书面证明与 Python 穷举，不需要模型、数据、网络、Mathlib 或它们的结果。

## 核验对象

- `Machine.fails`：两路使用**同一个输入词**，每步检查自然数标量输出的绝对差是否**严格大于**自然数容差，或新状态的投影是否不同。检查不是累计的，也不是只比较末端。起点投影相等是上界的前提。
- `tolerance_nontransitive`：0 与 1、1 与 2 均在容差 1 内，0 与 2 不在。因此两条近似比较不能代替直接核对第三条。
- `aab_shortest`：明确的三态机、同一常量投影、初态 0 和 1，容差 1 时 aab 失配，任何更短输入都安全。`exact_b_fails` 证明容差 0 时 b 一步就失配。`three_cover_bound` 把一般上界实例化到这台机器的所有可区分状态对，故 3 的确可取到。
- `scaled_reject`、`scaled_all_words`、`scaled_shortest`：把输出从 0、1、2 放大为 0、3、6，容差改为 4，逐步不触及阈值；对所有输入词、所有初态对仍与原判据等价，aab 仍最短。

## 一般上界的精确范围

`Machine.finite_pair_bound`：给出覆盖所有同投影不同状态对的有限列表，每个无序对只要有一个方向出现即可。若有失配词，必有长度不超过该列表长度的失配词。证明中先选最短词，再逐步消去当前状态对；若同一对或反向对能用更短后缀失败，就与最短性矛盾。

`Machine.fibre_bound`：给出若干**非空**状态列表，要求每对同投影的不同状态都至少共同出现在一组中。记列表长度为 nᵢ、总长度为 L、组数为 g。若起点投影相同且存在失配词，则存在同一个失配词满足两个上界：

> 长度 ≤ Σᵢ C(nᵢ,2)，并且长度 ≤ C(L−g+1,2)。

程序中的 `choose2_twice` 证明了 2·choose2(n)=n(n−1)。**允许列表内重复、组间重叠、覆盖无关配对**；各长度按出现次数计。只有输入真实 m 个非空投影纤维且每个状态恰计一次时，才可直接把 L、g 解释为真实状态数 N、投影类数 m，得到 C(N−m+1,2)。若仅起点知道 KV 分组、后续不比投影，应使用常量投影，不可把初始分组数带入。

没有把任意 n 的取等构造、精确相等版的线性上界、实数误差模型或实际宿主形式化。一般二次上界与三态取等已核验；**对所有 n 的尖锐性仍是另文的书面证明**。同一官方内核的 fresh 重放不是另一套独立证明器。

## 离线复核

工具链固定为 `leanprover/lean4:v4.36.0`（提交 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9）。在装好该工具链的 Linux 上执行：

```bash
bash verify.sh --fresh
```

如果 Lean 不在 PATH，使用 `LEAN_BIN_DIR=/path/to/lean-4.36.0-linux/bin bash verify.sh --fresh`。省略 `--fresh` 则只重放本模块相对已加载导入的新增声明。需要 bash、coreutils、awk、grep、cmp、prlimit 和 taskset。脚本不安装依赖；每次编译到新临时目录，不读取预编译的本模块。固定一颗逻辑 CPU，地址空间上限 2,999,984,128 字节。

编译选项为 `-j1 -s4096 -M1536 -t0 -DwarningAsError=true`，仅导入 Init，拒绝 sorry、admit、自定义公理与 native_decide。每条定理的 `#print axioms` 与 [AXIOMS.txt](AXIOMS.txt) 逐字节比对；仅允许 Lean 标准公理 propext、Classical.choice、Quot.sound。最后由官方 `leanchecker --fresh -v ForkCert` 重放。源码在 [ForkCert.lean](ForkCert.lean)。
