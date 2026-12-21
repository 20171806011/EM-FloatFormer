# 复算指南

[总索引](README.md) · [主稿](MANUSCRIPT.md) · [恢复包清单](records/recovery.tsv)

以下命令以本文件所在的目录为起点，使用 Bash。先在本地克隆独立分支。代码与数据都在分支内，不需要外部文件分享权限。复算会生成 JSON、临时可执行文件或新日志，建议在可写副本上运行。已有断言是检查器的一部分，勿用 `-O` 或 `PYTHONOPTIMIZE`。

## 1　先核对文件

```bash
python3 -B verify_archive.py
```

这会核验 [SHA256SUMS](SHA256SUMS) 所列文件、61 个编号入口、相对路径、Python 语法和压缩见证的还原摘要。完整性检查不替代数学核验。各篇原来的长源码块已经提取成单独的程序文件，按对应文章顶部的复算目录运行。文内若仍写“保存为”，该步骤在此分支已经完成。原恢复包中间文件带有历史数值。

## 2　原证书及独立实现

原版默认模式和 `--four` 由[提案检查器](repro/original/r304_check.py)执行。Python 3.10 以上，`--four` 另需支持 C++17 的 GCC 或 Clang。日志分别见 [default](repro/audit/original_default.txt) 和 [four](repro/audit/original_four.txt)。其余程序为独立实现。

```bash
(cd repro/original && python3 -B r304_check.py && python3 -B r304_check.py --four)
(cd repro/audit && python3 -B crossings.py && python3 -B verify_focus.py)
(cd repro/inequality && python3 -B oneway.py)
(cd repro/search && python3 -B seven.py --check-log seven-full.log)
```

最后一条审计存档的计数和命中者。重新跑完整整数内核需要较长时间，见[七位审计](search/seven.md)和 [SEVEN.md](repro/search/SEVEN.md)。在 `repro/search` 中将新输出重定向到 `seven-new.log`，再运行 `python3 -B seven_digest.py` 核对排序后的摘要。请保留现有的 `seven-full.log`。历史 `seven.log` 只含部分分片。

## 3　一般下界 0.066100

[增补 51](supplements/51.md)阐明如何从局部检查推到任意长度。严格核验只需 Python 标准库。生成见证用到原计算平台的数值库。建议用独立 Linux 环境，Python 3.12.16、NumPy 2.3.5、SciPy 1.17.0。早期 [增补 1](supplements/01.md) 等求解过程还需 Clarabel 0.11.1。部分生成器依赖特定版本的 SciPy 内部接口。不同平台的求解轨迹可能变化。

```bash
python3 -m pip install numpy==2.3.5 scipy==1.17.0 clarabel==0.11.1
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
(
  cd repro/s51
  python3 -B joint_generate.py 5 > joint.json
  python3 -B joint_verify.py joint.json 4
)
```

原 `joint.json` 有 18,322,047 字节，SHA-256 为 `daf9ac25e210070166c99642c6533c968afc36bdf0be8fca626c7ec33719ada9`。应覆盖 3,678 类、1,560,416 个状态、8,270,608 个条件概率与 219,590 个非零局部乘子。注意 **s21 与 s51 均有 joint_verify.py**，对应证书不同。请始终在各自目录运行。整数和分数比较决定核验是否通过，求解器的收敛提示本身不能证明界。

## 4　分片与其他证书

[分片说明](certificates)对应 9、10、14、21、30 的各个文件。编号分片均已放在解包器旁。解包程序内置字节数、摘要或结构检查。交付时 12 套已还原，见[解包记录](records/unpack.txt)。例如

```bash
(cd repro/s02 && python3 -B binary_unpack.py > binary.json && python3 -B binary_local.py --read binary.json && python3 -B binary_states.py)
(cd repro/s30 && python3 -B early_unpack.py > early.json && python3 -B early_verify.py early.json 6)
(cd repro/s48-49 && python3 -B distinct_generate.py 6 > distinct.json && python3 -B distinct_integer.py distinct.json 6)
```

15 至 20、31 至 36、48 至 49、52 至 55 的程序按共用依赖放在各自合并目录。各篇的命令区分生成、检查和搜索。52 至 55 共享同一数表。

```bash
(
  cd repro/s52-55
  python3 -B bivariate_generate.py 5 > bivariate.json
  python3 -B bivariate_verify.py bivariate.json
  python3 -B repeat.py bivariate.json
  python3 -B typed_repeat.py bivariate.json
  python3 -B triple.py bivariate.json --all
)
```

## 5　最新结构界与有限反例搜索

```bash
python3 -B repro/s56/return_rate.py
python3 -B repro/s57/private_moment.py
python3 -B repro/s58/private_feedback.py
python3 -B repro/s59/switch_private.py
python3 -B repro/s60/two_sided.py
python3 -B repro/s61/three_outputs.py
```

这些脚本连同单侧放宽反例、原版默认模式的交付复跑输出见 [replay.txt](records/replay.txt)。其中增补 56 已采用 57 第 7 节给出的端点勘误。增补 61 检查 181,758 个分量代表及 365 个附加标记项，适用范围见原文。交付检查没有重新启动长周期反例搜索，也没有重跑七位全量枚举。

在 [examples](repro/examples) 中，`*_check.py` 对已保存对象核验，`*_search.py` 用于重做搜索。两种模式所需时间和证明含义不同。原始搜索资料还包括 [search](repro/search) 中的 C++ 内核、各批日志、整数表和样本。仅用检查模式即可核对现有存档。
