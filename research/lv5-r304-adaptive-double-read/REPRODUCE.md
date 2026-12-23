# 复算指南

[总索引](README.md) · [主稿](MANUSCRIPT.md) · [恢复包清单](records/recovery.tsv)

以下命令以本文件所在的目录为起点，使用 Bash。先在本地克隆独立分支。代码与数据都在分支内，不需要外部文件分享权限。部分历史实验会生成 JSON、临时可执行文件或新日志，建议在可写副本上运行。已有断言是检查器的一部分，勿用 `-O` 或 `PYTHONOPTIMIZE`。

## 从全局定理开始

[证明路线与复核要点](FRONTIER.md) · [定理和三个附录](supplements/79.md) · [完整复算记录](records/frontier.txt)

复核现行结论仅需 Python 3.10 以上标准库和分支内的文件。下面从研究目录运行，不写入解压文件，无需安装求解器。第一条核对存档，第二条只查看两个关键情形。第三条独立复查操作和边费用。第四条执行双算术全表核验，同时复查结构、可见性、稳定性及操作与第 78、81 至 90 篇的数值步骤。只需完整复算时，可以跳过中间两条命令。

~~~sh
python3 -B verify_archive.py
python3 -B repro/frontier.py --peak
python3 -B repro/s79/legality.py
python3 -B repro/frontier.py -j 3
~~~

最后一条用三个工作进程。省略 `-j 3` 则为单进程。收到 `PASS complete numerical checks, Supplements 79-90` 表示该命令的全部数值检查通过。只读部分表时会明确报告 `PARTIAL`。以下各条分别用于辅助核对、选片、查看某一指定键。命令中的单引号用于保留键名里的特殊字符。

~~~sh
python3 -B repro/frontier.py --support
python3 -B repro/frontier.py --shard 0 --shard 1
python3 -B repro/frontier.py --case '2.8.3.3.0.0/1/0:1#0@8~TT'
~~~

[统一入口](repro/frontier.py)先从局部规则生成 17,782 个键，再按编号从八片原见证读取数据。每个键独立运行[主算术](repro/s79/verify.py)和[第二套算术](repro/s79/secondary.py)，按键上界和乘子和检查[第 80 篇](supplements/80.md)的扰动余量。两套程序共享门型、操作编号和理论归约，分别进行数值判定。证明中的图论、条件熵、无限尾部以及渐近编码论证需要与正文一同复核。

[操作复核](repro/s79/legality.py)按见证编号检查所有非零行的使用条件，对新门作首地址分解，检查代入的同库文字和同时删位的地址约束。对共同使用的物理位，要求不同真值时相容事件为空。另按付款方向重算 4,082,376 列的逐边转移，对照第二套算术。见[输出](repro/s79/legality.txt)。折线费用和行上界的算术见第 24 节。

[前缀与报告复核](repro/s79/chains.py)从首次标记时刻的概率及可见物理位重算边缘链和三轮报告，另有[换址秩与打平](repro/s79/visibility.py)复查两种穿插顺序。两项均包含在统一入口内。单独运行时用下列命令。对照[前缀输出](repro/s79/chains.txt)与[熵证明](supplements/proof79/entropy.md)可看到每项核验的范围。

~~~sh
python3 -B repro/s79/chains.py
python3 -B repro/s79/visibility.py
~~~

### 验证核验器会拒绝哪些错误

~~~sh
python3 -B repro/negative_controls.py
~~~

[对照程序](repro/negative_controls.py)只改变内存中的副本。它检查四类文件改动、未知键和零进程数能否被拦住。随后直接把负乘子、越界行号分别交给两套算术，要求各自拒绝。最后在最接近零的键上去掉第 1214 行，确定上界确实转正，再把原见证复算一次。该行的[手算说明](FRONTIER.md)和[测试输出](records/frontier.txt)可用来核对结果。这个短测试不包含全表复算。

### 逐行结果表

[压缩表](repro/s79/bounds.txt.xz)解压后为 4,022,675 字节的 ASCII 文本，SHA-256 为 `0cf8587609bb052ae2256595bafcc0d94982458153f96cbd99c13f40afe1dbb5`。按键的字典序排列，每行七项，用一个空格分开，行尾为 LF。两种上界允许因向上取整方式不同而略有差别。末列以 $10^{-11}$ 为单位。该表只作比对和查阅，局部键、行号、乘子和概率均由目录及原始见证确定。

| 列 | 内容 |
|---:|---|
| 1 | 局部键，编码见[结构附录第 6 节](supplements/proof79/structure.md) |
| 2、3 | 两套算术各自给出的归一化上界，精确分数 |
| 4、5、6 | 真值列数、主程序参考概率数、非零局部乘子数 |
| 7 | 非负乘子总和乘以 $10^{11}$，用于扰动估计 |

仅查看最接近零的十行时，可执行下列命令。它不运行校验。

~~~sh
python3 -B - <<'PY'
from fractions import Fraction
import lzma
with lzma.open("repro/s79/bounds.txt.xz", "rt", encoding="ascii") as f:
    rows = [s.split() for s in f]
rows.sort(key=lambda r: max(map(Fraction, r[1:3])), reverse=True)
for row in rows[:10]:
    print(*row)
PY
~~~

## 1　先核对文件

```bash
python3 -B verify_archive.py
```

这会核验 [SHA256SUMS](SHA256SUMS) 所列文件、92 个编号入口、相对路径、Python 语法、五份历史压缩见证和第 67、70、72、77、79 篇共三十四份分片的还原摘要和恢复包中逐字保留的文件。另核对第 79 篇逐行表的键顺序、解压摘要和八份分片摘要。完整性检查不替代数学核验。各篇原来的长源码块已经提取成单独的程序文件，按对应文章顶部的复算目录运行。文内若仍写“保存为”，该步骤在此分支已经完成。原恢复包中间文件带有历史数值。

## 2　原证书及独立实现

原版默认模式和 `--four` 由[提案检查器](repro/original/r304_check.py)执行。Python 3.10 以上，`--four` 另需支持 C++17 的 GCC 或 Clang。日志分别见 [default](repro/audit/original_default.txt) 和 [four](repro/audit/original_four.txt)。其余程序为独立实现。

```bash
(cd repro/original && python3 -B r304_check.py && python3 -B r304_check.py --four)
(cd repro/audit && python3 -B crossings.py && python3 -B verify_focus.py)
(cd repro/inequality && python3 -B oneway.py)
(cd repro/search && python3 -B seven.py --check-log seven-full.log)
```

最后一条审计存档的计数和命中者。重新跑完整整数内核需要较长时间，见[七位审计](search/seven.md)和 [SEVEN.md](repro/search/SEVEN.md)。在 `repro/search` 中将新输出重定向到 `seven-new.log`，再运行 `python3 -B seven_digest.py` 核对排序后的摘要。请保留现有的 `seven-full.log`。历史 `seven.log` 只含部分分片。

## 3　历史一般下界 0.066100

全局等号见本指南开头和第 24 节。第 22 节的 0.066584 是增补 77 当时证明的下界。

[增补 51](supplements/51.md)阐明如何从局部检查推到任意长度。严格核验只需 Python 标准库。仓库已附[压缩见证](repro/s51/joint.json.xz)，可直接按第 6 节还原后核验。生成见证用到原计算平台的数值库。建议用独立 Linux 环境，Python 3.12.16、NumPy 2.3.5、SciPy 1.17.0。早期 [增补 1](supplements/01.md) 等求解过程还需 Clarabel 0.11.1。部分生成器依赖特定版本的 SciPy 内部接口。不同平台的求解轨迹可能变化。

若从头生成见证，在尚未还原同名文件的工作副本中执行以下命令。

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

## 5　增补 56 至 61 的结构界与有限反例搜索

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

## 6　从仓库还原历史见证和第 67、70、72、77、79 篇分片

[见证的原文摘要](records/witnesses.sha256) · [核验器实跑记录](records/witnesses.txt) · [还原其他分片的记录](records/unpack.txt)

以下五份见证由各篇的原有生成器复算。解压后合计 62,656,140 字节，压缩文件共 22,887,836 字节。每份的原始长度和 SHA-256 均与文章所记一致。五份见证均已通过所列核验器。直接验证这些存档无需数值求解器。

| 增补 | XZ 文件 | 解压后字节数 | 数学核验器 |
|---|---|---:|---|
| [44](supplements/44.md) | [link.json.xz](repro/s44/link.json.xz) | 9,493,372 | [link_verify.py](repro/s44/link_verify.py) |
| [45](supplements/45.md) | [ready.json.xz](repro/s45/ready.json.xz) | 9,512,918 | [ready_verify.py](repro/s45/ready_verify.py) |
| [48](supplements/48.md)、[49](supplements/49.md) | [distinct.json.xz](repro/s48-49/distinct.json.xz) | 17,785,002 | [distinct_integer.py](repro/s48-49/distinct_integer.py) |
| [51](supplements/51.md) | [joint.json.xz](repro/s51/joint.json.xz) | 18,322,047 | [joint_verify.py](repro/s51/joint_verify.py) |
| [52](supplements/52.md) 至 [55](supplements/55.md) | [bivariate.json.xz](repro/s52-55/bivariate.json.xz) | 7,542,801 | [bivariate_verify.py](repro/s52-55/bivariate_verify.py) |

以下命令用标准库还原见证并检查原始摘要。若目标已存在，只核对摘要，不覆盖。此命令也会还原第 67、70 篇的各六份分片、第 72、77 篇的各七份分片以及第 79 篇的八份分片。只核验全局等号时可直接运行本指南开头的命令。

```bash
python3 -B verify_archive.py
python3 -B - <<'PY'
from pathlib import Path
from hashlib import sha256
import lzma
for line in Path("records/witnesses.sha256").read_text(encoding="utf-8").splitlines():
    digest, name = line.split("  ", 1)
    path = Path(name)
    raw = lzma.decompress(Path(name + ".xz").read_bytes())
    if sha256(raw).hexdigest() != digest:
        raise SystemExit("Bad archive " + name)
    if path.exists():
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit("Different local file " + name)
    else:
        with path.open("xb") as out:
            out.write(raw)
    print(len(raw), digest, name)
PY
```

```bash
(cd repro/s51 && python3 -B joint_verify.py joint.json 3)
(cd repro/s44 && python3 -B link_verify.py link.json 2)
(cd repro/s45 && python3 -B ready_verify.py ready.json 2)
(cd repro/s48-49 && python3 -B distinct_integer.py distinct.json 4)
(cd repro/s52-55 && python3 -B bivariate_verify.py bivariate.json)
```

核验器最后的可选整数为工作进程数。需要时可改为 1。增补 44 和 45 使用有理数逐项检查，耗时较长。增补 48 与 49 存有两种检查器，这里选用整数版。最后一条只核对共用数表和第 52 篇的界，后续复用该表的三条命令见第 4 节，另附[增补 53 至 55 的实跑记录](records/reuse.txt)。

增补 1 的历史数表 `chain.json` 未随原恢复包保存。仓库含[原有生成器](repro/audit/generate_chain.py)、[检查器](repro/audit/check_chain.py)、[依赖及当时的长度和摘要](supplements/01.md)。这一项需按文中命令另行生成。交付时未取得原始字节副本，也未重跑该求解过程。原有较早下界可按各自入口复查。

## 7　未编号工作稿

[分段、控制位和共享输入的工作稿](working/README.md)附八个独立程序和[复算记录](records/working.txt)。各项条件性结论需要分别核对其支撑、输入身份和真实查询树限制。工作稿没有取代增补 51 的通用界。

## 8　极值反例的互读链

[增补 62](supplements/62.md)的精确检查在研究目录运行。前置结果及相应脚本是该文第 4 节列出的 29、31 至 33。

```bash
python3 -B repro/s62/ports.py
python3 -B repro/s62/search.py > candidate.json
```

第一行只需要标准库，预期结束行是 `PASS 100 416`。可选的第二行用 NumPy 和 SciPy 重新搜索，写出前会调用精确检查，每组乘子的取法可以不同。

[增补 63](supplements/63.md)接着检查三点链的端点与重合地址。先按 62 第 4 节复核其余前置结论。下面第二行只需标准库，结束行为 `PASS 82 1194 2304 872211`。可选的第三行需要 NumPy 和 SciPy，浮点搜索后会复核有理数证书。

```bash
python3 -B repro/s31-36/negative.py
python3 -B repro/s63/paths.py
python3 -B repro/s63/search.py > candidate63.json
```

## 9　单向输出密度

先按第 8 节检查前置结论。[增补 64](supplements/64.md) 复用 [27](repro/s27/reciprocal.py) 的原表和取整程序，另有两张反向抵消的[系数表](repro/s64/charges.json)。第一行只需标准库，预期末行是 `PASS 7074 247 998683288395`。各组最大值见[运行记录](repro/s64/run.txt)。可选的第二行需 NumPy 和 SciPy。改用 `--fresh` 则从 27 的系数开始搜索，可能需要增加轮数。候选文件仅在通过精确检查后创建。

```bash
python3 -B repro/s64/verify.py 6
python3 -B repro/s64/fit.py --workers 6 --output candidate64.json
```

## 10　保留原门的局部检查

[增补 65](supplements/65.md) 复用 27、64 的程序。第 8 节给出链长和局部限制的复算入口。第一行只需 Python 3.10 以上标准库，整数结果应以 `PASS 3918 371 1420 15934` 和 `N < 35 s, ratio x 10^12 <= 999948005769` 结束。可选的第二行需 NumPy 和 SciPy，默认从存档重建所有局部项目，附[复算记录](repro/s65/run.txt)。启用优化的参数见文末。

```bash
python3 -B repro/s65/audit.py 6
python3 -B repro/s65/search.py --workers 6 --output candidate65.json
```

## 11　带换址主数据的控制二环

复核[增补 66](supplements/66.md) 只需 Python 标准库。程序从同目录读取见证，重新核查覆盖、代入合法性与有向取整。应见 400 个组合、39 份证明、1,599 个非零乘子、4,792 次比较。见[复算记录](repro/s66/run.txt)。

```sh
python3 -B repro/s66/verify.py
```

若要重新寻找乘子，另需 NumPy、SciPy。指定一个未占用的输出路径。

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B repro/s66/generate.py cycles-new.json
python3 -B repro/s66/verify.py cycles-new.json
```

## 12　历史任意交叠下界 0.066352

[增补 67](supplements/67.md) 说明解析引理和局部计算的分工。核验器从目录直接读取全局系数和分片，无须先解压。保留断言。以下使用四个进程，内存有限时改成 1。

```bash
python3 -B repro/s67/verify.py repro/s67 4
```

应见 18,436 个情形、4,220,520 个状态和局部上界 0.0006206442426914769，最终输出 PASS。见[复算记录](repro/s67/run.txt)。

- [全局系数](repro/s67/master.json) · [整数核验器](repro/s67/verify.py) · [数值生成器](repro/s67/generate.py)
- 六份 XZ 分片按局部键排序后依次轮分。[00](repro/s67/proof-00.json.xz) · [01](repro/s67/proof-01.json.xz) · [02](repro/s67/proof-02.json.xz) · [03](repro/s67/proof-03.json.xz) · [04](repro/s67/proof-04.json.xz) · [05](repro/s67/proof-05.json.xz)

如需从全局表重新搜索各局部见证，使用第三节的 NumPy 和 SciPy 环境。生成器同时读取第 51 篇的本地数值程序。选择一个未被占用的输出文件名。不同求解器版本可能生成不同乘子。

```bash
python3 -B repro/s67/generate.py proof-new.json 6
python3 -B repro/s67/verify.py proof-new.json 4
```

## 13　消去配对后无互读的混合图

[增补 68](supplements/68.md) 的整数核验器只用标准库。先核对主稿交点，再重建局部列并检查 1,391 个非零乘子和 399 个二元概率。最后应见 8,277 列分为五组，五项上端点均为负，输出 PASS。附[复算记录](repro/s68/run.txt)。

```bash
python3 -B repro/audit/crossings.py
python3 -B repro/s68/verify.py
```

用 NumPy、SciPy 重新搜索表时，选一个未占用的输出路径。所得表可单独核验。

```bash
python3 -B repro/s68/generate.py candidate68.json
python3 -B repro/s68/verify.py candidate68.json
```

## 14　每条互读边都有仅被搭档读取的一端

[增补 69](supplements/69.md) 先沿用第 13 节的交点检查。局部证书只需标准库，有 32 项私有组检查、28,664 列和四位放宽实例的双向核对，结束时输出 PASS。结果见[复算记录](repro/s69/run.txt)。

```bash
python3 -B repro/s69/verify.py
```

重新生成时额外用 NumPy、SciPy 和 [68 的表](repro/s68/prices.json)。使用未占用的文件名，不覆盖存档。

```bash
python3 -B repro/s69/generate.py candidate69.json
python3 -B repro/s69/verify.py candidate69.json
```

## 15　历史通用下界 0.066464

[增补 70](supplements/70.md) 给出了自适应生成和两个计数不等式。直接用 Python 3.10 以上标准库核对[全局表](repro/s70/master.json)和六个 XZ 分片，不需要预先解压。末尾是进程数，内存有限时可改为 1。

~~~bash
python3 -B repro/s70/verify.py repro/s70 4
~~~

合并的规范 JSON 长 63,746,617 字节。正确结果为 18,436 个局部情形、4,220,520 个状态、23,842,234 个上下文概率、1,683,246 个非零局部乘子。最大压力上界小于 0.000390847，末行应为 PASS。见[实跑记录](repro/s70/run.txt)。

- [整数核验器](repro/s70/verify.py) · [数值生成器](repro/s70/generate.py)
- 分片按局部键排序后依次轮分。[00](repro/s70/proof-00.json.xz) · [01](repro/s70/proof-01.json.xz) · [02](repro/s70/proof-02.json.xz) · [03](repro/s70/proof-03.json.xz) · [04](repro/s70/proof-04.json.xz) · [05](repro/s70/proof-05.json.xz)

若要从固定的全局表重建局部见证，需要 NumPy、SciPy 及仓库自带的 [51 数值程序](repro/s51/joint_generate.py)。输出路径需未被占用。

~~~bash
python3 -B repro/s70/generate.py proof70-new.json 6
python3 -B repro/s70/verify.py proof70-new.json 4
~~~

## 16　共享外部输入的树状区域

[增补 71](supplements/71.md) 的[检查器](repro/s71/verify.py)使用 Python 3.10 以上标准库，重新生成有理极点并检查三个正与的直接改写、固定输入闭合及两个输入取值的兼容性。无需证书下载。

~~~bash
python3 -B repro/s71/verify.py
~~~

[运行记录](repro/s71/run.txt)中，三点区域 4,096 种掩码余两种，固定输入检查覆盖 312、22,984、52,728 个组合，最后一层检查 65 组门。末行应为 PASS shared input closure。

## 17　历史通用下界 0.066510

[增补 72](supplements/72.md) 用三轮条件熵估计和加强的同址计数。从目录读取[全局表](repro/s72/master.json)和七份 XZ 文件，用 Python 3.10 以上标准库直接核对。请保持断言开启，末尾数字为进程数。

~~~bash
python3 -B repro/s72/verify.py repro/s72 4
~~~

合并的规范 JSON 为 65,082,938 字节。应有 18,436 个局部情形、4,220,520 个真值列、69,181,654 个上下文概率和 1,792,401 个非零乘子。最大压力上界小于 0.000296373，末行应为 PASS。见[运行记录](repro/s72/run.txt)。

- [整数核验器](repro/s72/verify.py) · [数值生成器](repro/s72/generate.py)
- 分片按局部键排序，依次轮分。[00](repro/s72/proof-00.json.xz) · [01](repro/s72/proof-01.json.xz) · [02](repro/s72/proof-02.json.xz) · [03](repro/s72/proof-03.json.xz) · [04](repro/s72/proof-04.json.xz) · [05](repro/s72/proof-05.json.xz) · [06](repro/s72/proof-06.json.xz)

按全局表重建证书需安装 NumPy、SciPy，并保留 [51 数值程序](repro/s51/joint_generate.py)。输出路径需未被占用。

~~~bash
python3 -B repro/s72/generate.py proof72-new.json 6
python3 -B repro/s72/verify.py proof72-new.json 4
~~~

## 18　单侧稳定性和跨输出字比较

[增补 73](supplements/73.md) 需要原有第 39 至 41 篇的覆盖及簇证书。前四行只需 Python 3.10 以上标准库，末行用 NumPy、SciPy 仅按选中行重求五张表的乘子，所得数值仍需通过整数检查。

~~~bash
python3 -B repro/s39/unilateral.py
python3 -B repro/s40/unilateral_triples.py
python3 -B repro/s41/occurrence.py
python3 -B repro/s73/verify.py
python3 -B repro/s73/refit.py
~~~

[存档表](repro/s73/weights.json) 对应 83 个问题、4,617 项、13,016 列，最小单位余量为 7,229,646 个万亿分之一。[检查器](repro/s73/verify.py)与[重新拟合](repro/s73/refit.py)的结果见[记录](repro/s73/run.txt)。

## 19　两侧高复用位的比例与反馈集

[增补 74](supplements/74.md) 的冻结和链缩短证明要用第 18 节及 [29](supplements/29.md)、[31](supplements/31.md)、[32](supplements/32.md) 的极值限制。另用标准库执行

~~~bash
python3 -B repro/s74/verify.py
~~~

[复核程序](repro/s74/verify.py) 检查 28 类非简单门、185 种反向输入排列及有理常数。预期[输出](repro/s74/run.txt)末行为 PASS。

## 20　控制换址后的复制与反向两读

[增补 75](supplements/75.md) 允许控制位的反向树任意重叠。运行[有理检查](repro/s75/verify.py)只需标准库，保留断言。

~~~bash
python3 -B repro/s75/verify.py
~~~

应看到三角形两种情形、含间接边的短环、长环的统一比较和每个控制位的 0.99998 上界，最后为 PASS。详见[运行记录](repro/s75/run.txt)。

## 21　门控复制和反向函数图

[增补 76](supplements/76.md) 对固定控制字后不碰撞的门控复制证明统一上界。运行[整数检查](repro/s76/verify.py)只需标准库，保留断言。

~~~bash
python3 -B repro/s76/verify.py
~~~

按首地址的两种开关方向分组，检查 12,155 个端点、12,820,500 项和组长至少 110 的解析尾。应与[运行记录](repro/s76/run.txt)的整数计数一致，末行为 PASS。

## 22　历史通用下界 0.066584

[增补 77](supplements/77.md) 按轮次和目标秩分配熵。从目录读取[全局表](repro/s77/master.json)和七份 XZ 文件，用 Python 3.10 以上标准库直接核对。请保持断言开启，末尾数字为进程数。

~~~bash
python3 -B repro/s77/verify.py repro/s77 4
~~~

合并的规范 JSON 为 68,883,641 字节。应有 18,436 个局部情形、4,220,520 个真值列、69,181,654 个上下文概率和 2,092,702 个非零乘子。最大压力上界小于 0.00014448936，末行应为 PASS。见[运行记录](repro/s77/run.txt)。

- [整数核验器](repro/s77/verify.py) · [数值生成器](repro/s77/generate.py)
- 分片按局部键排序，依次轮分。[00](repro/s77/proof-00.json.xz) · [01](repro/s77/proof-01.json.xz) · [02](repro/s77/proof-02.json.xz) · [03](repro/s77/proof-03.json.xz) · [04](repro/s77/proof-04.json.xz) · [05](repro/s77/proof-05.json.xz) · [06](repro/s77/proof-06.json.xz)

按全局表重建证书需安装 NumPy、SciPy，并保留 [51 数值程序](repro/s51/joint_generate.py)。输出路径需未被占用。

~~~bash
python3 -B repro/s77/generate.py proof77-new.json 6
python3 -B repro/s77/verify.py proof77-new.json 4
~~~

## 23　有限块长代价

[增补 78](supplements/78.md) 的[核验器](repro/s78/verify.py)使用 Python 3.10 以上标准库。该篇历史一般下界的依赖见第 22 节。现行交点结论采用第 24 节。以下命令复查四个测试分布给出的参数范围、反链估计中的常数与配对构造的首项系数。末行应为 PASS finite length constants，见[运行记录](repro/s78/run.txt)。

~~~sh
python3 -B repro/s78/verify.py
~~~

## 24　全局交点定理与取等分类

先读[增补 79](supplements/79.md)及三个证明附录。以下核验只用 Python 3.10 以上标准库。运行时保留断言。前三条复查交点、结构证书、目录、可见信息和分摊。第四条对每个键运行两套算术，参数 4 为进程数，内存受限时可改成 1。

~~~sh
python3 -B repro/s79/support.py
python3 -B repro/s79/lemmas.py
python3 -B repro/s79/visibility.py
python3 -B repro/s79/compare.py repro/s79 4
python3 -B repro/s78/verify.py
~~~

[完整记录](repro/s79/run.txt)含两套核验的最坏键、精确分数及所有行的联合摘要。最后一条用于有限块长常数，取交点参数时不需用旧的一般下界确定参数。也可把第四条换成分别运行两套程序。

~~~sh
python3 -B repro/s79/verify.py repro/s79 4
python3 -B repro/s79/secondary.py repro/s79 4
~~~

共核对 17,782 个键、4,082,376 个局部列、68,054,953 个参考概率、2,076,284 项非零乘子。两套程序各自的归一化上界均严格小于 $-6.54725\cdot 10^{-7}$。

八个 XZ 文件按键的字典序轮分，每个解压为一个 JSON 字典。合并为 cases，与 [master.json](repro/s79/master.json) 共同按键排序、去掉多余空白的规范 JSON 为 67,184,816 字节。SHA-256 为 `643bc4b97b6d55a8a4dd454d3618be9cb0a41e3c66cad9b25aa104278e75fa8f`。

[00](repro/s79/proof-00.json.xz) · [01](repro/s79/proof-01.json.xz) · [02](repro/s79/proof-02.json.xz) · [03](repro/s79/proof-03.json.xz) · [04](repro/s79/proof-04.json.xz) · [05](repro/s79/proof-05.json.xz) · [06](repro/s79/proof-06.json.xz) · [07](repro/s79/proof-07.json.xz)

也可按片单独核验。以下两条分别检查前四片和后四片。命令中可换成任意片号，全部覆盖才完成数值复核。每片从全局目录按键重建应有集合，逐键执行两套算术，先验严格上界，再与[分片记录](repro/s79/shards.json)对照。分片记录不能代替实际计算。各次执行可独立进行，已核对的片无需重跑。

~~~sh
python3 -B repro/s79/parts.py 0 1 2 3
python3 -B repro/s79/parts.py 4 5 6 7
~~~

可选地从[全局表](repro/s79/master.json)重新求局部见证。此步骤才使用 NumPy、SciPy，需要保留 [51 数值内核](repro/s51/joint_generate.py) 和 [77 分片](repro/s77/)。选择尚不存在的输出文件名。浮点求解依赖环境，若见证字节不同应以精确核验为准。

~~~sh
python3 -B repro/s79/generate.py proof79-new.json 4
python3 -B repro/s79/compare.py proof79-new.json 4
~~~

## 25　稳定性与实际固定值

[第 80 篇](supplements/80.md)的结构部分重读前期见证。完整检查会再跑第 79 篇的双核验，逐键加入改写扰动。要一次完成两篇的算术部分，可直接用下面第二条代替第 24 节的 compare.py。第 24 节的 support.py、lemmas.py、visibility.py 与第 78 篇常数检查仍可分别运行。

~~~sh
python3 -B repro/s80/stability.py --structure
python3 -B repro/s80/stability.py repro/s79 4
~~~

[记录](repro/s80/run.txt)含两套上界和扰动后的最坏键。数值部分验证的是正文中指定的不等式，固定集合的比较论证见[正文](supplements/80.md)。

## 26　同一档案的预选地址损失与真换址构造

~~~sh
python3 -B repro/s81/verify.py
python3 -B repro/s82/check.py
~~~

[第 81 篇](supplements/81.md)复核两类块的后验决策及精确收益上限。[第 82 篇](supplements/82.md)检查档案独立性、三位本质性、连接表和强连通构造的实例。代表字的平均代价由正文的随机陪集论证保证，实例程序仅验证指定的有限步骤。

## 27　有限长度、余项和选择位代价

~~~sh
python3 -B repro/s83/finite.py
python3 -B repro/s84/precision.py
python3 -B repro/s85/selectors.py
~~~

依次核对[第 83 篇](supplements/83.md)的两条仿射界、[第 84 篇](supplements/84.md)的协方差及格距、[第 85 篇](supplements/85.md)的选择位代价与逆函数包围。三项都只需 Python 3.10 以上标准库及已有的交点程序。局部极限定理和损失分解的证明在正文。

## 28　双侧单向首读与复用上限

~~~sh
python3 -B repro/s86/reuse.py
python3 -B repro/s87/cap.py
~~~

[第 86 篇](supplements/86.md)核对选择位代价、切点与复用率的必要下界。[第 87 篇](supplements/87.md)再按有理区间核对两条曲线、转折收益、上限取整和环匹配的实例。下界的熵估计与上界的随机线性子空间论证见正文。

第 87 篇的[两幅曲线](repro/s87/tradeoff.svg)可用[绘图程序](repro/s87/plot.py)重画。输出 SVG 到标准输出，另存即可。图形只作辅助阅读，数值以区间核验为准。

~~~sh
python3 -B repro/s87/plot.py > tradeoff-local.svg
~~~

## 29　全真换址与强连通的复用曲线

~~~sh
python3 -B repro/s88/switches.py
~~~

[增补 88](supplements/88.md)的程序核对三个类的最小代价、收益、接触点和示例，并检查 15 张不同大小与限制的地址表。输出见[记录](repro/s88/run.txt)。这一项也已包含在前述统一入口中。任意长度的同步分量估计、最优性与码本存在性由正文论证。

## 30　真换址、单向首读与同档案收益的联合界

~~~sh
python3 -B repro/s89-90/density.py
~~~

[第 89 篇](supplements/89.md)和[第 90 篇](supplements/90.md)共用这一项检查，已纳入统一入口。程序核对整数插值下界、五个端点与代价恒等式，并生成 90 张地址表。表中 t 为环上数据比例相对该类允许最大值的比。模式 0 到 4 分别选用最少的真换址 A 门、增加一半可改的 A 门、增加全部可改的 A 门、再增加一半可改的复制门、全部真换址。rawU 与 rawV 给出按实际反向树计数的数量，twoLow 是需要两个不同辅助地址的复制门数。见[输出](repro/s89-90/run.txt)。

## 31　按目标库分别规定读法比例

~~~sh
python3 -B repro/s91/directions.py
~~~

[增补 91](supplements/91.md)的额外核验复用前一节的真值与区间程序，检查四个辅助位带来的余项下界和 216 张不对称地址表。输出列 U、V 为分方向的真换址目标数，前者首读单向，后者首读被反向树读回。见[记录](repro/s91/run.txt)。

## 32　两侧请求量不同的复用问题

~~~sh
python3 -B repro/s92/imbalance.py
~~~

[增补 92](supplements/92.md)的程序核实不等长单位代价的严格区间、物理出口门的分类、两侧请求数与地址上限，例子中每库分别为 26,003 和 41,501 位。使用的三对一块只是构造测试，常数的上界来自单点。见[核验记录](repro/s92/run.txt)。第 31、32 节为独立命令，统一入口的通过信息只覆盖到第 90 篇。
