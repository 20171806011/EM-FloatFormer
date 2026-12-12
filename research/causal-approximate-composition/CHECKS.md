# 复核说明

## 怎样复跑

从本目录执行。需要 Bash 和 Python 3.10 或更新版本，精确测试只用标准库，不联网。核验过的配置为 Linux x86_64、Python 3.12.16、Lean 4.36.0 发布版。Lean 部分需要已经编译的 mathlib 和依赖。

```bash
sha256sum -c SHA256SUMS
bash verify.sh --cpu
bash verify.sh --lean
```

运行 `bash verify.sh` 一次即可同时核验两部分。脚本寻找 `../m2-tools/lean-4.36.0-linux/bin` 和 `../m2-tools/mathlib4`，也可设置 `M2_TOOLS` 到含这两个子目录的位置。若使用别的布局，可将 Lean 和 leanchecker 放到 `PATH`，再设置 `MATHLIB_ROOT` 到含 `.lake/build/lib/lean` 和 `.lake/packages` 的 mathlib 目录，或在没有这些目录时预置 `LEAN_PATH`。不要关闭 Python 断言。完整回放会逐个启动 Lean，耗时明显长于有理数实验。

[verify.py](verify.py) 先核验清单列出的文件及其覆盖，再重算记录、按字节比较。只把编译产物放在新建的系统临时目录。`--emit-lean`、`--emit-cpu`、`--emit-frontier`、`--emit-suffix`、`--emit-margin`、`--emit-market`、`--emit-probes` 各自产生一份新记录到标准输出，方便单独诊断，不做归档比较。不要把输出重定向覆盖封存文件。

## Lean 编译、公理和回放

[CarryAll.lean](CarryAll.lean) 是总入口。[完整原始记录](records/lean.txt) 按依赖顺序包含每条命令、所有具名定理的 `#print axioms`、回放提示和退出状态。脚本要求总入口覆盖本包全部 `.lean` 文件，逐模块比对源码中定理名、打印请求和输出。脚本还扫描 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide` 等逃逸标记。每个模块运行下列两种命令，末尾对总入口加做一次全新回放。

```bash
lean -j2 --trust=0 -DwarningAsError=true -o CarryLaw.olean CarryLaw.lean
leanchecker -v CarryLaw
leanchecker --fresh -v CarryAll
```

这里第一、二行以首模块为例。上面的三行不能取代所有模块的依赖构建。实际完整日志包含 183 个模块（含总入口）、1,108 个具名定理和 367 次退出码 0。公理分组如下。

| 由 Lean 报告的依赖 | 定理数 |
|---|---:|
| `propext`、`Classical.choice`、`Quot.sound` | 1,086 |
| `propext`、`Quot.sound` | 18 |
| `propext` | 1 |
| 无公理依赖 | 3 |

回放工具采用随 Lean 提供的内核检查程序。此项复核重建全部本包模块，复用已有的外部库，并未再实现一个独立内核。统计口径是源码中具名的 `theorem`。辅助引理、特例也在内，数量不代表独立研究结论的个数。

Lean 提交为 [611c117b](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)。本机 mathlib 源归档顶层目录标记为 [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。本次工具指纹可用于排查版本差异，脚本未强制各平台二进制哈希相同。

```text
db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00  lean
2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798  leanchecker
11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5  mathlib4/lake-manifest.json
0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f  mathlib.tar.gz
```

## 直接定位关键声明

每个定理都在 `Carry` 命名空间中。建议从以下各处反向读证明，其他声明按主题列在对应说明中。

| 入口 | 检验内容 |
|---|---|
| [CarryLedger](CarryLedger.lean) 的 `all_charges` | 对允许的资格与终端收费作逐路径充要判定 |
| [CarryInterface](CarryInterface.lean) 的 `local_knots` | 物理正支撑、合法读边、有限折点 |
| [CarryTwin](CarryTwin.lean) 的 `two_suffix_gap` | 两个后缀分别优化和共同优化的严格差 |
| [CarrySlopes](CarrySlopes.lean) 的 `all_margins` | 任意支撑前后环境与共同误差分摊等价 |
| [CarryPrices](CarryPrices.lean) 的 `margin_prices` | 对给定容差的三个有限不等式族 |
| [CarryAccount](CarryAccount.lean) 的 `tolerable_regret` | 共同可实施策略、逐路径预算和最坏后悔转移 |
| [CarryReader](CarryReader.lean) 的 `reader_optima` | 重新优化共同读写器后的模式选择代价 |
| [CarrySweep](CarrySweep.lean) 的 `sweep_packing` | 任意有限参照，确定有限分摊和区间证书 |
| [CarryTightDouble](CarryTightDouble.lean) 的 `double_is_sharp` | 非均匀输入，一般翻倍界的紧族 |
| [CarrySurcharge](CarrySurcharge.lean) 的 `extra_is_sharp` | 均匀整数赔率模型，加一界的紧族 |
| [CarryReport](CarryReport.lean) 的 `report_equivalent`、[CarryPureOffers](CarryPureOffers.lean) 的 `pure_reports` | 最坏实际后悔的匹配、确定性表充分性 |
| [CarryScale](CarryScale.lean) 的 `finite_absolute`、[CarryTrial](CarryTrial.lean) 的 `finite_report_family` | 预先固定的一批二元任务核适用于全部宽度和严格有序费用 |
| [CarryEntire](CarryEntire.lean) 的 `entire_curve` 和 [CarryInverseCurve](CarryInverseCurve.lean) 的 `inverse_curve` | 全宽度最优后悔及逆公式 |
| [CarryJointWidth](CarryJointWidth.lean) 的 `joint_width`、[CarryRatio](CarryRatio.lean) 的 `strict_three_halves` | 变动后悔额度下的共同宽度及严格上界 |
| [CarryReview](CarryReview.lean) 的 `sharp_reviewed` | 两个隐藏核、统一计分上限下的整数取等例 |
| [CarryMiss](CarryMiss.lean) 的 `finite_miss`、`source_needed` 和 [CarryTwoAlways](CarryTwoAlways.lean) 的 `two_always` | 任意预设有限题库都会漏判的最小等级数 |
| [CarryThreeProbes](CarryThreeProbes.lean) 的 `atomic_iff` 和 [CarryFloorTests](CarryFloorTests.lean) 的 `floor_market`、`losing_fraction` | 正原子下限下的三题精确式与上下界 |
| [CarryResolution](CarryResolution.lean) 的 `sharp_floor_market`、`atom_resolution` | 两名字表真实后悔的最小增量与严格检测阈值 |
| [CarryNecessary](CarryNecessary.lean) 的 `necessary_count` 和 [CarryEndProbes](CarryEndProbes.lean) 的 `two_probe_edge` | 所给区间内三题最少，端点两题最少 |

## CPU 核验的两条路线

六份生成程序先从头计算 JSON，按字节比较。另七个核验程序只用标准库，不导入求解程序，重新构造事件、集合、整数或线性不等式。其输出也按字节对照 [records/audits.txt](records/audits.txt)。可用 `bash verify.sh --emit-audits` 只对现存记录运行后七项。独立指实现路线分开，所有代码仍属同一研究包。

| 主计算、记录 | 独立核验及实际覆盖 |
|---|---|
| [check_probes.py](check_probes.py) 和 [probes.json](records/probes.json) | [audit_probes.py](audit_probes.py) 直接解分段顶点，416 组实权重检验共求值 184,512 次，75 组限制原子质量后最坏值严格下降。核对一般诊断输入的 70 对互斥和 4 个端点，另核对固定赔率的 9 对。查三档来源 38 个概率下限，含 4 次临界取等，另查两档来源 56 组。一套 13 题的预设菜单漏掉小于 $10^{-100}$ 的扰动，按新来源选择的 4 题能检出。 |
| [check_market.py](check_market.py) 和 [market.json](records/market.json) | [audit_market.py](audit_market.py) 直接重算硬费用、支付标志的合法行动和所有二元切点。查有限菜单 2,232 个等级集合，双核 2,738 个，扰动 38,222 个，另查共同任务 7,843 个。核对 615 档宽度，其中 218 档还检验小扰动简式。共同上界紧例查 13 个规模到 $k=1,024$。大例逐段扫描，不做集合穷举。 |
| [check_margin.py](check_margin.py) 和 [margin.json](records/margin.json) | [audit_margin.py](audit_margin.py) 以终端事件或半个一范数还原曲线，用二维直线交点复算 72 组价格比较，其中 12 组零误差、30 组低侧、17 组高侧、13 组交叉。另从约束标签复核 10 个 LP 结论。一般有序输入共查 1,876 个阈值集合，核对 26 个全局最优值及其付费正边。均匀情形查 20,475 个集合、883 档容差，其中 40 档多一个名字。精确翻倍族查 10 个尺寸，最大 $n=200$。 |
| [check.py](check.py) 和 [exact.json](records/exact.json) | [spotcheck.py](spotcheck.py) 与 [crosscheck.py](crosscheck.py) 对传感器、二元预测、共同读者、线性反证、稀有事件、三名字例和后验重抽作独立核对。另查 2,526 个有序阈值集合。对分母 2 至 8 的三元概率表，按同一局部总变差配对，用整数一范数直接累计 1,026,551 个有序对，含 343,865 个双实验均支撑合格的对。全样本中有 792 个取到 $1/12$。不同分母可重复表示同一行。 |
| [check_frontier.py](check_frontier.py) 和 [frontier.json](records/frontier.json) | [audit_frontier.py](audit_frontier.py) 检查 2,040 个菜单阈值集合和 4,590 个价格阈值集合，另对均匀实例做带界搜索。$n=45$、128 个价格点、宽度 7 的实例最小值为 $25321/81920$。 |
| [check_suffix.py](check_suffix.py) 和 [suffix.json](records/suffix.json) | [audit_suffix.py](audit_suffix.py) 直接复算 146 个计划探测点、336 档宽度、17 种重复次数、4,410 档整数预算、40,950 个阈值集合及两个后缀的 512 个事件。$n=10^{16},e=10^{-6}$ 时，普通二元后缀和可按记录选择的双色计划分别要 37、200,024 个名字，基准各取该后缀单独值。核对压缩的阈值块和前一宽度的不可行界。 |

实验使用整数及 `fractions.Fraction`，输入有理数可用整数、分数字符串或 `Fraction`。直线交点、阈值枚举等较慢路线只用于复核，主算法及复杂度见各主题的说明。上述汇总数不能替代解析证明。

## 一分钟核对两个数

下面分别得到 $1/16$ 的不可达上确界，以及固定后缀 4 个名字、所有上下文 5 个名字的最小宽度。可直接从本目录运行。

```bash
python3 -B - <<'PY'
from fractions import Fraction as F
from integers import solve
from margin import margins, obstruction, symmetric_width
A = (["1/16", "1/2", "7/16"], ["1/16", "1/16", "7/8"])
B = (["4/5", "1/5"], ["1/5", "4/5"])
d = margins([A], B)["fee"]
print(d)
assert d == F(1,16)
assert F(1,17) < obstruction([A], B, F(1,17))["gap"] < d
print(solve(12, 2, False, F(1,36))["names"], symmetric_width(12, 2, F(1,36))["names"])
PY
```

## 复核实际任务的资源跳变

下例输出 4、8 以及两道题各用 5 个名字、共同用 7 个名字。列表下标从零开始。

```bash
python3 -B - <<'PY'
from fractions import Fraction as F
from market import best_price, joint_width
d = F(1, 3*255)
print(joint_width(8, [(0, d)])["names"])
print(joint_width(8, [(F(1, 10**50), d)])["names"])
assert best_price(8, 7, "1/1000")["regret"] - (F(1, 3)+d) == F(1, 255000)
k = 5
q = F(1, 3*(2**(2*k)-1))
p = joint_width(2*k, [(0, q), (F(1, 4), 2**k*q)])
print(p["individual"], p["names"], [i+1 for i in p["hit"]])
PY
```

## 从权限和费用直接生成读者

下例使用[三档来源](PROBES.md)的 $t=1/32$。只有一个隐藏输入和一个不可写标记，写者只看是否为第一级。程序输出允许的四条读边、左右容差 $0,5/32$ 及两行读出概率 $19/32,13/32,0$ 和 $0,0,1$。数组从零开始编号。

```bash
python3 -B - <<'PY'
from fractions import Fraction as F
from margin import margins
from probes import trial, mirror
from seam import compile_reader

B = mirror('1/2')
_, q = trial('1/32')
bill = [[[[1], [2], [3]]]]
def solve(d):
    return compile_reader([[q]], [0, 1, 1], [[1, 0], [0, 1]],
                          bill, bill, box=B, margin=d)
poor, fit = solve('1/8'), solve('5/32')
assert not poor['ok'] and poor['dual']
assert fit['ok'] and margins(fit['actual'], B)['fee'] == F(5, 32)
print(fit['edges'], tuple(map(str, fit['allowance'])))
for row in fit['decoder']:
    print(*row)
PY
```

对 $d=1/8$ 的失败情形，读者行和的下界取权 $1/7$，分摊上界、价格 2 上第三格的正部下界及正部总和上界各取权 $2/7$。合并结果的每个变量系数非负，右端为 $-1/56$。[独立程序](audit_probes.py) 从费用、可见类和输入质量重建这四条约束并复核矛盾。

## 检查稀有概率的阈值

下例三行依次为 $1/10,9/64$，$1/5,1/8$，$1/3,5/48$。只有第一行超过容差 $1/8$。

```bash
python3 -B - <<'PY'
from fractions import Fraction as F
from probes import prices, trial
for rho in (F(1,10), F(1,5), F(1,3)):
    v = prices(trial('1/32'), '1/2', rho)
    assert v['unrestricted'] == F(5,32)
    print(rho, v['restricted'])
PY
```
