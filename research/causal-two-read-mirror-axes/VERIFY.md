# 核验边界与最短命令

父包：EM-FloatFormer [33c9b08414ff2a775ddeadb9b19aced7c37ad72e / research/causal-two-read-feedback](https://github.com/20171806011/EM-FloatFormer/tree/33c9b08414ff2a775ddeadb9b19aced7c37ad72e/research/causal-two-read-feedback)。父包 `SHA256SUMS` 的 SHA-256 固定为 `32d861cdd8531b82e756011965fabc0d4538711ce0e17c45247913a2e95b9b01`。

## 复算

在附录目录运行。仅精确算术、清单和既有公理记录，不调用 Lean：

```bash
python3 -B check.py --cpu
```

若作为同级目录的父包已是上述版本，默认 `TWO_BASE=../causal-two-read-feedback`。从合并源码独立重建所需导入闭包，另需父包同版本的 Lean 4.36.0 与已构建 Mathlib：

```bash
M2_TOOLS=/path/to/m2-tools python3 -B check.py
```

不需重建全部 115 组。直接父模块是 `TwoTypicalRates`，其原样传递导入闭包（包含自身）为 [109 组](parent.txt)，这是**不拆组、不改 import** 的闭包，不是证明依赖最小化的断言。若仓库本地已含固定提交，以下从 git 对象只提取必需的 109 个源码和父包摘要；不切换分支、不覆盖工作区：

```bash
rev=33c9b08414ff2a775ddeadb9b19aced7c37ad72e
export TWO_BASE="$(mktemp -d)"
while IFS= read -r name; do
  git show "$rev:research/causal-two-read-feedback/$name" > "$TWO_BASE/$name" || exit 1
done < <(cat parent.txt; echo SHA256SUMS)
python3 -B check.py --list | cmp parent.txt -
M2_TOOLS=/path/to/m2-tools python3 -B check.py
```

工具根目录包含 `lean-4.36.0-linux/bin` 和 `mathlib4/.lake/build/lib/lean`；也可单独提供工具链 PATH 和 `MATHLIB_ROOT`。工具链提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 的 `lake-manifest.json` SHA-256 为 `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`。脚本不下载任何依赖。

## 此轮实际执行

新源码只有 [MirrorAxes.lean](MirrorAxes.lean)。公共入口 [ImportAxes.lean](ImportAxes.lean) 只有一行 `import TwoTypicalRates`。为避免重编旧包，此轮用父包合并前已编译的同源片段作为基础。临时目录中唯一不同的文件是入口，一行 `import TypicalRates`。按父包 `records/sources.tsv` 递归核了 724 份原片段的文本 SHA-256，并确认相应 olean 存在。这不是对旧缓存二进制本身的来源证明。**本次并未重跑 109 组合并源码，也没有运行整个依赖树的 fresh replay。** 父包本身有独立的[全案记录](https://github.com/20171806011/EM-FloatFormer/blob/33c9b08414ff2a775ddeadb9b19aced7c37ad72e/research/causal-two-read-feedback/AUDIT.md)。

```bash
# 仅对持有父包原片段缓存的环境；unmerged/ 中是原文，顶层是既有 olean
TWO_BASE=/path/to/full-parent FRAGMENT_CACHE=/path/to/cache M2_TOOLS=/path/to/m2-tools python3 -B check.py --fragments
```

内部实际命令（均退出 0）：

```text
lean --version
lean -j1 -t0 -DwarningAsError=true -o ImportAxes.olean ImportAxes.lean
lean -j1 -t0 -DwarningAsError=true -o MirrorAxes.olean MirrorAxes.lean
leanchecker -v MirrorAxes
```

[58 条具名定理的逐项公理输出](records/axioms.txt)和[单模块内核重放](records/checker.txt)均与保存记录逐字节一致。允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`；没有自加公理、跳过证明或采用 `native_decide`。`-t0` 是内核信任设置，不意味不使用上述数学公理。58 是包含局部引理的数量，不是 58 项独立研究结果。

[精确回放](exact.py) 用 Python 标准库 Fraction，结果比对 [records/exact.json](records/exact.json)。1,575 组有限轨道碰撞中有 714 组是非对称低成本见证、27 组仅差型分母不够；另以一条长 54 的非恒等有理轨道检查和型碰撞。35 张逐名可达的表在 175 个偏移条件下核验 1,050 个端点，包括窗外 70 个不能沿用原表的反例。不把端点回放等同于潜变量核枚举；也不据此宣称任何非零给定偏移具有极限 3。

关键定理和适用范围见 [主表](README.md)。部分三阶归一化计算与早先固定根切片相同，此处直接依赖父包，未导入该切片。显式接线的偏移无关性、有限窗口与极限的量词组合、[解析弧推论](ARCS.md) 和 [有效选点](EFFECTIVE.md) 是书面证明，不计入上述核验。未访问真实实验数据、宿主或 GPU。
