# 精确 55：复现说明

## 不需要 Lean 的复算

在本目录使用 Python 3.10 或更新版，不用第三方包，不联网，不用 GPU：

```bash
python3 -B verify.py --cpu
python3 -I -B exact.py
python3 -I -B exact.py --mesh  | cmp - records/mesh.csv
python3 -I -B exact.py --cells | cmp - records/cells.csv
```

第一项核全部本地清单、25 条已存公理报告和两张完整表，**不代表重新运行了内核**。后面三项可分别看汇总或逐字节比较。`exact.py` 从分数、倍增和闭端点评分独立构造。它不导入 Lean 或父包代码，既不拿有限样本证明所有精度档，也不重放原始两次噪声核。

## 固定输入与工具链

| 目录或环境变量 | 版本和 SHA-256 |
|---|---|
| `MIRROR_DIR`，默认同级 `causal-two-read-mirror-axes` | [8e3ae2ab](https://github.com/20171806011/EM-FloatFormer/tree/8e3ae2abec299d3f35b4379e37d5d5b8c902a6c3/research/causal-two-read-mirror-axes)，清单 `0403e47b53deca15773d03c1384443f47ad0f3db0c19707d217a5b402076c8b6` |
| `TWO_BASE`，默认同级 `causal-two-read-feedback` | [33c9b084](https://github.com/20171806011/EM-FloatFormer/tree/33c9b08414ff2a775ddeadb9b19aced7c37ad72e/research/causal-two-read-feedback)，清单 `32d861cdd8531b82e756011965fabc0d4538711ce0e17c45247913a2e95b9b01` |
| `M2_TOOLS/lean-4.36.0-linux/bin` 或 PATH | Lean 4.36.0，Linux x86_64，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| `MATHLIB_ROOT`，默认 `M2_TOOLS/mathlib4` | 已构建；`lake-manifest.json` 摘要 `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5` |

父包同级目录不在固定版本时，请将上述变量指向相应提交的目录。所有 Lean 编译在单独临时目录完成，原包只读。

## 公开合并源路径

```bash
M2_TOOLS=/path/to/m2-tools python3 -B verify.py --grouped
```

递归按 `TwoTypicalRates` 原导入顺序核查并编译 109 个合并父模块，再编译 `ImportAxes`、`MirrorAxes` 和 `Mirror55`，对后两个模块执行 `leanchecker`。输出须与两包各自公理和内核回执逐字节相同。此轮只检查了 109 个文件的导入顺序及指纹，**未再全编 109 个父模块**。

## 本轮实际走的缓存路径

```bash
M2_TOOLS=/path/to/m2-tools FRAGMENT_CACHE=/path/to/cache \
  python3 -B verify.py --fragments
```

此路径需要原始分片，`FRAGMENT_CACHE/unmerged/` 中为源码，缓存根目录已有相应 olean。按原父包 `records/sources.tsv` 核查 `TypicalRates` 递归依赖的 724 份分片源文件指纹和 olean 存在性。在临时目录中，`ImportAxes.lean` 用一行 `import TypicalRates` 代替公开合并入口 `import TwoTypicalRates`，其余两个模块均原样使用。此核查不证明既有 olean 的来源，也不是父包全树从零编译。

实际单线程命令（退出 0）：

```text
lean --version
lean -j1 -t0 -DwarningAsError=true -o ImportAxes.olean ImportAxes.lean
lean -j1 -t0 -DwarningAsError=true -o MirrorAxes.olean MirrorAxes.lean
leanchecker -v MirrorAxes
lean -j1 -t0 -DwarningAsError=true -o Mirror55.olean Mirror55.lean
leanchecker -v Mirror55
```

[Mirror55.lean](Mirror55.lean) 为唯一新增 Lean 模块。25 个具名声明包括辅助引理，不是 25 个独立科学结论。允许公理限 `propext`、`Classical.choice`、`Quot.sound`；`scan` 的证明由 `decide +kernel` 给出，未用 `native_decide`。`-t0` 不是「没有数学公理」。同一文件中的 `price_iff` 和 `exact_price` 已检查到父包定义的在线控制器及其容量，不止检查整数表。README 中不枚举的二进制替代证明、CSV 逐行数据和二进制位数解读不计入 25 条声明。
