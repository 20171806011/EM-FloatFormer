# 未编号研究工作稿

[总索引](../README.md) · [按编号查证书](../REPRODUCE.md) · [本目录复算日志](../records/working.txt)

这些是已有研究记录中未单独编号的材料。按问题整理文字、条件和代码，不延续增补编号。它们不改变[增补 51](../supplements/51.md)的一般下界。每个检查器只核对相应有限表、数值不等式或整数证书，组合证明仍需阅读工作稿。

| 研究对象 | 适用条件或限制 | 检查器 |
|---|---|---|
| [环形分段](RINGS.md) | 指定出口的小段、单边星段。大段结论只排除全体合法图中按总位数最小的反例带有至少 18 个这种段 | [小段](small_ring.py) · [最小反例](ring18.py) |
| [控制位读取小分量](SHORT_COMPONENTS.md) | 所选每个分量至多两扇输出门。多控制版本另有不交和三色条件 | [两套测试](short_components.py) |
| [两个正单组共用一个负输入](SHARED.md) | 九次矩版本限制反向预测的可用目标，反馈版本要求真实两读树 | [九次矩](shared_moment.py) · [反馈](shared_pair.py) |
| [第二扇门也读负输入](SECOND_GATE.md) | 普通输入和控制输入分别处理。两种费用没有直接混用的证明 | [普通输入的 97 行乘子](ordinary_a.py) · [交叠与同一控制](ordinary_overlap.py) · [高复用输入](high_a.py) |

## 复算

在 [R304 目录](../README.md)下执行，保留 Python 断言。小段和小分量程序使用 NumPy 的 64 位整数。其余程序只需标准库。

```bash
python3 -B working/ring18.py
python3 -B working/small_ring.py
python3 -B working/short_components.py
python3 -B working/shared_moment.py
python3 -B working/shared_pair.py
python3 -B working/ordinary_a.py
python3 -B working/ordinary_overlap.py
python3 -B working/high_a.py
```

普通输入表使用已留存的压缩检查器解压原文，保留原始 0.99993 断言。若要核对工作稿所列 0.99988，可直接执行下面的内存复查。

```bash
python3 -B - <<'PY'
from pathlib import Path
p = Path("working/ordinary_a.py")
s = p.read_text(encoding="utf-8")
assert s.count('cost<F(".99993")') == 1
s = s.replace('cost<F(".99993")', 'cost<F(".99988")')
exec(compile(s, str(p), "exec"))
PY
```

## 未决边界

[增补 59](../supplements/59.md)处理的换址门有一个私有普通输入，另有两门闭合的情形。两个普通输入分别与其他门共享时，现有工作没有得到通用收缩界。小分量的三色限制也未消除。未保存完整数表的试探性优化不计作数值证书。没有由这些工作稿得到合法的全局严格反例或一般等号证明。
