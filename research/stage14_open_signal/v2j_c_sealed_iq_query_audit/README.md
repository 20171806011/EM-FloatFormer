# V2-J C｜真实 Linux G2 的封存晚问：有限可读与切面碰撞

**full116 在本轮相干三段合成家族中可读；在受控双胞上，只有
power_only 和 metadata_only 有精确丢失证据。** 0 CU。
读出假设三段相干且对齐的已知中锚家族，不重建任意波形。
原 RF 场测、4B、GPU、训练和 Fresh 均未运行；历史 C 和 Stage A 未评。
保持 [基线 46d21a26](https://github.com/20171806011/EM-FloatFormer/commit/46d21a261cf10f2b3d80c20e078e7a027296a6f7)。
[预冻结](PREFREEZE.md)与[既有实验查重](PROVENANCE.md)先于新结论。

## 可以确定

| 独立检查 | 结论 |
|---|---|
| [原始真值](raw_oracle/RAW.json) | 两边源码独立构造的 12 个主测 raw page 精确对上。6 对等逐点功率、同采集 mask/元数据、符号互换；独立原始相关和支撑能确定先后与窗。有限合成家族，不是 12 套独立采集。 |
| [真实前端主批次](pilot/MAIN.json) | Linux G2 full116 每波只编码一次；12 个主例 × 21 问 = 252/252，另 2 个预注册压力例（局部增益、移一采样点）原始真值仍可解，公开读出均弃答。12 个主例共 66 对最终字节比对，无等字节；压力例未据此认证碰撞或损失。 |
| [E4 最短双胞](PAIR.json) | 首对的 full BF16 最终包逐字节不同。12 个另起的受限子进程只消费已存包和晚问/允许参考，30/30、无回退。先局部初答、再独立钟参考，不把包含查询中的候选窗当作初答定位。AB/BA 同一问逐项一致；局部证据窗相反而正确。+257 的真正偏置让各绝对窗都应改且确实改；等价重标定均不应改且未改，结合实际参考逆算局部窗也不变。 |
| [E4 诊断切面](CUTS.json) | 同一首对的两个真实诊断模式各 **593,920 B，0 字节差**，无 full encoder、源 encoder 或 W 调用。这不是从 raw FFT 或 full 内几槽推断的相等。对同一无参考“哪一个先？”问题，raw 真值相反。因此两个切面各有一个确切不可辨识见证；等权选这两例，任何只见该切面及相同晚问的读出最多 1/2 正确。 |

[联合复核](JOIN.json) 对齐实际首对、公开布局读出、B 原始答案、两个真实切面和 clock
更新判定。初答/参考前后的答案、原始证据窗、should/actual-change、按问正确及回退
见 PAIR。该读出只使用公开 raw64 格式与行字节规则，不使用私有权重逆、case 标识、
原 IQ、原始窗、真值或外部 lookup。附属 ORIGIN 不提供状态输入。物理参考只描述
时标转换：`(local,global)`；它不是另一份原始 I/Q 或时域窗答案。时标是假设的外部校准情景，不是仪器实测；
三档独立比较不是声称三个不相容时钟同时有效。

**保留预算**：同一主例只存一个 116×2560×2 = 593,920 B BF16 包；12 个审核
子进程的重复传输不算增存。每个请求的实际字节、独立参考有效字节、重复参考及
JSON 开销各列在 PAIR；公共解码代码单列，额外私有常量为 0。切面和 raw oracle
单列，不进入 full 读出。两次压力例弃答只能说明此公开行规则在相应非对齐/非同增益输入
不稳健，不能证明 full116 已丢失信息，也不支持现场可靠性或信息上限。

## 离线复核与复现

```sh
sha256sum -c SHA256SUMS
python3.12 -I -B -S join_verdict.py --encoder-scope pilot --raw-oracle raw_oracle \
  --pair PAIR.json --cuts CUTS.json | cmp - JOIN.json
(cd raw_oracle && python3.12 -B -S run.py | cmp - RAW.json)
```

实际产生 full 包见 [E1 受控同机方法](pilot/README.md)。包只作短期本机同路审核；
源码可复现，**不下载检查点，不公开生成的 raw/activation 文件**。
E4 复用一次实际 full 编码后已保留的首对，不重新编波形；仅从新进程重做读出。
`pair_audit.py --decoder pilot/sealed_decoder.py --generator pilot/cases.py --first ... --second ... --out ...`
再走 [双相 OS 保护入口](decoder_cell.py)。`cut_probe.py` 使用相同源验真参数和
`--pilot` 路径，单独渲染两个诊断 cut，严格 0 次 full encoder 调用。
先前虚拟输管的 import 拒绝及不改数值的修复见 [失败记载](ISOLATION_HISTORY.md)。

建议下一步只冻结一个**对齐或相对增益变化的公开读出**，独立给新的合成同功率双胞，
专测能否避免两种已见弃答。让原始解算、完整最终字节和晚问严格隔开；
不同字节而读不出依旧 unresolved，不扩大到 Stage A 或生产结论。
