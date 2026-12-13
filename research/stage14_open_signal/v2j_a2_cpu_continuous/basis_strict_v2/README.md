# A2 二号旁证｜固定列拼接的反向检查

二号版保留一号版的核对，另外阻断一种确定的矛盾：三份构造输入中任一份的规范字节摘要不同，拼接结果的规范字节摘要却相同。报告 `INIT_FIXED_COLUMN_SPLIT`，退出 2，不指认跨平台首差或根因。原 A2 和一号旁证均未改写。

## 为什么这条可以反推

本记录限定 [joint 路径](https://github.com/20171806011/EM-FloatFormer/blob/1619bded35762e98aa66f8712908e0dc6be211cf/research/stage14_open_signal/phase2_relational_encoder.py#L933-L945)，按列依次拼接 `q_r, q_s, q_m`。三者均为 2560 行，列宽 307、271、64，合计 642。固定 CPU、小端 FP32、无头、逐行连续的摘要契约下，第 i 行的 2,568 个字节依次分为以下三个半开区间：

- [0, 1,228)：q_r；
- [1,228, 2,312)：q_s；
- [2,312, 2,568)：q_m。

对每一行切片、按行依次还原同一分量，即可从**完整规范字节**唯一恢复三份输入。原张量物理步幅允许不同。这里不是把三份摘要相加，不是把三份矩阵整块首尾相接，更不是从摘要反演张量。沿用 SHA-256 无碰撞的完整性假设，固定分量摘要全部相同当且仅当固定拼接摘要相同。该判断只针对取证记录中的固定契约；不能从被截取的补空间反推完整 Q。

## 明确不反推的情形

若 Q 的摘要变了，但列符号和校正后 Q 的摘要均未变，二号版只标记 `inverse_q_sign_pattern_unresolved=true`。目前无法核实双方逐线程使用相同的 IEEE 浮点控制状态、均关闭次正规数输入视零（DAZ）和结果冲零（FTZ）。未验证这项前提，便不把乘 ±1 的逆向映射作为阻断条件，也不据此推断存在次正规数或浮点模式差异。原有前向规则仍是保守的同条件可比性检查，不证明环境相同。严格复核器也不要求相同输入在不同平台上得到逐位相同的 QR 或 GEMM 结果。

## 只读复核

在本目录执行。ORIGINAL 指向未改动的 A2 原包，STRICT_V1 指向独立一号旁证。仅负控回放需一号目录，且在核验清单后才导入其纯标准库比较器。常规二号复核不执行原包中的程序。

```sh
sha256sum -c SHA256SUMS
python -I -B -S strict_compare.py --release "$ORIGINAL"
python -I -B -S test_strict.py --release "$ORIGINAL" -v
python -I -B -S replay_split.py "$ORIGINAL" "$STRICT_V1"
```

47 个测试全部通过。[三个反例](split_controls.json) 只改动内存中的一个分量摘要，原一号比较器均接收，二号均阻断。另有分量与拼接同时变化、物理步幅变化、缺少浮点控制旁证等对照。所有测试均为记录层检查，不读取权重，不计算张量，不联网。

若另有已授权且独立核验过的对端记录，给 `strict_compare.py` 追加 `--other "$PEER_RESULT_JSON" --other-sha256 "$PEER_SHA256"`，仅接受完整 result 对象。无对端返回 `MISSING_SECOND_TRACE`，元数据相容返回 `CONSISTENT_METADATA_ONLY`，两者退出码均为 0；无效或不相容记录退出 2。元数据相容不能证明对端身份、守卫或数值正确。没有 Windows 阶段证据，原 R5 仍是 `ADMISSION_BLOCKED / NO_GO`，原因未知。

