# A2 严格旁证复核器

**此目录只核对记录是否可比，不验证张量的数值正确性。** 原 A2 目录和 R5 结论均未改写。原 A2 的 SHA256SUMS 固定为 `4d61988eb1f0f524da7fc8010d85cc81e3c0ba36ca9a3a2e073dc7a31a09f5b4`。复核器把原目录当作只读材料，先核验清单与其 12 项文件，再以受绑定的 Linux 记录对照另一份完整 `result` 对象。只用 Python 标准库，不读取权重、不导入 Torch、不运行拟合。

## 为什么要加这一步

[已复现的反例](reproduced_gaps.json) 只改动内存里的元数据，没有产生新张量或模拟 Windows 结果。

|在 Linux 记录副本中只改一项|冻结版 compare.py|严格复核器|
|---|---|---|
|R 和 diag(R) 摘要不变，精确零计数从 0 改为 1|视为没有阶段差异|阻断：DIAGONAL_TO_EXACT_ZERO_COUNT|
|Q 和列符号摘要不变，单独替换校正后的 Q 摘要|把校正后的 Q 列为正常首差|阻断：Q_AND_SIGN_TO_CORRECTED_Q|

两项均返回 `BLOCKED_INCOMPATIBLE_EVIDENCE`，退出 2，首差为 null。不得把旧比较器对这两项的接受当作可用证据。原包的测试仍只描述原版行为；对后续记录应追加本复核，取更严格的结论。

## 约束与限度

- 先检查来源、三个候选的实际加载分支、反序列化次序、形状、dtype、步幅、对角视图、连续输出和原函数摘要的内部关联。与本次实际加载路线不同的记录不进入同条件比较。
- R 字节一致应得到同一对角视图摘要。R 或对角摘要一致时，精确零计数、符号摘要及正负计数都须相容。同一符号向量的正负计数必须一致；**只有符号相同不能推出零计数相同**。正负计数相同也不能推出每列符号相同。
- 在相同有限 FP32 逐元素语义前提下，相同 Q 和相同 ±1 列符号应得到相同校正 Q。构造阶段另核对拼接、补空间切片、初始符号和初始列校正。被加载覆盖的构造差异不作为有效输入的首差。
- 以上是严格的可比性条件。没有原始张量、浮点控制状态或受独立认证的对端环境，不能断言哪份记录有误，更不能由不相容推出伪造、舍入、符号、库或硬件原因。若机器对次正规数等采用不同处理，同样需要先停下核查，不按正常差异归因。
- 不要求相同输入在不同平台上得到逐位相同的 QR 或矩阵乘法结果。若这两处有摘要差异，只报告可观测组，不判定原因和误差幅度。摘要相容不等于所有数值已复核，也不能验证对端平台身份或原生守卫。协调改写的多项摘要可能无法检出。
- 当前没有 Windows 分阶段记录。[无对端回执](no_peer.json) 为 `MISSING_SECOND_TRACE`，原因未知，`ADMISSION_BLOCKED / NO_GO` 不变。

## 离线运行

在此目录执行，`ORIGINAL` 是未改动的原 A2 目录。脚本不写出文件。负控回放会在验证清单和文件集合后导入原比较器；独立复核器本身不执行原目录中的代码。

```sh
sha256sum -c SHA256SUMS
python -I -B -S strict_compare.py --release "$ORIGINAL"
python -I -B -S replay_controls.py "$ORIGINAL"
python -I -B -S test_strict.py --release "$ORIGINAL" -v
```

37 个单元测试包括上述反例、格式与指纹绑定、计数与视图关系、构造器旁证，以及允许 QR、GEMM 差异的正对照。若另有已核来源、已获授权的受控记录，传入其 `result` 字段单独序列化的 UTF-8 JSON 文件及独立确认的 SHA-256。不能只传末值；不要传检查点或完整执行日志。

```sh
python -I -B -S strict_compare.py --release "$ORIGINAL" \
  --other "$PEER_RESULT_JSON" --other-sha256 "$PEER_SHA256"
```

退出 0 分为 **没有第二份记录** 和 **仅元数据相容** 两种状态，应读取 `status`；两者都不代表准入。无效、未绑定或冲突记录均退出 2。所有结果保留 `cause=UNKNOWN`、`numerical_correctness_attested=false` 和 `new_admission=false`。

