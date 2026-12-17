# Stage A 步级证据 v1 ｜只验证合成协议

`V2J-C-StageA/toy4-bf16-v1` 是一个**人为构造的小词表、小状态协议示例**。没有运行宿主、测量硬件、加载权重或执行历史验收。它不读取旧报告，也不能替任何旧报告补证。没有项目通过或升级路径。

```sh
sha256sum -c SHA256SUMS
python3 -I -B -S verify_v1.py < sample.json
python3 -I -B -S test_v1.py
python3 -I -B -S toy.py | cmp - sample.json
```

仅标准库，建议 Python 3.12。退出 0 表示**样例证据完整且无本地告警**，2 表示结构、隔离、链路或同分块字节门失败，3 表示证据完整但有异分块本地告警。3 不会被吞掉，结果保留具体位置。任何情况下都不能由本程序决定真实 C 通过。

## 封闭 schema

所有对象只允许列出的键。数组不得缺项。整数、布尔值与浮点值不互代。不接受重复键、非有限数、预填的相对误差、认证标签或额外阈值。输入是一个不超过 1,000,000 字节的 JSON 对象。H 表示 64 位小写十六进制 SHA-256，L 表示 8 个大端 BF16 字的 32 位小写十六进制串。摘要封条使用按键排序、紧凑分隔符的 JSON。完整机器样例见 [sample.json](sample.json)。

- 顶层 `{header,profiles}`。header 必须与 [verify_v1.py](verify_v1.py) 中 HEADER 完全相同：版本如上，scope=SYNTHETIC_CONTRACT_ONLY，real_4b=false，gpu_used=false，threshold_scope=LOCAL_HEURISTIC_ONLY，stage_C=NOT_EVALUATED，selected_arm=null，phase3a_admitted=false。
- profiles 顺序固定为 1、4、8、16 页。每项 `{pages,prefix_sha256:H,text_only:L,arms}`。前缀摘要在不同页数间互异；原始游标 n=116×pages。text_only 是无前缀的独立文本对照。
- arms 必须且仅有 AB、BA、A_text_B 三条轨迹，分别为 A→B、B→A、A→T→B。每条都是 `{root_id,prefix_sha256,root,events}`。同档三个根内容相同、分配序号不同。每个测点另要求独立同分块重演根，全部 12+48 个根的序号是互异正整数。序号是采集端的分配世代，不是可能重复使用的内存地址。
- A 与 B 各有 ask、decode 两个事件；T 是单独插入的 text 事件。各轨迹严格为 4、4、5 个事件。普通事件为 `{q,phase,tokens,before,after,parent,cursor,fresh_root_id,fresh_root,isolation,states,logits}`。A 的输入为 [1,3]，B 为 [1,4,5]。decode 只能使用该问增量 logits 的 argmax 单元素列表，重演用同一 token，不比较自由发散序列。ask 的 parent 是根封条，decode 的 parent 是前一测点增量状态封条；cursor 为前一游标加输入长度。fresh_root 内容等于初始根封条。isolation 必须为 `{"checked":8,"shared_storage":0,"shared_objects":0}`，表示采集器已检查当前分支与根、重演分支及保留兄弟之间的对象和底层存储隔离。
- text 事件为 `{q:"T",phase:"text",tokens:[6,2],before,after,parent:null,cursor:2,text_logits:L}`，输出必须与 text_only 字节相同。它不复用被测前缀。
- before 和 after 均为完整封条表，始终要有 root。每完成一个分支，再把其 decode 终态封条以 A 或 B 为键加入保留集。下一事件开始和结束都要复核，干扰事件也不例外。因此 A 污染根、B 恢复根，或先污染再恢复已完成兄弟，都不能靠最终快照过关。两次观测**之间**发生又被消除的变化无法靠边界快照排除。
- root 与 states 严格包含八键：第 0、1、2 层各 `i.conv` 和 `i.recurrent`，以及 `3.keys`、`3.values`。每个根状态是 `[cursor,count,H]`，测点状态是 `[cursor,count,H_inc,H_fresh,H_whole,[R,A,E,D]]`，不能用 null、只给名称或临时填充。封条为八个键映射到各自前三项后的 SHA-256。这里的合成状态是小端 FP32；conv/recurrent 每个两标量，cursor 是主流程附带的全局位置，不冒充原生独立游标；K/V 各一标量每位置，长度必须等于游标。相同比较项共用所列几何约束。
- logits 仅有 `{inc:L,fresh:L,whole:L,cacheless:L}`。inc 是分支增量，fresh 是另建根且同分块的独立重演，whole 是整段重算，cacheless 是整段禁缓存重算。inc 与 fresh、whole 与 cacheless 必须各自逐字节相同。每键状态的 H_inc 与 H_fresh 也必须相同。三条轨迹的同一问同一步的状态和 logits 证据必须逐项相同；不同分块的 inc 与 whole 则按下面的本地数值门单独检查。

## 重算与边界

给定整段参考 x 和增量值 y，四个充分统计量为 R=Σx²，A=Σy²，E=Σ(x−y)²，D=max|x−y|。logits 从原始 BF16 字独立解码并以双精度求和；状态只上报四个有限、非负浮点统计量及摘要，复核范数三角关系和 D²≤E≤count×D²（统计浮点一致性容差 1e−12，不放宽字节门）。状态同摘要却报非零误差会被拒绝。

- 相对 L2=√E/√R，余弦=(R+A−E)/(2√R√A)，参考 RMS=√(R/count)。只作本地报警的三条线分别为 logits ≤1/32、≥0.999、D/RMS≤0.5；状态 ≤1/16、≥0.998、D/RMS≤1。参考 RMS 低于 2⁻¹⁶ 时幅值条件改为 D≤2⁻¹⁶。logits 另须 argmax 相同；平局取较小 ID。这不是预注册标准。
- 严格间距证书只在参考第一与第二分之差**大于** 2D 时成立，等于也不算。只将 AB 的 16 个独立位置计入主摘要；BA 和干扰轨迹仅作重复性对照，不计为新样本。示例中 16 个 argmax 相同、12 对 logits 字节相同、仅 8 个有严格证书。这个设计刻意区分三种说法。
- `local_alerts` 每项为 [页数,轨迹,问题,阶段,状态告警键列表,logits是否告警]。本例共复核 48 个有状态事件、384 个状态行和 4 个独立文本干扰事件。12 项测试包含逐个删除所有 48 个测点的输入、首尾污染抵消、兄弟污染抵消、缺 K/V、递归、游标、状态统计和共享存储、同分块正负零差、跨分块超限及阈值冒名。

**信任边界。** 摘要、分配世代、未共享计数和状态统计量来自采集端。仅凭回执不能证明运行器真的分配了不同内存，也不能从摘要重建状态张量。真实系统须由受信采集器在现场记录完整键集、形状、游标、隔离、每步输入与输出，并把记录绑定到独立封存的执行清单。本版仅为合成小词表保留原始字节。将来真实版可在受信端私下复算并独立绑定每步的 top-2、双方 argmax、R/A/E/D、字节摘要与采集位置；**不要求公开真实模型 logits**，也不能直接拿本版四层几何核验真实宿主。


全部实测与摘要必须来自受信执行器。原型只能验证所提供记录的结构与内部一致性，不能证明模型实际运行过，也不能证明记录没有被伪造。
