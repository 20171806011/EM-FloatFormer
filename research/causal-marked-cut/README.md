# 四个名字，十二条写入边

**Sharp marked-entry arity for a one-flip cut.** With four physical names,
two suffixes can pass the same simultaneous entry tests of every order under
free entry remapping, and the same one-flip tests of every order through
eleven. The twelfth test entry separates them. Twelve is also sufficient
for arbitrary finite clocked suffixes on the square. The obstruction survives
redesigning the whole prefix from reset and mixing whole programs in advance.

两位寄存器有四个物理字，旧字每次可以原地不动，或改两位中的任意一位。**检验整张四行表仍不够。** 还要知道“从哪里要写到这行”。这里有四个出发点、每点三种合法写法，恰有十二条有向边，含四个自环。

| 同一对带噪器件，比较联合阈值测试 | 能否区分？ |
|---|---|
| 入口可任意写，末写仍限一位，任意多个入口 | 不能 |
| 入口、末写都限一位，每个入口标明起始物理字，至多 11 项 | 不能 |
| 两处都限一位，12 项同时考核 | **可以** |
| 仅放开末写，入口仍限一位，任意多个入口 | 不能 |

这些是**双向、对所有阈值**的结论，对确定性和免费公开预混分别成立。不是拿两台只测过一次的设备比较均值。也没有禁止别名、固定输出码表或强制某一历史写到某个指定位置。

从全零起再接一个实际可执行的相同前缀，前两拍收到两个独立公平比特，第三拍收到三值符号。题目取决于这三拍。第四拍只有一次带噪读数，交出预测前还得写回。允许两边分别重做**全部**写入、寻址和解码：

| 最优错误率 | G | F | 差值 |
|---|---:|---:|---:|
| 12 个前缀等概率，确定或公开 | 13/14 | 937/1008 | 1/1008 |
| 最坏前缀，确定 | 13/14 | 79/84 | 1/84 |
| 最坏前缀，公开预混 | 13/14 | 937/1008 | 1/1008 |

四个旧字若有人共用，某些后续动作就选不对；如果各占一个，任意两种意图合起来都可能从**全部四处**触发。F 能给一对意图做一个共用的最优响应，但受末写限制，这个响应只能装在一个位置。某一个出发点去不了这个位置。漏测一条边就可以把唯一冲突移到漏测处。

- [切口判据](CUT.md)：任意有限写关系的边上界、局部组装、公开预混、两位特例的截断配对判据。
- [严格正噪声与精确阶数](TWELVE.md)：两台传感器的全部动作，为什么次优程序也在替换结论以内；为什么没有任何程序能通过第十二项。
- [从零起的独立检验](RESET.md)：前缀自己编码，仍然有上表的不可消除差距。
- [核验范围和命令](VERIFY.md)、[Lean](Marked.lean)、[公理记录](records/axioms.txt)、[CPU](exact.py)、[精确结果](records/exact.json)。

本包连接此前的[共用更新](https://github.com/20171806011/EM-FloatFormer/tree/d293209b3259a27d87943da6a7e2c9efec58b38b/research/causal-shared-update)与[每拍一位](https://github.com/20171806011/EM-FloatFormer/tree/23c275e9325541431c4465fe1f0611e026ae2411/research/causal-one-flip)。
[共用更新](https://github.com/20171806011/EM-FloatFormer/blob/d293209b3259a27d87943da6a7e2c9efec58b38b/research/causal-shared-update/BANKS.md)里最后一次入口写入可自由重定向；[低阶近似](https://github.com/20171806011/EM-FloatFormer/tree/57447aa3ccb50856714c1e5eaea0bda37dd72849/research/causal-rank-order)沿用了这点。
这里改的是**可替换性的检验阶数**，不是再举一对最小位宽不同的预测器。两侧都用两位，约束的是每一次实际写。只有两位时证明边数上界最优；不是对所有位宽的尖锐性断言，不声称传感器字母数最小或文献首创。有限合成模型，无真实仪器、能耗、计费或模型实测。
