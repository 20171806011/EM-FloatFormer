# R304 证据附录　每侧七位的 256 份穷举记录

[总索引](../README.md) · [复算指南](../REPRODUCE.md) · [主稿](../MANUSCRIPT.md)

**程序**　[seven_digest.py](../repro/search/seven_digest.py)

复算目录为 [repro/search](../repro/search)。 代码块已拆成同名源文件，所附命令可直接使用这些文件。

**全分片审计通过。** 以下是七位整数内核的完整输出记录，按分片编号重排。包含 256 条 `total` 和 6 条 `candidate`。每个候选在对应分片总数之前。反向放宽为不受限的整行函数。

完整代码块已按 UTF-8、LF 换行保存为 `search/seven-full.log`。末行后有一个 LF。到 `search/` 运行下列第一条命令即可核验计数、完整性与留存者结构。第二条从源码重新计算，不读取旧结果。

```bash
python3 -B seven.py --check-log seven-full.log
python3 -B seven.py --jobs 2 --parts 256 > seven-new.log
```

多线程输出的行序可能不同。以下脚本把新输出按完整分片排序，再与下列原始记录的 SHA-256 比较。请在 `search/` 中运行。

完整源码见 [seven_digest.py](../repro/search/seven_digest.py)。

### 完整审计结果

```text
raw labelled prefix/suffix hits by number of AND blocks {3: 1, 0: 1, 1: 3, 2: 1}
canonical prefixes length 3 and 4 11388 910518 labelled length-4 multisets 3400758530
length-4 retained 894068 length-5 tested 94180277 retained 60117767
length-6 tested 4210402992 retained 902214123 paired extension retained 491356569
length-7 tested 6826653622 directly evaluated 1242892 finalists 6
zero-preserving length-7 multisets 2521748829261662 orbit count 507185296824
PASS. Only disjoint paired copies and double ANDs survive.
```

### 完整分片记录

完整原始记录见 [seven-full.log](../repro/search/seven-full.log)，共 24,172 字节。
