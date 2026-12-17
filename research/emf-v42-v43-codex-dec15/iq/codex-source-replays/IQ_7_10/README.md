# 7 位与 10 位下界的独立交接

仅复核两个排除命题。文件不含模型、私有波形、原生答复或审计数据。离线 CPU，Python 3.9 以上标准库，推荐 3.12。请保留断言。

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B audit.py
python3 -I -B replay.py
~~~

第一项核对文件清单。第二项是一份可以单独拷走的独立数值检查。第三项重跑独立检查及原稿四项输出，逐字节比较 expected。无需连接任何仓库。

* [证明关键段](proof.zh.md) 含原稿第 1.10 和 1.7 节，以及随机化量词、重叠扣账和反例说明。代码目录名 code 是原稿相对路径，在本包对应 original。
* [audit.py](audit.py) 不导入原稿。用有理数泰勒积分直接包住高斯上尾，按单比特、双比特非零字符数枚举谱，逐项验证二阶矩阵半正定性，另核十位局部图与反例。
* [iq_nonlinear.py](original/iq_nonlinear.py) 核对 7 位的任意编码证明。[iq_linear.py](original/iq_linear.py) 仅核对早先的二元仿射版本。两者逻辑独立。
* [iq_small.py](original/iq_small.py) 复核遗漏源端扣账的失败。[iq_frontier.py](original/iq_frontier.py) 的 dual_certificate() 对应 10 位证明，输出见 [joint](expected/iq_frontier.json) 字段。iq_bound.py 是原数值依赖。

**证书边界。** 这是解析证明与有限算术核对。代码没有枚举所有可测程序，也没有运行形式化证明内核。任意编码的量词来自解析放宽、似然换测度和谱界。计费的是旧记录关闭时的状态个数及每个参考分支完整观测次数硬上限。

原程序位于 original，四个原始 JSON 在 expected。公开版可与相邻的 IQ_foundations/code、IQ_foundations/results 逐字节核对。
