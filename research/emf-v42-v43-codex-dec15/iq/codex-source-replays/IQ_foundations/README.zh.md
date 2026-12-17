# 首轮独立数学与合成检查

[完整证明](PROOFS.zh.md) 的第 1 节涵盖理想复 I/Q、七位至十六位构造、压缩障碍与失败例。第 2–6 节和附录分别涉及闭合状态、反馈时机、长期策略、模型失配、迟到查询和仿射子类。[混合证明](MIXING.zh.md) 和 [碰撞检查](CUTS.zh.md) 保留独立推导、人工样例和对照设计。各节的量词和预算分别适用。

## 离线检查

在本目录运行，保留断言。第一条只核清单，第二条为标准库检查，第三条覆盖全部 24 项离线测试，含 C++17 和 NumPy。

~~~bash
sha256sum -c SHA256SUMS
python3 -B code/verify.py --python-only
python3 -B code/verify.py --deep --numeric
~~~

* iq_bound、iq_frontier、iq_linear、iq_nonlinear、iq_small、iq_r2 核对高斯外包、一般与仿射下界、重叠和后验矩。
* iq_syndrome、iq_compress、iq_prefix、iq_receiver、extended_receiver、r2check 和 r2_independent.cpp 核对列构造、任意后压缩的条件下界、单母本全分支和不同模拟口径。
* structure、timing、frontier、two_round.cpp、witness、renewal、transfer 对应有限世界、多轮读出、精确见证、重置与失配界。
* crossed、cut_audit、mix_witness、split_control 的默认输入均为数学或人工构造。人工碰撞和可恢复性测试不能给真实模型计分。

## 额外公开归档比对

若已有按 code/get_public.sh 中的两个公开提交准备的本地树，使用以下命令。第一条会再加入 archive_audit 和 paired39。第二条还在临时目录中执行经过散列核对的公开历史检查程序。核对外部代码后再选择运行。建议 Python 3.12。未附外部原始归档、任何权重或私有输入。

~~~bash
python3 -B code/verify.py --source PATH_TO_COMBINED_PUBLIC_TREE --python-only
python3 -B code/verify.py --source PATH_TO_COMBINED_PUBLIC_TREE --originals --deep --numeric
~~~

code/get_public.sh 是单独保留的可选准备脚本，需要网络和 Git，参数是尚不存在的新目录。它不由默认复算入口执行。三项归档摘要来自既有公开的理论和 V17、V20、V38–V41 合成研究归档。未重新生成宿主回答，未执行 Lean 内核。

optional 中保留两份独立的汇总算术检查器，各自接受一个调用方提供的汇总 JSON 路径。没有随包提供该输入、私有汇总摘要或其标识。它们不能重放训练、宿主推理或验证原逐行数据。原 V42 审计的 UNRESOLVED 和长度兼容复算的 NO_GO 是不同口径，不能合并。

## 原始负结果和更正

* 七位表只适用于随机合同，编号 47 的模拟母本误接纳，位 0 与 254 可形成无噪声别名。十六位两次接收在首批 128 个负例中误放 4 个，编号 25、53、75、78。更大独立模拟共 131072 个母本，漏检 1143，误放 1052。频率只用于回归。iq_prefix 在一个合成旧词上跑完三档全族，仅证实该样例。
* 早期十位五次并合上界约 0.051，不能证明不可达。初版线性权重不足，省掉源端重叠修正会被小例否定。混合证明的初版奇阶导数索引错误由断言发现，现取常数项。
* 无外部时钟的条件读率 25/32 稍超目标，401/512 达标但未证明最优。迟到追加的固定肯定对照取得 16/18，未达到严格全对。
* V39 的 HARD_MAP 在 0 dB 有四个真参考为空值。原数值排序遇空失败，修正后配对保留 508 真与 2048 负，原评分保持全分母。明细和汇总模式不同，原字节不相等。现保留共享字段核对与独立汇总器回放。V41 的早期开发进程遭 SIGKILL，没有封存预测，原因未证，未并入留出。
