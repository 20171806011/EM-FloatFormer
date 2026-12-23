# R304 反例与结构证书目录

本目录均为独立实现。原始参数矩形见相邻 original 目录，相关证明须先确立该矩形确实包住交点。所有命令在本目录运行，用 Python 3.10+，保留断言。交付时不需要任何编译产物。每个 *.log 都是对应运行的原始标准输出。

| 文档 | 程序与结果 | 范围及运行方法 |
|---|---|---|
| SEARCH.md | five.py、five.cpp、five.log | 所有 5+5 两读及合法次优值。执行 python3 five.py，需支持 unsigned __int128 的 C++17，支持的 x86 环境可加 --native。 |
| SIX.md | six.py、six.cpp、six.log | 每侧六位的完整自适应两读，反向无限制。执行 python3 -B six.py --jobs 2 --parts 48，需 C++17，支持的 x86 环境可加 --native。 |
| FIRST.md | first.py、first.log、activation.py | 执行 python3 -B first.py，标准库。配对首问、两支可任意换址取正负，配对外没有互读二环。 |
| ONLINE.md | online.py、online.log、activation.py | 执行 python3 -B online.py，标准库。任意自适应两读且可能两跳返回的点占比至多 14.464% 的严格界。 |
| ACTIVATION.md | activation.py、activation.log | 执行 python3 -B activation.py，标准库。无互读边的正文字合取，输入数任意。 |
| POSITIVE.md | positive.py、positive.log、activation.py | 执行 python3 -B positive.py，标准库。双向正文字合取至多两读，允许互读与地址任意复用，取等仅 P/A。 |
| SEARCH.md | star.py、star.log | 执行 python3 star.py --all，标准库。公共控制位的受限星形证书，附诊断性放松。相邻目录 hub.py 也调用此模块。 |
| SEARCH.md | cycle.py、cycle.log | 执行 python3 cycle.py，标准库。两侧合并的无向支持图在各强连通分量内度至多二的任意路径与偶环。另见下述更强单侧证书。 |
| SEARCH.md | scc.cpp、scc_runs.py、scc_0.log、scc_1.log、check_scc.py、check_scc.log | 双向合法启发式搜索已结束。执行 python3 check_scc.py，整数重构并复核 160 个入选者。全新搜索可将源文件复制到空目录后执行 python3 scc_runs.py 0 与 python3 scc_runs.py 1，需 C++17。既有记录自动跳过。 |
| INCIDENCE.md | incidence.py、incidence.cpp、incidence.log | 执行 python3 incidence.py，需支持 unsigned __int128 的 C++17。单侧读法的二分依赖图最大度二，任意长路径与偶环，反向不设限制。2 至 5 的短环另用 five.py。 |
| FOREST.md | forest.py、forest.json、forest.log、forest_full.py、forest_full.cpp、forest_full.json、forest_full.log | 执行 python3 -B forest_full.py，需支持 unsigned __int128 的 C++17。覆盖单侧任意自适应森林且输入度至多三，反向不设限制。仅复核至多两个子输入的局部步骤可用标准库执行 python3 -B forest.py。可选 forest_coeffs.py 用 NumPy 与 SciPy 重求支配系数，非核验所需。 |
| CUTS.md | cuts.py、cuts.json、cuts.log | 在 forest_full.py 通过后执行 python3 -B cuts.py。处理能沿若干度二路径切成森林的任意多圈结构。可选 cuts_coeffs.py 需要 NumPy 和 SciPy。 |
| CUTS.md 第五节 | decor.py、decor.json、decor.log | 在 cuts.py 通过后执行 python3 -B decor.py。路径上允许每个输入附加一元输出。另以此法复核单侧所有路径与环的严格界。可选 decor_coeffs.py 需要 NumPy 和 SciPy。 |

启发式搜索用于找反例。即使所有候选都逐项验证过，也不能据此推出完整猜想。
