# 结项复跑记录 · 2026-12-13 UTC

使用 Python 3.12 和隔离的本地副本，保留源文件不变。公开两份输入归档清单均逐项验证；顶级清单摘要如下。

| 归档 | SHA-256 of SHA256SUMS |
|---|---|
| A guarded archive | `052e12ed12a926e592742482b1058bd2b91118df7fd35a595118e80d7aee2790` |
| A2 CPU continuous | `bc9029a366c045d089cc091885b0436765bece729d9e4d0f7725407e95389c81` |

## 实际复跑

1. 用 [v2j_archive_replay 的核验器及 pins](https://github.com/20171806011/EM-FloatFormer/tree/c6f97f0b75eb95e6854ab09ccb8432da3a66ad92/research/stage14_open_signal/v2j_archive_replay) 仅按字节计算四份私有缓存 SHA-256，不加载张量：`CHECKPOINTS_VERIFIED 4/4`，退出 0。
2. 2C 初次将公开轻量归档直接当执行副本，守卫按设计拒绝：`extra/missing detached source or bytecode`。补回已锁定的 `src/`、六份 `history/`、`A_protocol.md` 后，守卫逐项核验原输入指纹。没有关闭检查、改冻结文件或运行拟合。
3. 在已组装的 2C 副本运行 `OPENBLAS_NUM_THREADS=1 python3.12 -B test_v2j_runner.py history`；在统计包运行 `OPENBLAS_NUM_THREADS=1 python3.12 -B test_v2j_delta.py HISTORY`。2C 47 项、统计 15 项，均退出 0。测试只读取已固定旧档或用内存夹具。没有复跑 Linux 实际 R5 准入；其原始阴性结果另已归档。
4. 从 A2 根目录执行下列公开命令。基底 29 项、准入 38 项、基底严格 v1 37 项、准入严格 26 项、基底严格 v2 47 项；几何 `exact.json` 逐字节复现，含 44 个非对易有理案例。严格侧车明确返回 `MISSING_SECOND_TRACE`；退出 0 表示核验器遵守护栏，不表示提出了新的通过回执。

```sh
root=$(pwd -P)
(cd basis && python3.12 -I -B -S test_compare.py)
(cd admission && python3.12 -I -B -S verify_a2.py synthetic_parity.json && python3.12 -I -B -S test_offline.py)
(cd geometry && python3.12 -I -B -S verify.py)
(cd basis_strict && python3.12 -I -B -S strict_compare.py --release "$root/basis" && python3.12 -I -B -S test_strict.py --release "$root/basis")
(cd admission_strict && python3.12 -I -B -S verify_strict.py --release "$root/admission" && python3.12 -I -B -S test_strict.py --release "$root/admission")
(cd basis_strict_v2 && python3.12 -I -B -S strict_compare.py --release "$root/basis" && python3.12 -I -B -S replay_split.py "$root/basis" "$root/basis_strict" && python3.12 -I -B -S test_strict.py --release "$root/basis")
```

本文件是经过卫生裁剪的过程记录，不含私有文件路径、原始张量或正式启动凭据。证明和放行均未新增。
