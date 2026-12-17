# Lean 与复现范围

Lean 4.36.0，mathlib 精确版本 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。使用此前 m2_dec08 锁定的 Lake 项目，可运行：

    cd ../m2_dec08
    lake exe cache get
    lake env bash "$(realpath ../m2_window_recovery/replay.sh)" > /tmp/m2-windows-lean.log
    cmp /tmp/m2-windows-lean.log ../m2_window_recovery/LEAN_CHECK.txt
    cd ../m2_window_recovery
    python3 -B check.py | cmp - CHECK.txt

也可对已构建的同 SHA 的 mathlib 及依赖配置 LEAN_PATH，然后运行 bash replay.sh。脚本把警告视为错误，独立 leanchecker 重放。记录 10 条声明，仅使用标准公理 propext、Classical.choice、Quot.sound。

* monotone_centered_noise 是实际 Bochner 积分上的单调性与中心化定理，适用于连续高斯或任意可积中心噪声；不只是有限符号示例。rectangle_projection_mass 精确核验投影切口的实数长度。高斯密度与变换、盒积分和分层 Fourier 比较仍为[书面证明](SCORE.md)。
* recognition_capacity 在真实 ℝ 上对有限个任意可积、可随机的辨认概率做测度积分，核验逐点总概率上限会变成公共物理观察窗的容量。narrower_count、cardinality_power、cross_absorb、large_window_noise_credit 核验实际消息数、根指数、Young 吸收及宽窗误差的关键不等式。没有形式化[真实连续后验](CONVERSE.md)的全部拼接与各尺度无限族。
* antidiagonal_centres、nearest_of_margin 和 two_arm_count 核验反对角几何、仅一次传感读数的 guard 及计数指数；[构造](ENCODER.md)的实际高斯尾风险证明、缓存规模与旧读出的组合为书面证明。
* check.py 的精确有理检查列举真正的同色分支；另外用三种 h/w 在真实连续 Gaussian 模型对噪声得分和交叉项作独立数值积分。该诊断不承担任何一致或渐近证明。
