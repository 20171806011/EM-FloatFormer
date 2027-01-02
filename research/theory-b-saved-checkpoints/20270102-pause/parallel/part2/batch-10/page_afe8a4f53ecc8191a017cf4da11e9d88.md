# B3666｜两次有界倾斜相容，保留原始价格系数

在 [(7711)–(7712)](https://chatgpt.com/space/page_95875e54cd2c8191a337a4a1a9f3584b) 中取任一逐点统一有界的 z，记 κ_z=D(P∥Q_z)。对 D 用指数参数 √t/M，按 [第 10136 节](https://chatgpt.com/space/page_057090c68e38819198ed733b32c0d9e6) 的相对熵检验，
```math
\frac1{\sqrt t}(E_P-E_{Q_z})D
   \le (M/t)\kappa_z+E_{Q_z}D^2/(2M)
                    +K\sqrt t E_{Q_z}|D|^3 .
```
因为第三绝对矩≤KQ(E)=O(t^{3/2})，得同时适用的下界
```math
a+(M/t)\kappa_z\ge
               t^{3/2}C(\pi,v_0)-K t^{7/4}.
\tag{7713}
```
# 10188　选择兼顾方向与读序的倾斜
取 η=t^{1/4}。用 [(7693)](https://chatgpt.com/space/page_91ae71743fec8191abc3f416fdbfb894)、γ=η、中心 v₀ 如 [(7708)](https://chatgpt.com/space/page_3bcb8f6899a08191913522f996cede00)，取有界的 U_π。令
```math
z=\frac{M+\eta}{M}U_\pi-\frac\eta M v_0 .
\tag{7714}
```
从 (7694) 和 ‖v₀‖₂≤1 得 ‖U_π‖₂≤1。又因 w 保单列，乘子有界，[第 10182 节](https://chatgpt.com/space/page_3bcb8f6899a08191913522f996cede00) 的 E_π(w)≤Kt^{3/4} 给
```math
E_Q w B_\pi\le M E_Q wz+O(t^{3/4}).
\tag{7715}
```
由 (7705)、(7707) 其左侧≥M−O(√t)，结合 (7708) 和 (7714) 即 E_Q wU_π≥1−O(√t)。用 [(7590)](https://chatgpt.com/space/page_c95ce549c1088191b915541401ea5450) 对 (U_π+v₀)/2，得该均值函数的二范数至少为 1−O(√t)。两者各自范数至多一，平行四边形恒等式遂给
```math
\|U_\pi-v_0\|_2^2=O(\sqrt t),\qquad
       J_\eta\ge M/2-O(\sqrt t).
\tag{7716}
```
后一式也可直接用 (7590) 给 ‖U_π‖₂≥1−O(√t) 再用 (7694)。初倾斜用于控制后验熵误差，这一倾斜用于在保留 κ_z 的同时与准确的方向优化配对。
