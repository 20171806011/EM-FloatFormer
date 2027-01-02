# B3711｜按幂指数展开的消去式，价格靠近一时误差再降一阶

加强 [(7813)](https://chatgpt.com/space/page_8252f52f29848191952d7acd7ad38bf4)。有绝对常数 C，对全部价格、先验及列数，充分小 h 满足
```math
\boxed{\displaystyle 0\le K(a)-C^*_a\le C a(1-a)^2 h.}
\tag{7827}
```
# 10259　靠近独立端点的额外因子
只需 a≥4/5，记 b=1−a。用 [原始权重](https://chatgpt.com/space/page_0366d1534da081918a53164b45cfed16)，β≤b²/(2a−1)，所有 w_j 离零有界，R=O(b)。按 [(7787)](https://chatgpt.com/space/page_85802d0c1c4c81919aa4227ba1f8bb27) 有 T=O(b)，且
```math
|kR-T|\le C b^2.
\tag{7828}
```
确实 k=w₁(1+SR)，第一侧列 T=aR，其他 T=aR−β r₁/S 且 S≥1/2。若无人被选过半，所有列 β=0。P=0 单独用 Jensen 即可。
把 [(7790)](https://chatgpt.com/space/page_2e1e8273d758819189f07684e9b80594) 的外幂换成切线，额外误差只有 O(β S h²g_z)，因为凸幂仅出现在漏读且 w₀−1=β 的列。现关于 r′=k/w_x 在一处展开，
```math
\frac{z^{r'}-1}{r'}=z-1+(r'-1)f(z)
      +O\big((r'-1)^2 h(z-1)^2\big).
\tag{7829}
```
左边等于从 0 到 log z 对 exp(r′t) 积分，关于 r′ 的二阶导数至多 C|log z|³。首项均值为零，下一项在 y,t 上积分恰为 R(Sg_z−L_z)。由于 E(r′−1)²=P S R²，得
```math
N_z\ge T L_z+(kR-T)(L_z-Sg_z)-C b^2 h S g_z .
\tag{7830}
```
又 |L_z−Sg_z|≤h S g_z。用 T≥K 与 (7828) 即证 (7827)。此处关于幂次展开保留了 f(z) 的整个函数，因而即使 b 远小于 h 也不损失一阶因子。
