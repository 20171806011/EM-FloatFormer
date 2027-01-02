# B1428｜平均支撑与逐字母支撑的加权方差不等式

承 [支撑分类 (2628)](https://chatgpt.com/space/page_7d67158ee9108191a4cc87e0660f214c) 与 [基本投影 (2631)–(2632)](https://chatgpt.com/space/page_d5e3e2f7d30c8191855b7df593fb711c)。这一项在逼近全局下界时尤为有用，因为平均支撑和逐字母支撑分别取等时，条件均值的变化可能不够大。
# 5401　引理 1428 · 加权方差同时保留两种支撑
设 H=d 且有 L(d)≤h=3/4−p。则对每个 λ≥1，
```math
\boxed{\displaystyle
 {\cal C}\ge \frac{x^2}p+\left(1-\frac1\lambda\right)
 \frac{y^2}{L}+\frac{y^2}{\lambda h}+
                         \frac{U}{p+\lambda h}.}              \tag{2633}
```
证明。给 d 后，在 J=f,d 上分别漏 C 的条件质量记 X′,Y′，期望为 x,y。给 d,B 可见 J，在 J=d 时可见 K，故 𝒞 至少为 E[X′²/p+Y′²/L(d)]。保留后项的 1−1/λ，直接用 Cauchy 得 (1−1/λ)y²/L。其余 1/λ 用 L(d)≤h，得到
```math
\frac{x^2}p+\frac{y^2}{\lambda h}
      +E\left[\frac{(X'-x)^2}p+\frac{(Y'-y)^2}{\lambda h}\right]
```
作为剩余两项的下界。方括号积分至少为 U/(p+λh)，因为 X′+Y′=E[L_C∣d]。若实际约束按极限成立，取 L(d),X′,Y′ 的弱极限，0≤Y′≤L(d) 使真实平方比连续。零支撑时对应变量恒零，结论仍成立。H=f 且有 W(f)≤3/4−s 时，可交换角色，对 λ=1 得 𝒞≥x²/(3/4−s)+y²/s+U/(3/4)。
# 5402　不需要直接优化两个方差的乘积
证书只在 ν=0,H=d 用 λ=3/2,2,5/2 的增强。记
```math
K(p)=p+\lambda(3/4-p),\quad
 D(p)=p(1-p)K(p),\quad
 J(p)=D(a)+D'(a)(p-a),\quad a=13/20 .
```
0≤p≤3/4 上 D″≤0，因为 D″=−2(7λ/4−1)+6(λ−1)p，端点上限为 λ−5/2。故 J≥D。由 (2632) 和 s≤1−p，得到
```math
\frac{U}{K(p)}
 \ \ge\ \max\left\{
 \sum_g\frac{(x_g+y_g-qt_g)^2}{p_g+\lambda(3t_g/4-p_g)},
 \ \frac{(x-qp)^2}{J(p)}
 \right\}.                                                      \tag{2634}
```
第一项用 x+y=q 将二次矩中心化，第二项用 B 只保留 J=f 与否的方差下界。所有分母现已是仿射量。其余 ν 若也有对应支撑界，用 λ=1 即可。
