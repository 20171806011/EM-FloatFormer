# B1617｜允许全部强度任意逼近并列的先验公式

承 [内积余项的锐常数](https://chatgpt.com/space/page_a7fe9d96bc9081919021c95d84f379d0)、[共用一行公式](https://chatgpt.com/space/page_ccd9457d87ac8191b9f6439bdc007706)。保留 [(3234) 的量词](https://chatgpt.com/space/page_f8804fa8fbd88191a9f29044991d6207)，现在去掉第二读强度比例远离 1 的条件，所有严格落后强度可任意变化。g↓0 仍先于本页诸极限。
# 5936　定理 1617 · 任意接近并列的全先验公式
固定 q,m，a=q/m，d=1,…,q，b=d/m，c_q=1，c_{d<q}=r，t_q=1，其余 t_d∈[0,1) 为第 h−d 步指定根与 r 的比，h=q+1。先验、状态数与 0<r≤1 可逐项变化，u→0、L→∞。定义
```math
\begin{aligned}
 D&=\log(1/(uM)),\quad Y=uM^2,\quad
 U_b=K N M^{b-1},\qquad
 \eta_d=\min(1,(1-t_d)H/D)\quad(d<q),\\
 \mathcal T&=\sum_{d<q}c_d\eta_d U_{d/m},\\
 A_b(z)&=G_b(B_z)/J_z^2,\qquad
 A_\Sigma(z)=\sum_{d=1}^q c_d A_{d/m}(z).
 \end{aligned}                                                \tag{3261}
```
D=0 时 η_d=1。其余 M,H,K,N 与 (3233) 相同。仅在 d<q 的项中使用 η_d。则一致的相对等价为
```math
\boxed{\displaystyle
 \frac{\mathcal C}{rm}\sim
      \max_z\{A_\Sigma(z)+(u/z)\mathcal T\},}                  \tag{3262}
```
z 跑遍所有非空真子集的质量。若 q≤m，上式直接在 z=u 取值即可，等价于
```math
K^2\sum_{d=1}^q c_d f_{d/m}(1+Y)+\mathcal T .       \tag{3263}
```
全部项共享同一个子集。这个结论覆盖 1−t_d 远小于任一负幂的情况，不需估计它相对于其他步的差距。这里仍要求每个原始配置中的相应动作严格落后。若 d<q 中某个动作实际上与外列并列，(3216) 的对称模型不直接适用。
# 5937　取两种不同参照行
若 uM 远离零，Y 与 M 同阶，K、N 同阶。按 [(3238)](https://chatgpt.com/space/page_24b3434131448191aa55825ab68be6a8) 每个 d<q 项即使取消对 v 的帽，也为 O(K² M^{d/m−1})，相对于 A_a(u) 都可忽略。因此 (3262) 在这个范围由 (3238)、[(3242)](https://chatgpt.com/space/page_2895e086a58c8191b0a4ff81d281d5bd) 得出。下文只需 uM→0，即 D→∞。
记 P_b(w,v)=G_b(Eₚvw)/(J(w)J(v))，P_b(w) 是 v 受帽时的上确界。给 (3215) 任一组，v₀ 取组均值。以 R₀ 为展开点后组内线性项均值为零。用 [(3255a)](https://chatgpt.com/space/page_a7fe9d96bc9081919021c95d84f379d0) 的 A=M 汇总，因 ∫KL(pv‖p v₀)dμ=1−t_d，得
```math
V_b(w,t_d)\le t_d P_b(w)+
     (1-t_d)\frac HD U_b [\gamma(w)+o(1)] .
```
再用同一定理取 v₀=1、A=1。此时 E=J(v)，R₀=1，直接上界 V_b≤U_b[γ(w)+o(1)]。两式取较优者，对 d<q 得
```math
V_b(w,t_d)\le P_b(w)+\eta_d U_b[\gamma(w)+o(1)] .    \tag{3264}
```
误差乘在 η_d 上。还得到一条需要的加强。任一列若 V_b(w,t_d)−P_b(w) 至少为 cη_d U_b，c>0，则按两种参照中给出 η_d 的那一种，必有某个行的归一余项至少 c/2。因此按 (3256)
```math
J(w)\asymp uM\log M,\quad h(w)\asymp M,\quad
             k(w)\asymp K .                                 \tag{3265}
```
最后一式用 V(w)≥u(h−1)² 和 (3235)。常量行的 E 或 J 为零时按相应余项为零使用。
# 5938　同一子集的下界
若 z/u→∞，只取 A_Σ(z) 已足够，因为被舍的 (u/z)𝒯=o(𝒯)，而最大目标至少为 𝒯。用两层行 w_z，每步 v=w_z，按第 5868 节把可见比例降到所需值。以下设 z/u 有界，仍用同一 w_z。将 S 与补集视为二态，记 h_z=L/[1+(L−1)z]，D_z=log(1/(z h_z))，H_z=log(1/z)。则 h_z∼M，D_z∼D→∞，H_z∼H。一切二态方案可按分组拉回原先验。
根据 [(3218)–(3219)](https://chatgpt.com/space/page_93ced02e516c81918279e67912ce8a7b) 中 y=z 的两行组，每单位条件矩恰由 S 上的点质量行贡献，信息损失比例 R_z 介于 D_z/H_z 与 (D_z+1)/H_z。用这个组占条件矩比例 λ=min(1,(1−t_d)/R_z)∼η_d，余下用单行 v=w_z。若可见比例仍高，用第 5868 节再降，不损失上确界。得到
```math
V_b(w_z,t_d)\ge(1-\lambda)A_b(z)+
         \lambda\frac{G_b(h_z)}{J_z H_z}
  =(1-\lambda)A_b(z)+(1+o(1))\eta_d\,U_b u/z .
```
关键是 A_b(z)=o(U_b)。事实上二者之比至多常数乘
```math
\frac H{\log M}\,e^{-D}M^{1-b} f_b(1+uM^2).
```
当 Y≥1 时这是 O((1+D/log M)e^{-bD})。当 Y≤1 时 D≥log M，整体是 O((1+D/log M)e^{-\min(b,1)D})。均趋零。故舍去的 λA_b(z) 只占第二项的小量。对固定项数求和就得到 (3262) 的下界。若 q≤m，用 (3238) 双帽对 (3264) 的第一项逐个取极值，所有上界都由 z=u 同时达到，亦得 (3263)。
