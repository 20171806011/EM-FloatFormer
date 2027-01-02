# B4525｜任意可行鞅写回同一张联合表

证 [定理 4523](https://chatgpt.com/space/page_6aed15284b848191b92d28cb5535c4da) 的充分部分。固定任一有界可行解 \(z,u\)，先不假定严格。\(K_i\) 按 [第 11800 节](https://chatgpt.com/space/page_8d4e823bea508191b85fe31fb424197c) 定义，令
```math
H=\frac12\sum_i z_i(K_i)V_i,\qquad
 b_*=\mathbb E_\mu\langle D,H\rangle .
\tag{10220}
```
# 11802　逐节点还原
每个 \(z_i(K_i)\) 不用 i 的字母，且均值为零。故 H 给任何单列后均中心。D 有同一性质，由 (10211) 及是否漏列不用自身。对 T 任一前缀 h 和未读 i，
```math
\mathbb E_\mu(H\mid h,i)-\mathbb E_\mu(H\mid h)
                     =\tfrac12 z_i(h)V_i .
\tag{10221}
```
过去动作对应的系数和字母均已知。余下非 i 项先积其自身字母，平均为零。i 项用鞅到 \(K_i\) 的条件平均即可。这同时给出了每个候选试读的变化，即使它在树上从未真正被读。
按比较读序接漏列可得 \(\mathbb E\|D\|^2=q\)。设
```math
\sigma=s-(b_*/q)s^2-Ms^3,\qquad
 \frac{P}{\rho\mu}=1+\sum_i x_i+\sqrt{2g}(\sigma D+s^2 H).
\tag{10222}
```
M 取充分大的固定常数。取 g 使 \(\epsilon\le s^{10}\) 且在给定正行偏差帽内。密度正，单列表精确，输出律为 μ。按 [式 (10148)](https://chatgpt.com/space/page_58bd6106429881919c8a52f9fc02c5ee)，有限固定有界函数只需 Taylor 余项 \(O(\epsilon)\)。有
```math
\delta/g=q\sigma^2+2\sigma s^2 b_*+s^4\|H\|_2^2+O(s^{10})
             \le q s^2 .
\tag{10223}
```
三次项消去，四次系数为 \(\|H\|_2^2-b_*^2/q-2Mq\)，取严格负即可。比较主投影为
\(V_X+(1+\sigma/k)\sum_{i\ne X,J}V_i\)，它与 H 的平均交叉为 \((1+\sigma/k)b_*\)。故
```math
O^C/g=B_k(\sigma)+2s^2(1+\sigma/k)b_*+O(s^4)
                         = B_k(s)+O(s^3).
\tag{10224}
```
费用中的三次调整正好抵消比较信息中的二次交叉。不需要额外设 \(b_*=0\)。
# 11803　一次公共项不必逐节点消失
由 (10221)，任一试读的真实条件信息除 g 为
```math
M_i(h)=1+2\sigma L_i(h)+s^2\{R_i(h)+z_i(h)\}+O(s^3).
\tag{10225}
```
按 (10211) 一次项在同一节点相同。并且 \(L_i(h)=E_\mu(\langle V_i,D\rangle\mid h)\) 对未读 i 成立。因此从任一节点至下一层，任选一列尚不在该步读到的 i，条件平均给
\(E_\mu(L_{a(H_{j+1})}(H_{j+1})\mid H_j)=L_{a(H_j)}(H_j)\)。根值为零。每层真实输出分布也是 μ，故每层公共项平均恰为零。
如规划严格可行，令最优解与一组严格解按 \(1-\sqrt s,\sqrt s\) 混合。所得解有界，M 可统一选取。非根有限比较的最小余量至少固定正数乘 \(\sqrt s\)，在 (10225) 中压过 \(O(s^3)\)。T 可在精确等根中先选定首列，随后各处严格最大。加和即得 (10214)。至此定理证毕。下页说明允许极少数读序改变时可以不用严格可行条件。
