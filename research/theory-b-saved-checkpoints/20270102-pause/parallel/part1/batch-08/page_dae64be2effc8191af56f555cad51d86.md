# B3815｜临界二次式的真实下界与两个反向向量

继续 [(8088)](https://chatgpt.com/space/page_df67dba0fa7c8191935cbf8e86e797c5)。系数核对，AT Q=α³l V，故 [(8061)](https://chatgpt.com/space/page_8cf2bb8c3a508191a1de33ef6d3d61a3) 应为 Q=α²/(l b)。已把初写时缺少的一个 α 补回。正负两端 u=±1 时该项为零。
# 10390　按漏读概率取极限
对任意 h↓0、γ 有界的表序列，若 q/(hT) 有严格大于一的极限，包含正无穷，按 [(8074) 后的说明](https://chatgpt.com/space/page_56b1deaa42a08191b9263b942b6a3159) 把 W 取为略小于 1/α 的固定数。[(8044)](https://chatgpt.com/space/page_7383d76bc73881918b4a4f961c18b2cd) 给第一栏至少 H_a+c q，次要列有固定余量。因此这部分不能在 h² 精度竞争。
若 q/(hT)→y∈[0,1]，按 [(8082)](https://chatgpt.com/space/page_a535a31caa708191a6bdeb836484d0bd) 次要列比 H_a 高至少固定正数乘 h。第一栏近极值密度用 (8088)，其余密度已更高。可沿每个失败序列取一个失败的字母，故结论与字母数、列数无关。先取下极限，再令 ε↓0，有
```math
\liminf\frac{\text{价格}-H_a}{h^2 A T}
    \ge \min_{(u,v)\in{\cal V}}\psi(u,v,y)-\lambda\gamma_0 y
\tag{8090}
```
其中 γ→γ₀。这是保留 y 的下界。再最小化 y 得 (8063) 一侧。
# 10391　匹配构造
给定 0<y≤1、(u,v)∈𝒱。依 [第 10389 节](https://chatgpt.com/space/page_df67dba0fa7c8191935cbf8e86e797c5) 选 i,j 和唯一一个次组后验 Q_x。取
```math
q=\frac{h T y}{1+rh},\quad
 X_1=1+\frac{h v_i}{1+rh},\qquad
 X_2=1+q v_j/T .
\tag{8091}
```
两者精确满足单列行比帽。普通组后验 Q₀=(ρ−q Q_x)/(1−q)，因 q=O(h)，与先验的相对差 O(h²)，合法。取 (8082) 的 ε=0，μ_+ 换为 μ_j。以 (8068) 为两列权，分别用 [(7805)](https://chatgpt.com/space/page_dcad1c2c424881919757e79599ddd975) 精确取极小密度向量。此时 (8076)、(8085)、(8086) 均在所列精度取等。下面说明如何让这两个向量共用同一真实读序。
