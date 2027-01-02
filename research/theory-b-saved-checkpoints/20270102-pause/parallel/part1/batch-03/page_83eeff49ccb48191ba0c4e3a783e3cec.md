# B4260｜二次式在单位圆上的直线因子

接 [(9261)–(9262)](https://chatgpt.com/space/page_6beb7985a99c8191ae869b591e201fab)。关键是允许两交点合并时仍保持线性误差。
# 11243　因式分解
对 ‖a_j‖∈[0.4,1.1] 及有界对称矩阵 C_j，充分小 t≥0 时有
```math
F_j(v)=(p_i^\top v-b_i)(c_i+\ell_i^\top v)
                        +\gamma_i(\|v\|^2-1),
 \qquad \|p_i\|=1 .
 \tag{9263}
```
在 t=0 时 p_i=a_j/‖a_j‖、b_i=1/(2‖a_j‖)、c_i=2‖a_j‖、ℓ_i=0、γ_i=0。全部参数由此解析延拓，c_i+ℓ_iᵀv 在 ‖v‖≤2 有统一正下界。此处 b_i 是直线截距。
证明时取 p_i 为第一坐标方向。对 p_i 的角度、b_i、c_i 求导得到一个张成所有仿射函数的三元组。ℓ_i 和 γ_i 产生的二次齐次部分为 v₁²、v₁v₂、v₁²+v₂²，亦线性无关。六个系数的 Jacobian 可逆，由隐函数定理及紧性即得。特别是对 C_j 的全部一阶导为 O(t)。不需对两交点的距离取倒数。
# 11244　直线决定平面二阶矩
由 (9262)–(9263)，E_{π_i}|p_iᵀV₀−b_i|=O(ε₀)，故
```math
b_i=p_i^\top a_i+O(\epsilon_0),\quad
 C_i p_i=b_i a_i+O(\epsilon_0),\quad
 C_i=a_i a_i^\top+(1-\|a_i\|^2)(1-p_i p_i^\top)
                                      +O(\epsilon_0).
 \tag{9264}
```
末式因为二维对称矩阵由在 p_i 上的作用与迹确定。若在 (9260) 的期望中附上任意子集指示，记所得质量、一阶矩、二阶矩为 m,d,B，则
```math
Bp_i=b_i d+O(\epsilon_0),\qquad
 \operatorname{tr} B=m+O(\epsilon_0).
 \tag{9265}
```
两式给 B 在误差内关于 (m,d) 的有界线性表示。以下会把子集选为 D_i 的一格。
