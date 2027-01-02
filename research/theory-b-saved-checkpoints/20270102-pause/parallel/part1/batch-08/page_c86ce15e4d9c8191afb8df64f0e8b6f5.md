# B3766｜盒内两列的同一转移量与精确零幅度变化

现在 p 在 [(7959)](https://chatgpt.com/space/page_c0317fa865a88191ad91b443989afe25) 内。按 [第一组取均值](https://chatgpt.com/space/page_5c56f7984a688191a4e70d171dfe1ba4)。记 q=1−p，第二组 e 的均值为 m、二阶矩 U，首组取 −qm/p。C=E_b(a,p,U)，β₀ 取 [(7934)](https://chatgpt.com/space/page_c812df470d9c8191a43d820a640fecc2) 的 (N₁−D₁)/H₁。使用共同价格
```math
\beta=\beta_0-m^2/8,\qquad
 \begin{pmatrix}a&1\\1+\beta&a-\beta\end{pmatrix}.
\tag{7964}
```
记 k_i 为当前栏 log E P 在零处二阶导数的倒数，k_i^0 为 m=0、同 U、β=β₀ 时的值。故 k₁⁰=a+Cq，k₂⁰=a+Cp。给定一栏，选中、未选概率写 P,S，T=(k_i−a)/S。由 [(7912) 第一式](https://chatgpt.com/space/page_e3417d43526881918dcbb55edf859ce1) 精确有 T=C+M_i m²，其中
```math
\begin{split}
 M_1={}&k_1^0 k_1
 \left[\frac qp(1/a-1)-
              \frac{1-U}{8(1+\beta_0)(1+\beta)}\right],\\
 M_2={}&\frac{q k_2^0 k_2(1-U)}
                      {8p(a-\beta_0)(a-\beta)} .
\end{split}
\tag{7965}
```
# 10330　逐项核对
第一栏的 1/k₁ 是 p/a+q[U+(1−U)/(1+β)]−q²(1/a−1)m²/p，第二栏的 1/k₂ 是 p+q[U+(1−U)/(a−β)]。从各自的 m=0 式减去该式，再乘 k_i⁰k_i/S 即得。后续整数检查给 β 在 0.1768 和 0.1769 之间，所有权落在 [1/4,5/4]，两个 k 在 (0.50,0.75)。因为 d 和 U 可以取到零，以下不按它们作除法。
