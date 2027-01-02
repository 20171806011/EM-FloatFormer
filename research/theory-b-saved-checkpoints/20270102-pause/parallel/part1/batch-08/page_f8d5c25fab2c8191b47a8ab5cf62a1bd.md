# B3819｜非均匀先验的临界预算定理，保留实际漏读频率后再选价格

接 [(8063)](https://chatgpt.com/space/page_8cf2bb8c3a508191a1de33ef6d3d61a3)。仍为任意固定有限正先验，r<1/2、n≥3、两读、根可设计、M=1+h 下降到一。沿用 [(8060)–(8062)](https://chatgpt.com/space/page_8cf2bb8c3a508191a1de33ef6d3d61a3)，包括 α、A、T、λ、F、𝒱。设
```math
\begin{split}
 B&=1-\alpha,\qquad L=2l^3,\qquad \theta=A T,\qquad
 \eta=\theta\lambda^2/(2L)>0,\\
 g(y)&=\min_{(u,v)\in{\cal V}}\psi(u,v,y),\qquad 0\le y\le1 .
\end{split}
\tag{8100}
```
本组 L 表曲率，漏读权重另写 L_V。[单分支](https://chatgpt.com/space/page_1f4011e473948191baac790112720ea3) H_a 在 α 附近为 [二点最大幅度公式](https://chatgpt.com/space/page_72062b15e5d4819191cd5851c918c10b)，对 (a,h) 解析。它趋于 K(a)=a/(1+a)，且 K″(α)=−L。用该分支参数化预算。取 a₀′=α+Γh，令
```math
s=H_{a_0'}+(1-a_0')H'_{a_0'},\qquad
 F_{\rm r}(s)=H_{a_0'}-a_0'H'_{a_0'} .
\tag{8101}
```
导数对价格求，h 固定。因 H″<0，上式局部可逆。
# 10396　定理 3819 · 真预算二阶形状
δ/L_V≤s 时 u_V/L_V 在四类规则的共同下确界满足
```math
\boxed{\displaystyle
 F^*(s)=F_{\rm r}(s)+\frac{\theta h^2}{B}
       \min_{0\le y\le1}
          [\,g(y)-\lambda\Gamma y+\eta y^2\,]+o(h^2).}
\tag{8102}
```
对 Γ 的任意紧区间、任意 n≥3 一致。故从 (8063) 的二次式换到真实预算，须将二次系数 F 提升至 F+η，其他不变。若 Γ_* 按 [(8064)–(8065)](https://chatgpt.com/space/page_6394066fb854819199392e8d27c989e8) 将 F 换成 F+η 计算，则 Γ_*≥γ_*>0。在 Γ<Γ_* 或 Γ>Γ_* 的紧段上，充分小的正 h 分别有 F^*(s)=F_r(s) 或严格小于它。式 (8102) 还会给出所有固定 r<1/2 的严格非凸性。
