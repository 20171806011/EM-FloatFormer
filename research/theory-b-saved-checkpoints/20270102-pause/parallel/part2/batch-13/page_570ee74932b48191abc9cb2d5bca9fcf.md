# B3465｜任意贪心与比较双树的同表逼近及全称闭包证明

将 [好路径的严格比较](https://chatgpt.com/space/page_c7e0ee4bc2888191ac2f0fe7e359b321) 转为两棵实际树的价值界。常数只用原基础数据。令 m 为目标数，H=H(T)。写
```math
C_1=M(R_0+LB)+6R_0/\xi+1/2,\quad
 C_G=1+kC_1+(4k+Dk)\log m,\quad
 C_f=2D+C_0+LB .
\tag{7273}
```
# 9827　定理 3465 · 一般闭包的显式可达方向
若 R(μ,π,f)≤s²，s 满足 (7266) 且 C_f s<1/2，则构造所得有限表满足
```math
\boxed{\displaystyle
 0\le G_k-kg\le C_G s,\qquad
 0\le H-O_k\le h_2(C_f s)+C_f s\log(m-1),\qquad
                 \delta\le H-ng.}
\tag{7274}
```
证明。先在保留标签的 Q 模型上运行任意指定 π，令 V_j 为前 j 读信息值。因 Q 下所有完整列独立且给定目标后也按乘积，各列的参考增益是给定当前历史的 log R_i 的条件期望。全部未读列增益和的期望恰为 ng−V_j。因此
```math
V_{j+1}-(j+1)g
  \le\frac{n-j-1}{n-j}(V_j-jg)+E_\nu d(H_j).
\tag{7275}
```
从零递推，V_k≤kg+∑E_ν d(H_j)≤kg+s+2sk log m。最后一步按好路径和其他路径分别用总差≤s 及每步不超过 log m。
实际真贪心先选 A。首步信息恰为 g。在 U=0 的好路径上，余下步骤按 (7272) 一致，各步真实增益由 (7269)–(7271) 至多超过相应参考增益 C₁s。两模型输出边缘相同，可沿同一完整输出逐步累加条件增益再平均。其他路径只须按每步 log m，概率不超过 2s+Ds。因此这棵贪心价值至多 kg+C_G s。最差并列值更不会超出，通用下界见 [第 9547 节](https://chatgpt.com/space/page_43238ad8e65c8191afb1ee94ccbf8847)。
# 9828　比较树的价值
原 f 在删掉的值以外仍是 k 读规则，忽略新标签 U 即可。由 (7267)，在 U=0 上目标与 f 不同的条件概率至多 α+C₀s+LBs。在 U=1 上至多一，故总错误概率至多 C_f s。由错误指示拆分，给定比较记录的剩余熵不超过 (7274) 中的二元熵加上线性项。总相关由 (7268) 已保住。
若 r_*=0，按 [(7256)](https://chatgpt.com/space/page_123a12db4b7481918ce54d13e67aa3ca) 可取 s 任意小的有限候选，因此 (7274) 连同 [(7255)](https://chatgpt.com/space/page_0eb398ad13a88191b8a87caa4d464045) 证明了 [定理 3457](https://chatgpt.com/space/page_13a25cc31db88191bedf2097543379c8)。这里利用预测误差上界来控制剩余熵，没有把两者视为同一指标。
