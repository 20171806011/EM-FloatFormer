# B4164｜按两种漏读情形独立付费的精确单列构造

构造 [(8913)](https://chatgpt.com/space/page_9d50195780c081918d0a82de36777c66)。先给定设计费用 R′>0，不超过固定上界。R′<R_* 时取 [(8915)](https://chatgpt.com/space/page_2ff6a5bec0008191b6fdae4f7f4a6ea6) 的 η，R′≥R_* 时用 η=0。记 p=p_η。将 n 列分成 X、I 和有序集合 S={1,…,m}。这里 I 是固定编号。
# 11051　所有标签和振幅
基准中在 X 上放概率 p 的指示 D、公平符号 H 以及均匀模 m 字母，在 I 上再放一个均匀模 m 字母。两模字母之和取模选择 S 的一个编号 L。所有新增随机字母独立，基础字母按 μ 独立。令
```math
\begin{split}
 M_X&=1,\quad M_I=1+\frac{D-p}{\eta+p}
                     +DH\sqrt{(R'-R_*)_+/p},\\
 M_i&=1+\frac D{\eta+w}
                     \left(\frac1m-{\bf1}_{L=i}\right)
                              \qquad(i\in S).
\end{split}                                                 \tag{8935}
```
比较树读 X，D=0 读完 S，D=1 先读 I，再读 S 中除 L 外各列。余下的字母均未用于决定选择。入选振幅全可见。漏列的振幅分别为 η/(η+p) 和 η/(η+w)。按基准标签积分，
```math
E\sum_i(M_i-1)^2=R',\qquad
 E\sum_{i\ \rm 入选} M_i^2=n+R'-{\cal L}(R').
 \tag{8936}
```
第一项是 (8915) 加独立符号的额外平方。每个 M_i 平均为一，减去两支的漏列平方得第二项。若给 S 的任意前缀并再给任一试读，所有已见 M_i 给定可见标签后的均值都为一。给 X 时 I 的模字母未见，给 I 时 X 的模字母、D、H 均未见。试 S 时两者都未见。
# 11052　逐字母精确的真实表
在 S 每列再加独立公平符号 σ_i。记 V_i=E_{μ_i}x_i²，v_i=E_ρ V_i，把 X 和 I 排在 S 之后。按 [(8785)](https://chatgpt.com/space/page_c5e4243957408191b8dec39c6e20bc4f) 取
```math
B_i=\frac1{2v_i}\sum_{j\in S,\ j<i}E_\rho(x_j V_i)
   +{\bf1}_{i\in S,\ i>1}(m+1-i)K_0\epsilon\,\sigma_1\sigma_i .
 \tag{8937}
```
指示为零时不使用对应符号。给定目标的联合行对全部边缘乘积的密度为
```math
1+\sum_i (M_i+B_i)x_i .                                  \tag{8938}
```
逐目标为正且归一。每项可先积分自身基础字母，给自身字母和标签后该项的系数条件平均为一，故全部单列表逐格精确保留。按 [(8781)–(8783)](https://chatgpt.com/space/page_88e10effc59481919b96d6e4ddc655b3) 对全体 n 列取加法块，利用 (8936)，得到
```math
\sqrt{\delta/g}\le (1+C\epsilon)\sqrt{R'}+C\epsilon,\qquad
 O/g\ge {\cal B}(R')-C\epsilon .
 \tag{8939}
```
具体地，相对条件乘积的密度差中一次项为 ∑(M_i−1)x_i，各项在参考乘积下正交，剩下的 L² 范数至多 Cε√g。比较投影的一次项为入选列 M_i x_i 之和，同样有此余项界。两次 KL 展开都在 1±Cε 内做，无需任何最小原子下界。
