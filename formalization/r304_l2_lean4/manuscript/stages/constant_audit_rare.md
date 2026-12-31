# 常数问题独立核查 L：罕见事件的交量与单侧可靠输出的伙伴列表

本节只在核查 J、K 的 $o(n)$ 标度工作。主要的新点是：即使给小记录以后很少见的可见事件并不互斥，也能同时控制它们与相应隐藏事件的交量。不要求中心向量本身近乘积。结果给的是有限容差下的列表，并不是对整张真实匹配的恢复。

## L1　罕见事件交量

保留 J1 的全部假设、投影记号与三项 $o(n)$ 条件。设 $0\le A\le1$ 属于隐藏空间 $\mathcal H_U$（允许共同小记录），$0\le g\le1$ 是 $D,Z$ 的普通数组。令 $\mu=P_0g$。对任意固定 $\epsilon>0$ 有
\[
 \boxed{\quad
 \langle A g\rangle\le
    \epsilon(\langle A\rangle+\langle g\rangle)
       +C_\epsilon\langle 1_{\{P_0A>0\}}\mu^{1+\kappa}\rangle,
 \qquad \kappa=1/299 .
 \quad}                                                             \tag{C65}
\]
特别地可以将 $A$ 替换成 $WA$，$W\in\mathcal H_0$ 为任意指示，于是最后一项可用 $C_\epsilon\langle W\mu^{1+\kappa}\rangle$。这里 $\langle g\rangle$ 不另乘 $W$。常数不依赖数组或问题子列。先证明再对任意有限多对事件求和，因此不用假设隐藏事件互斥。

**单点矩。** 令 $u=3/2,\ p=299/200$，则 $u/p=1+\kappa$。按 J4 在原背景的理想表中对 $Z$ 作密度 $\gamma\in[0,1]$ 的独立边际重抽，得 $V=Z^\gamma$。在单点表下有
\[
             \|E[f(V)|J]\|_{u}\le\|f(V)\|_p.                     \tag{C66}
\]
可设 $f\ge0,\ E f=1$，故 $f\le6$，因 $1/6<a<1/2$。给 $J$ 的 $V$ 律含有 $\rho=1/20$ 倍的无条件边际，因为 $b>1/20$。因此 $E(E[f|J])^u\le1+(1-\rho)(E f^u-1)$：先对混合用凸性，再对余下的条件律用 Jensen，余下律的平均仍是原边际。又
\[
        p(p-1)x^{p-2}\ge(1-\rho)u(u-1)x^{u-2}\quad(0<x\le6)
\]
由 $\{p(p-1)/[(1-\rho)u(u-1)]\}^{200}\ge6$。二阶导数比较并在均值处消一次项给 $1+(1-\rho)(E f^u-1)\le E f^p\le(E f^p)^{u/p}$。这就证明 (C66)。由 Hölder 及 (C46) 的变分和张量化，在任意满足稀疏联合积表假设的中心组 $J_H$，对只用相应 $V_H$ 和小记录的有界数组 $B\ge0$，
\[
      P_0 (P_{J_H}B)^u\le(P_0 B^p)^{u/p}.                           \tag{C67}
\]
确实 (C46) 中取指数 $p,3$，在第二格取 $(P_{J_H}B)^{1/2}$。空组也适用。

**平滑与截断。** 固定 $\gamma>0$，记 $v=P_V g,\ F=P_U v$。$g$ 为普通可见函数，按 (C53) 前的 (C10a) 与 (C45) 二阶检验有
\[
       \|P_U(g-v)\|^2\le \|P_{U,V}(g-v)\|^2
                   \le r_\gamma\|g-v\|^2\le r_\gamma\langle g\rangle ,
              \qquad r_\gamma\longrightarrow0 .
\]
这一步未把 $A$ 或它的小记录作为消息来源。独立公开 $r$ 色分组。先定 $h\ge1,\ h'\ge2h$，再取 $r$ 足够大，使 J4 的稀疏联合积表结论可用于任意至多 $2h'$ 色的中心与整个 $V$。公开颜色不改变原有投影；按 J1，旧变量的实现记录可先条件于全部旧资料，再把独立颜色当新带重抽。颜色已在背景中时，以 J3 的分色分量写
\[
 v=\sum_C v_C,\qquad G_C=P_U v_C,\qquad G=\sum_{|C|\le h} G_C .
\]
当 $|C|\le h'$ 时，$G_C=P_{J_C}v_C$；这些分量正交，到第 $h'$ 阶的平方收缩因子至多 $R^{|C|},\ R=0.592$。超过 $h'$ 阶的 $v$ 能量合计至多 $(1-\gamma)^{h'+1}\langle g\rangle$：对 $(Z,V)$ 的分色投影用 (C48) 的补空版。于是
\[
    \|F-G\|^2\le 2(R^{h+1}+(1-\gamma)^{h'+1})\langle g\rangle.     \tag{C68}
\]
不用假设不同大阶的 $G_C$ 继续正交。

**三阶的有界和。** 证明常数与颜色总数无关的条件式
\[
                    P_0(G^2 F)\le C_h \mu^{1+\kappa}.              \tag{C69}
\]
一项 $G_A G_B$ 只看 $J_{A\cup B}$ 及小记录（这里 $A,B$ 暂作标签）。把 $F$ 投到该空间，因 $J_{A\cup B}$ 由 $D,U$ 确定，所得就是相应的 $v$ 投影，等于 $\sum_{C\subseteq A\cup B}G_C$。最后一步把 $v$ 先投到 $V_{A\cup B}$，再投到中心，因相应的中心与全可见字满足稀疏联合积表结论，未选分组在给所选分组后没有额外投影信息。因此只需展开三元组 $A,B,C$，$|A|,|B|\le h,\ |C|\le2h$，且任一颜色若仅出现一次，该项条件期望为零。对无单现的三元组，唯一写成
\[
  A=H\cup L\cup M,\quad B=H\cup L\cup N,\quad C=H\cup M\cup N
\]
其中 $H,L,M,N$ 两两不交。给 $J_H$ 后各余组独立于其余组（按小记录投影）。有
\[
 P_{J_H}|G_A G_B G_C|\le
 \prod_{S=A,B,C}(P_{J_H}G_S^2)^{1/2}.                             \tag{C70}
\]
为证先给 $J_M,J_N$，将前两因子在 $J_L$ 上 Cauchy，所得平方二因子一只看 $J_H,J_M$、另一只看 $J_H,J_N$。再把二者的积与 $G_C$ 用 Cauchy，给 $J_H$ 后平方积的条件均值可拆，得到上式。

固定四组大小和实际 $H$，对 $L,M,N$ 求和。把右边第一因子做成 $L,M$ 的矩阵，若本因子内不合大小或与 $H$ 相交则置零；另两矩阵同样处理。舍去不同矩阵间多余的不交限制后，只增加非负和。用
$\sum_{l,m,n} a_{lm}b_{ln}c_{mn}\le\|a\|_2\|b\|_2\|c\|_2$
（先对 $l$ 再对 $m,n$ 用 Cauchy），得上界
\[
    C_h\prod_{s=|A|,|B|,|C|}
          \left(\sum_{\substack{S\supseteq H\\ |S|=s}}
                         P_{J_H}G_S^2\right)^{1/2}.
\]
每个 $S\setminus H$ 被拆成两批的方法至多 $2^{2h}$。这里及 (C70) 的乘积都按三槽计重。

记
\[
       B_{H,s}=\sum_{\substack{S\supseteq H\\ |S|=s}}
                              P_{V_H}v_S^2 .
\]
则 $B_{H,s}\le 4^{|H|}$。确实，所有含 $H$ 的标签的 $v_S$ 之和为
$\prod_{j\in H}(I-P_{V_{[r]\setminus\{j\}}})v$，绝对值不超过 $2^{|H|}$；给 $V_H$ 后这些项仍两两正交，因两个不同标签在 $H$ 外有一处只出现一次。对 $d=|H|$ 也有
\[
     \sum_{|H|=d}P_0 B_{H,s}
       =\binom sd\sum_{|S|=s}P_0 v_S^2
       \le\binom sd\,\mu ,
\]
因 $0\le v\le1,\ P_0 v=\mu$。由条件 Jensen 及稀疏联合积表，
$\sum_{S\supseteq H,\ |S|=s}P_{J_H}G_S^2\le P_{J_H} B_{H,s}$。
再用 (C67) 得
\[
 \sum_{|H|=d}P_0 (P_{J_H}B_{H,s})^{3/2}
       \le C_h\sum_{|H|=d}(P_0 B_{H,s})^{1+\kappa}
       \le C_h'\mu^{1+\kappa}.
\]
对上面三槽乘积同时在 $P_0$ 和 $H$ 求和用三次 Hölder，最后合并只依赖 $h$ 的有限多组大小，证明 (C69)。

**合并。** 写 $W=1_{\{P_0A>0\}}$。因为 $0\le F\le1$，有 $F^3\le2G^2F+2(F-G)^2$。对任意 $\zeta>0$，由 Hölder 与 Young，
\[
 \begin{split}
 \langle A g\rangle
 &\le\sqrt{r_\gamma\langle A\rangle\langle g\rangle}
                   +\langle A\rangle^{2/3}\langle W F^3\rangle^{1/3}\\
 &\le \tfrac12\sqrt{r_\gamma}(\langle A\rangle+\langle g\rangle)
       +\zeta\langle A\rangle+
           \frac4{27\zeta^2}\Big[2C_h\langle W\mu^{1+\kappa}\rangle+
                                        2\|F-G\|^2\Big].
 \end{split}
\]
取 $\zeta=\epsilon/2$，再令 $\gamma$ 足够小、$h$ 与 $h'$ 依次足够大、最后 $r$ 足够大，由 (C68) 得 (C65)。没有取跨越无限个标签而误差不受控的和。

## L2　只要求一种输出可靠：由多色列表得到真实位置

在 K1 的假设之外，要求 $E d_H(X,Z)=o(n)$，且元数据 $C$ 连同 $D$ 指定整个部分匹配及符号；不要求给 $D$ 后就指定。只用一个二元可见事件 $B=B_q$，其中 $q\in\{0,1\}$ 固定，假定 $\sum_i E B_i1_{\{M_i\ne q\}}=o(n)$。写 $R=1_{\{P_0 B\ge\beta\}}$，$0<\beta<1$ 固定。可以取 $P_0 B$ 在 $\beta$ 处无原子，或以连续函数逼近 $R$ 再取二元代表。记 $\sigma$ 为伙伴，空号记 $\bot$。

**列表命题。** 对任意 $\delta_0>0$，可在极限行空间中用独立公开带和由 $D,Z$ 及独立带生成的共同小记录，为每行指定至多
\[
          d_\beta=\left\lfloor\frac{\ln\beta}{\ln(1-a)}\right\rfloor
\]
个带符号的位置组成的列表 $\mathcal L_i$，每列被使用至多 $r(\delta_0,\beta)$ 次，且
\[
 \begin{split}
 \langle R\,1_{\{\sigma\ne\bot,\ (\sigma,s)\notin\mathcal L\}}\rangle
                     &\le\delta_0,\\
 \langle R B\,1_{\{\exists(e,v)\in\mathcal L:\ Z_e\oplus v\ne q\}}\rangle
                     &=0.                                         \tag{C71}
 \end{split}
\]
在有限问题中指允许另加趋零的归一化误差。特别地，
\[
          R\,P_0(1_{\{\text{固定标记为 }q\}})
                              \ge R(1-2a)^{d_\beta}.               \tag{C72}
\]
(C71) 的第一行不乘 $B$，所以并非只覆盖已经入选的伙伴。$r$ 只要求有限，不将所有容差下的 $r$ 当成一个固定界。

**对立位置。** 如 K3 先做任意固定 $j$ 份给 $D,Z$ 后独立的真实后验副本。每行只把 $R=1$ 且副本中的非空伙伴与符号给出 $Z_e\oplus s\ne q$ 的位置列入集合 $E_i$。仍有
\[
                \langle |E|\rangle\le 1/\beta^2 .                 \tag{C73}
\]
确实给密度 $x$ 的擦除表后，命中这些位置之一就有一份副本触发 K3 的 $A_q^S$，因 (C60) 新 $B$ 投影为零。用 (C48) 则 $\langle1-(1-x)^{|E|}\rangle\le x/\beta^2$；先固定 $j$ 再令 $x\downarrow0$。这里只用一个输出。

**多色定位。** 固定任意整数 $m\ge2$，独立公开 $h_{ie}\in[m]$，各行各地址独立均匀。对每个颜色 $c$，定义隐藏事件
$A_c=1_{\{\sigma\ne\bot,\ h_{i,\sigma}=c\}}$。
令 $p_c$ 为在给 $D,h,Z$ 后本行 $A_c=1$ 且 $Z_\sigma\oplus s\ne q$ 的普通条件概率，令 $g_c=R1_{\{p_c>0\}}$ 表极限指示。$R$ 如 K2 取普通可见代表。以趋零阈值逼近时，同一件实际发生的对立事件因为 $p_c$ 过小而漏记的质量至多该阈值，所以
\[
 R A_c1_{\{Z_\sigma\oplus s\ne q\}}\le g_c,\qquad
       \sum_c\langle g_c\rangle\le 1/\beta^2 .
\]
空号的对立事件约定为假。第二式由 (C73)：对每个颜色，$j$ 份后验副本中出现此对立颜色的条件概率为 $1-(1-p_c)^j$，颜色数不超过对立位置数；在极限律中再令 $j\to\infty$。颜色总数 $m$ 此时固定。

记 $\mu_c=P_0 g_c$（$h$ 已公开），$W_c=R1_{\{\mu_c\le\delta\}}$。这些指示可由可见的小记录指定。对每个 $c$，
\[
          \langle W_c A_c g_c\rangle
                          \ge\tfrac12\langle W_c A_c\rangle .
\]
这是给 $D,C,h$ 后的公平位比较：再给实现 $W_c$ 的小记录只增 $o(n)$ 费用，$A_c$ 及符号此时已知；原匹配每列至多用一次，故在 $X$ 上的逐位偏差之和是 $o(n)$。换成 $Z$ 用 Hamming 界与匹配。**绝不**把给定整个隐藏量后的位当公平位。用 (C65) 于 $W_c A_c,g_c$ 并求和，有
\[
 \left(\tfrac12-\epsilon\right)\sum_c\langle W_c A_c\rangle
             \le (\epsilon+C_\epsilon\delta^\kappa)/\beta^2 .
\]
给定任意 $\lambda>0$，先取 $\epsilon$ 足够小再取 $\delta>0$ 足够小，右边除以左侧系数至多 $\lambda$，且选择与 $m$ 无关。故有由小记录指定的颜色列表
\[
   L_i=\{c:\mu_{ci}>\delta\},\qquad
   \langle |L|\rangle\le 1/(\delta\beta^2),\quad
   \langle R1_{\{\sigma\ne\bot,\ h_{i,\sigma}\notin L_i\}}\rangle
                                 \le\lambda .                      \tag{C74}
\]
使用有限 $m$ 的共同小记录同时预测 $L,R$，下文仍记为 $L,\widehat R$；所有归一化偏差为零。这里可以直接把预测出来的整张有限色表和行指示作记录，其条件熵受原小记录控制。

**从颜色回到物理位置。** 给 $D,h,L,\widehat R$ 后，从隐藏匹配的真实条件边际独立产生 $r$ 份完整副本，另有真实匹配本身，共 $r+1$ 份条件独立同分布。副本用独立公开新带产生。对照律在给 $D$ 后令各份按原边际独立产生，并与 $h$ 独立。舍去记录，实际联合律到对照律的平均 KL 至多
\[
                (r+1)H(L,\widehat R|D,h)=o(n).
\]
确实若暂保留记录，按真实边际先产生 $D,h,L,\widehat R$，再把副本与真实匹配分别同给 $D$ 的原边际比较；每份代价为 $I(\sigma;L,\widehat R|D,h)$，此处 $\sigma$ 指整份匹配，可含符号，原匹配与 $h$ 给 $D$ 后独立。按对照给定 $D$ 及各匹配，不同位置在同一行碰同色的概率至多 $\binom{r+1}2/m$，各行独立。故实际碰色行的极限平均也至多这个数：对行指示减去此上界，逐行对数矩至多 $Cz^2$（$0<z\le1$），KL 变分除以 $nz$ 后再令 $z\downarrow0$。

记 $N_i$ 为所有 $r+1$ 份中不重复非空位置数。在 $\widehat R$ 上，不碰色时它至多为颜色列表长加每份未落入列表的指示之和；碰色行另加 $r+1$。于是
\[
   \langle\widehat R N\rangle
        \le 1/(\delta\beta^2)+(r+1)\lambda
                  +(r+1)\binom{r+1}2/m .
\]
真实伙伴不在另 $r$ 份的并中，等价于它是非空且只出现一次；每行只出现一次的份数不超过 $N_i$。由交换性，在 $R$ 上的漏失比例至多上述右边除以 $r+1$。先取 $\lambda<\delta_0/3$ 及相应 $\delta$，再取 $r$ 足够大，最后 $m$ 足够大，就得到每行至多 $r$ 个、每列至多用 $r$ 次的物理位置列表，漏失小于 $\delta_0$。目前未判别符号。

**删去不可能的位置与符号。** 把所用公开带和共同小记录加入 $D$，并仍用 $P_0$ 记共同投影。公开带独立，小记录只由 $D,Z$ 与公开带生成，所以两项 KL 只增 $o(n)$，给整字后的后验校准不变。对旧数组的共同投影也不变：增加独立带可按 J1 重抽，不提升投影范数；共同小记录本来已允许。每个列表按固定顺序列出，逐槽取两个符号 $v$。若槽中位置为 $e$，取
\[
           g_{e,v}= B1_{\{Z_e\oplus v\ne q\}} .
\]
空槽单独删去。用 (C60) 于隐藏事件 $\{\sigma=e,\ s=v\}$ 和可见 $g_{e,v}$，有 $\langle1_{\{\sigma=e,s=v\}} P_0g_{e,v}\rangle=0$。因此在 $R$ 上只保留 $P_0g_{e,v}=0$ 的槽与符号不增加实际漏失。它们在 $B$ 发生时均须满足 $Z_e\oplus v=q$，且在 $R$ 上同一位置不可能同时保留两种符号。所有删选仅需可见小记录，用 J1 的实现和下降阈值即可。

对保留的列表，给任意共同小记录后，$X$ 在每行列表上的联合律仍可按边际积表比较，归一化误差为零：由 K5 的逐列重数求和，KL 总和至多全字费用乘固定 $r$。$Z$ 与 $X$ 之差也至多乘 $r$。故在 $R$ 上用投影比较，
\[
        \beta\le P_0 B\le
            P_0 1_{\{\text{全部保留槽满足其符号}\}}
                 \le(1-a)^{|\mathcal L|} .
\]
由此得 $d_\beta$ 界。有限问题若偶有超过，截去超出部分只增趋零的归一化漏失；等号处也安全，因为 $d_\beta+1$ 给严格间隙。证明 (C71)。

最后对 $R$ 中列表的原位奇偶号用 K5 的两次乘积比较，在任意共同指示 $W$ 上，有
\[
   (1-2a)^{d_\beta}\langle W R\rangle
      \le\langle W R\,1_{\{\sigma=\bot\}}\rangle+\delta_0.
\]
给 $D,C$ 后，只要列表含真伙伴，参照奇偶号均值为零。与 $q$ 相反的固定标记在 $R$ 上没有质量，直接由 (C60)。令 $\delta_0\downarrow0$ 即得 (C72)。在原有共同空间和扩充后的共同空间中，涉及旧资料的这些比较一致。全过程在固定 $\delta_0,\lambda,\delta,r,m$ 后才取各行平均极限。

**边界。** 在 $P_0 B$ 为正但很小的行，(C72) 只给固定态的正下界，并不迫使未命中行都可由常量判对。对命中概率、真字路径和额外记录付款仍须分别证明。
