# EP · 真实预读样本给出的内生幅度控制

**范围。** 本节首先给出样本与剩余字相关时的非渐近比较，允许任意重用、任意自适应分支和任意稀有度。然后把 GP 的外部激活包络替换成**原律上按激活量计的被预读风险**，不是逐字最大次数。此版本仍是单向后验测试；暂不假定双库有已知配对。风险条件不为零，也没有由此得到一般双库反向。

## EP1　换样本的有限比较

给有限背景 $D$、字 $X\in\{0,1\}^n$ 及由 $D$ 指定的两个积表 $Q,\widetilde Q$；单点概率和补概率至少 $\nu>0$，两表单点概率之差至多 $t$。在每个背景指定至多 $n$ 行，行号集 $I$。行 $i$ 有确定查询树、实际支撑 $T_i(x)$（大小至多 $k$）及由该行问答和 $D$ 决定的幅度 $a_i(x)\in[0,1]$。置
\[
 A(x)=\sum_{i\in I} a_i(x),\qquad B=E A(X)>0,\qquad
 K_Q= E D_{\rm KL}(P_{X|D}\Vert Q),\quad L=1+\ln(n/B).
\]
独立按概率 $p\in(0,1/2]$ 抽行 $S$，按固定次序预读所抽各行的完整问答，记 $H$（含 $S$）及已读位置并集 $C=C(S,X)$。允许其他任意的末字 $Z$，只要求 $(D,H)$ 边际与原样本相同，且 $Z_C=X_C$，即它重放 $S$ 得同一 $H$；不要求按什么过程由 $X$ 到 $Z$。写
\[
 \overline A=E A(Z),\qquad
 J=E D_{\rm KL}(P_{Z_{C^c}|D,H}\Vert\widetilde Q_{C^c}).
\]
有常数 $C_\nu$ 使
\[
 \frac p2\overline A\le 2pB +K_Q+J+
 C_\nu\left[t^2 k p\overline A+
 t\sqrt{k p\overline A\{J+p(B+\overline A)[L+\ln(2/p)]\}}\right].       \tag{EP1}
\]
特别当 $t^2 k[L+\ln(2/p)]$ 足够小（只依赖 $\nu$），有
\[
                    \overline A \le 10 B+10(K_Q+J)/p .                 \tag{EP2}
\]
常数 10 留有富余。这里不为所有预读位置支付 $t^2|C|$。

**证明。** 给 $D$，令 $\nu_p(S)$ 为独立抽签的概率，考虑联合参考
\[
 R(S,x)=\nu_p(S) Q_{C(S,x)}(x_C)\,
                     \widetilde Q_{C(S,x)^c}(x_{C^c}).
\]
这是先按 $Q$ 跑完所抽行，再按 $\widetilde Q$ 补齐其余位的概率，因为预读路径是柱。实际 $(S,Z)$ 到该参考的平均 KL 至多 $K_Q+J$，由先给 $H$、数据处理及链规则。

以下固定 $D,x$。对每个 $i\notin S$，再以概率 $r_i=p a_i(x)/2$ 独立选入 $U$。记
\[
 b_i=-\ln(1-r_i),\quad
 d_i=\ln\left(1-\frac{(1-p)r_i}{p(1-r_i)}\right),\quad
 G=\sum_{i\notin S} b_i+\sum_{i\in S}d_i,\quad
 \ell_e(x_e)=\ln\frac{Q_e(x_e)}{\widetilde Q_e(x_e)} .
\]
在 $i\in S$ 的公式中也用 $r_i=p a_i(x)/2$，只是该行不可能进 $U$。令 $C'=C(S\cup U,x)$。扩充参考 $R$，即在给 $S,x$ 后按上述核产生 $U$，有精确恒等式
\[
 E_R \exp\left(G+\sum_{e\in C'\setminus C}\ell_e(x_e)\right)=1 .        \tag{EP3}
\]
事实上给 $x$ 后固定新名单 $S'=S\cup U$。未进 $S'$ 的行上 $(1-r_i)e^{b_i}=1$。进 $S'$ 的行，对「原本就在 $S$」或「后来进 $U$」两种选择求和，得到
\[
 e^{d_i}+\frac{1-p}{p}\frac{r_i}{1-r_i}=1 .
\]
这里抽样概率比来自 $\nu_p(S)/\nu_p(S')$；新列上的乘积似然比把原两段参考改成 $S'$ 的两段参考。所有树使用同一个固定字，故旧并集包含于新并集，即使实际分支任意依赖此前回答也不另计费用。求和即证。

实际也用同一核补 $U$，额外 KL 为零。由 $b_i\ge p a_i/2,\ d_i\ge -a_i$（对数内所减项至多 $a_i/2$），且 $E\sum_{i\in S}a_i(Z)=pB$，熵变分给
\[
 \frac p2\overline A-2pB \le K_Q+J-
                         E\sum_{e\in C'\setminus C}\ell_e(Z_e).
\]
末项不可把新增列直接当作独立掩码。在给 $D,H$ 后只报 $U$，有 $E|U|\le p\overline A/2$ 和
\[
 H(U|D,H)\le C p(B+\overline A)[L+\ln(2/p)].
\]
后式用逐行二值熵、凹性及 $x\ln(en/x)$ 在 $0\le x\le n$ 单调，以上界 $p(B+\overline A)/2\le n$ 代入。给 $U$ 以后，余位至 $\widetilde Q_{C^c}$ 的费用至多 $J+H(U|D,H)$。在此参考下重放 $U$，只在首次访问新位时累加 $-\ell_e$，共至多 $k|U|$ 项；每步条件均值 $D_{\rm KL}(\widetilde Q_e\Vert Q_e)\le C_\nu t^2$，中心化增量绝对值至多 $C_\nu t$。以倾斜方差给出的条件对数矩界 $C_\nu s^2 t^2$ 迭代，再按熵变分取最优 $s>0$，即得 (EP1)。零乘积处取连续极限即可。用平方配方将含 $J$ 根式付为 $J+C_\nu t^2 k p\overline A$，其余根式至多 $C_\nu t\sqrt{k[L+\ln(2/p)]}\,p(B+\overline A)$，吸收到 $p\overline A/4$ 内即得 (EP2)。

## EP2　只看原律的充分条件

用 GP1 的参数、费用 $K$、$R=k/L$、互异目标位置和树，**不要求** (GP0) 的幅度上包络。实际支撑含本位（可额外读一次，计在 $k$ 内）。令 $a_i=|f_i|$，$N_i(x)=\#\{j\in I:i\in T_j(x)\}$。取 $0<\alpha\le1$，假设
\[
 E\sum_{i\in I} f_i(X)(J_i-\eta_i(X_i))\ge\alpha B .
\]
若某 $m\ge1$ 满足
\[
        E\sum_{i\in I} a_i(X)\,1_{\{N_i(X)>m\}}\le \alpha B/4,          \tag{EP4}
\]
则有常数 $c_{\nu,\alpha}>0$ 使
\[
       kK\ \ge\ c_{\nu,\alpha}B
           \left[1+\min\{\ln_+ R,\ k/m\}\right].                         \tag{EP5}
\]
因此 $m\le C k/\ln(e+R)$ 时有 GP1 的普通对数，常数可依赖 $C$。这不约束激活集外的列重数，不要求真律支撑外的逐字控制。更直接地，取
\[
 p=(\alpha/16)\min\{\ln(e+R)/k,\ 1/m,\ 1\}.
\]
(EP4) 可替换成
\[
 E\sum_{i\in I} a_i(X)\{1-(1-p)^{N_i(X)}\}\le \alpha B/2 .                \tag{EP6}
\]
(EP4) 推出 (EP6)，因为 $pm\le\alpha/16$。也可从一开始只在 $W$ 指定的子族做检验、抽签、计重和计幅度。

**证明。** 常数阶 $kK\gtrsim_{\nu,\alpha}B$ 用 GP 首节的两赋值比较，它不依赖上包络。反设 (EP5) 失败，沿序列 $R\to\infty,\ k/m\to\infty,\ K/(pB)\to0$。取
\[
           1+kK/B\ll T\ll kp,\qquad \mu=T/k ,
\]
这里 $\ll$ 表小阶，故 $T=o(\ln R),\ \mu=o(p)$。独立抽取 (EP1) 的 $S$，对所抽行公开预读真实路径 $H$。该预读只用 $W$ 和真字，故按 GX2 以 $(W,H)$ 为小背景、$(W,H,Y)$ 为大背景，删除全部已读列后两笔余位费用之和不增。只保留本位未读的测试，旧树遇已读位就代入已知值。记保留的原幅度期望为 $B'$；(EP6) 给 $B/2\le B'\le B$，且保留的收益至少 $\alpha B/2\ge\alpha B'/2$。因为给真字后 $i$ 被预读的概率正是 $1-(1-p)^{N_i(X)}$。必要时在已删位置补不会被查询的独立理想对，使长度仍取原 $n$。

现在按 GP2–GP8 对余位使用上述 $T$、$B'$ 和收益常数 $\alpha/2$，取幅度常数 $C_0=24$。该过程中的另一次真实抽签与本节公开样本不同。记 $L'=1+\ln(n/B')$，$R'=k/L'$，有 $R/(1+\ln2)\le R'\le R$。在 GP3 首次退出前，条件费用 $K_s\le 32 C_0\mu B'$。将 GP 的内部抽签及填充位忘掉，把已读真值放回，所得当前整字满足 (EP1)，其中 $D=(W,Y)$，$J\le K_s$，$\widetilde Q=Q^s$，$t=s$ 可取
\[
 0\le s\le (R')^{3d}/k,\qquad d=10^{-7}(\alpha/2)/(32C_0).
\]
因 $kp\to\infty$，有 $\ln(2/p)\le\ln(2k)$；全段
\[
 t^2 k[L+\ln(2/p)]\le R^{-1+6d}\{1+\ln(2k)/L\}
                         =o(1)
\]
（$k=RL$）。于是 (EP2) 给整字幅度期望至多 $10B+o(B)\le 24B'$，当然也控制保留行的幅度。故 GP3–GP5 的首次退出论证在整个区间成立，后续 GP6–GP8 不变，矛盾。此处先固定常数，再令 $\mu/p\to0$，没有假设公开样本与末字独立。

**限定。** 公共预读只用于单向后验测试；(EP6) 正是预读在测试目标上的消耗，不能删去。例如每个块的 $k$ 行都访问同一整块，则 $N_i=k$，$kp\to\infty$ 时即使所有行总幅度固定，保留比例仍趋零。这不是原双库问题的反例。对于非单向得分，仅 (EP1)–(EP3) 的比较可直接用；要另行验证得分、另一方向和被读列是否可付。有限算术见随附 check_f2p_empirical.py，不能由其推断渐近首次退出步骤。
