# 同一机、两张表：把高精度与整档名字分别做到

下文均用严格模式。首次读 $T=N-1$，所以每台机器都已启动，年龄 $s_0=T-\tau$。两表均从**第二拍**取得叶码，否则用 $1/2$，按[模型 第 2 节](MODEL.md)解码。共 $2K-1$ 个叶码和一个空名，合计 $2K$。比较准确率时用假想无限延续叶码的无条件均方误差 (2)，再加错过概率乘 $1/64$，无需将叶码准确和确实读到当成独立事件。

## 1. 少量附加名字换取原精度，确定性

取
$$
h=\left\lceil16K/\lfloor\sqrt D\rfloor\right\rceil,\quad
d=hHB,\quad w=a-8d,\quad u=32/\sqrt D .
$$
于是 $h/K=d/\Delta\le u\le1/8$，$w\ge(1-u)a$。将 $[0,N)$ 从左切成长度为 $w$ 的格，最后一格可缩短。所需名字数至多
$$
M_+=\left\lceil(1+2u)J+1\right\rceil\le2J ,
$$
因为 $(1+2u)(1-u)\ge1$，而 $N=Ja+3a/8$。每格右端点（不含）为 $V_0$，预约
$$
t_{V_0}=V_0-1+t_0+4d .
$$
所有预约严格晚于 $T$，最早为 $b-4d-1$，最晚不迟于 $T_{\max}$。这是[父包整数预约](https://github.com/20171806011/EM-FloatFormer/blob/93998a08e17f8539201947fb82f32159c9b52b86/research/causal-register-gauge/BUILD.md)在 $N=m$ 的首种情形。

在首拍，若仍处于前计时，读到已成功数 $y$、试次内拍号 $\phi$，将
$$
\widehat\tau=\operatorname{clip}_{[0,N-1]}(T-\phi-yHB)
$$
所在格写成预约。任何其他状态一律选择第一格。考虑好事件
$$
|P-t_0|\le d,\quad F\le d,\quad |V-a|\le d,\qquad |Y_k-k/B|\le h,
$$
其中 $k=\lfloor s_0/H\rfloor$，$Y_k$ 是前计时假想续跑 $k$ 次完整试次的成功数。真实机器若还在前计时，则 $y=Y_k$、$\phi=s_0\bmod H$，所以 $|\widehat\tau-\tau|\le d$；否则 $\tau\le T-t_0+d<3\Delta+d<w$，应选首格。预约年龄必在 $[t_0+2d,b-2d)$，因此确实持有。对坏路径也只用合法预约，不临时改表。

**尾概率。** 若独立二项和的均值 $\mu'\le2v_0$，$0<c\le v_0$，单侧偏差至少 $c$ 的概率至多 $\exp[-c^2/(12v_0)]$。确实令 $z=1\pm c/(4v_0)$，用 $z^S$ 的 Markov 界和 $\ln z\ge (z-1)/z$，对数上界是 $(\mu'-4v_0)c^2/(16v_0^2z)$；阈值为负的下尾直接为空。

前计时在 $(n\pm h)B$ 个试次的均值为 $(n\pm h)\theta_1$；后计时在 $(8K\pm h)B$ 个试次的均值为 $(8A\pm h/A)\theta_2$。前缀 $Y_k$ 的均值为 $(k/B)\theta_1$，$k/B\le n+3K$。由 $1-\theta_i\le K^{-11}$，相对未衰减均值的绝对改动分别不超过 $h/4,h/(4A),h/4$。每个时长越界由对应端点成功数未达或过早达到目标所包含。于是前计时和前缀取 $(v_0,c)=(n,3h/4)$，后计时取 $(8A,3h/(4A))$，均满足均值及偏差条件。指数分别至少
$$
9h^2/(192n)\ge 12D,\qquad 9h^2/(1536A^3)\ge 3A/(2D)\ge10D
$$
（用 $h^2D\ge256K^2$）。共六个单侧事件，另加比较树时长超过 $d\ge\zeta/2$ 的概率 $K^{-10}$，合计至多 $7K^{-10}\le K^{-6}$。末名解码的风险不超过
$$
16\left(\frac{1+24/63}{256K^2}+\frac1{64K^6}\right)\le\frac1{8K^2}.
$$

## 2. 正好 $J$ 个预约名，随机设计

用一个名字给首次已不在前计时的路径，预约 $T+\Delta$，含意外读到空态。其余 $J-1$ 个名字给前计时路径。令 $S_0=a+G$，则 $N\le(J-2)S_0$，因为 $JG\ge1024a$。在一切观测之前抽一个与实际物理过程无关的均匀整数 $u_0\in[0,S_0)$，作为预约表的预定平移。若计预定随机设计的描述长度，这是一次 $S_0$ 选一，不是消耗过的任何实测数据；不声称只用一个公平位。这份表与 $T$ 固定后，**仍只有预约序号能传递首次信息**。不把 $u_0$ 作为数据交给末名解码器。

若首拍在前计时，照第 1 节计算 $\widehat\tau$，令
$$
i=\left\lfloor\frac{\widehat\tau+u_0}{S_0}\right\rfloor\in\{0,\ldots,J-2\}.
$$
名字 $i$ 的预约为将下式截到 $[T+1,T_{\max}]$：
$$
t_i^{\rm raw}=t_0+a/2-u_0+iS_0+\lfloor S_0/2\rfloor.
$$
这是按名字查表，不是将偏移估计传到第二拍。

令好事件为 $|P-t_0|\le\Delta,\ F\le\zeta/2,\ |V-a|\le\zeta/2$。概率至少 $1-4/D^2-\xi_0$。在该事件上，年龄 $m$ 必在持有期；且 $T+1-\tau\le m\le T_{\max}-\tau$，所以截断原本在持有期的预约不会使它失效。若首拍已不在前计时，年龄在 $P$ 到 $t_0+3\Delta$ 之间，增加 $\Delta$ 足以走出比较树且未到擦除点。

若仍在前计时，先固定机器输入。给定 $\widehat\tau$，
$$
t_i^{\rm raw}=t_0+a/2+\widehat\tau+
 \left(\lfloor S_0/2\rfloor-((\widehat\tau+u_0)\bmod S_0)\right).
$$
括号内平移 $d_0$ 在 $S_0$ 个相邻整数上均匀。记 $e_0=|\widehat\tau-\tau|+|P-t_0|+\zeta$。若 $|d_0|+e_0<a/2$，原始预约一定落入真实的叶子持有期。至少 $a-2e_0-1$ 个平移满足该严格条件，右边为负时仅用平凡下界。

对首拍仍在前计时的事件 $C$，由第 1 节的**未条件化**前缀和二项方差，
$$
\mathbb E[|\widehat\tau-\tau|\mathbf1_C]
\le HB\,\mathbb E|Y_k-k/B|
\le HB\left(\sqrt{k\pi_1}+(k/B)(1-\theta_1)\right)\le2G.
$$
由 [MODEL (3)](MODEL.md) 另有 $\mathbb E|P-t_0|\le2G$。故统一的错过概率至多
$$
\frac{S_0-a+8G+2\zeta+1}{S_0}+\frac4{D^2}+\xi_0
\le\frac{10G}{a}+\frac4{D^2}+\xi_0\le\frac2D .
$$
风险至多 $16[(1+24/63)/(256K^2)+2/(64D)]\le1/D$，对每个固定偏移和真值均成立。这里对平移取平均，不是只在一个给定起点分布下得到平均性能。
