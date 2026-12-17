# 逆重叠加权的局部碰撞界

沿用 [固定起点 §3–4](../m2_stein_closure/THEORY.md) 的离散查询、源区间、冻结种子和三角筛选。下述推导针对连续查询的任意可测协议。它只使用原模型允许的单次读数。文末列明从局部界到消息数下界的计数损失。

## 设定和一项可直接证伪的条件

在所选源区间记导数下界为 $m>0$，各源区间的加权二次平均开方为 $D_*$。本网格的风险单位是 $\tau^2=m^2r^2/D_*^2$。对一条消息和主查询 $t_0$，令 $\alpha=a(M,t_0)$，$\mu$ 为均匀查询 $j/P$ 在动作空间中的概率推送，$\nu_x$ 为同一推送给每个查询赋权 $R_j(x)/(P\tau^2)$ 后的测度。$R_j(x)$ 已对测量噪声取期望。两源点 $x,x'$ 均通过原三角筛选，参数 $0<A<1,\ \beta=2/3$。它们的 $v-\alpha s$ 在同一个宽 $\eta\sigma$ 的格中。令 $u=|s-s'|>0,\ \lambda=u/\sigma$，写 $d>0$ 为动作的缩放半径，要求 $d/\lambda\le\ell$ 以便使用筛选；$P=\lceil r^{-2}\rceil$。

取含 $[\alpha-d/\lambda,\alpha+d/\lambda]$ 的区间 $I$。三测度在 $I$ 上的平均密度分别为
$$
p=\mu(I)/|I|,\quad q=\nu_x(I)/|I|,\quad q'=\nu_{x'}(I)/|I|.
$$
把测度按零延伸到整个实轴，包括端点动作附近。假定这三个密度有固定上界，并在每个子区间 $B\subset I$ 上满足
$$
\lambda\,\bigl|\theta(B)-b\,\mathrm{len}(B)\bigr|\le \xi,\qquad
(\theta,b)\in\{(\mu,p),(\nu_x,q),(\nu_{x'},q')\}.
\tag{S1}
$$
这里 $\mathrm{len}(B)$ 是区间长度，区间可任取开闭端点。这是主计数证明考察的一个尺度上的条件。本文不要求测度具有密度。

设二元高斯的重叠函数及其加权代价为
$$
H(y)=\tfrac12 e^{-y^2/8}\,\mathbb E\,\mathrm{sech}(yG/2),\qquad
J_\eta(d)=\int_0^d{dz\over H(z+\eta)} .
$$
若
$$
A^3(\kappa D_*)^2d^3>6J_\eta(d), \tag{S2}
$$
则存在 $\xi_0,r_0>0$，在 $\xi\le\xi_0$ 和 $r\le r_0$ 时，两点碰撞与 (S1) 不相容。常数可依赖固定的裕量、密度上界、先验和筛选参数。

## 一次权重抵消及网格方差

取 $B_z=[\alpha-z/\lambda,\alpha+z/\lambda]$，记缩放距离 $z_j=\lambda |a(M,t_j)-\alpha|$。三角权 $K=(1-z_j/d)_+$ 在动作轴上的积分为 $d/\lambda$。由 $K$ 的水平集和 (S1)，$\lambda\int K\,d\theta=bd+O(\xi)$。筛选分别在两点给出
$$
p\ge A(2/3+q/3)-O(\xi),\qquad
p\ge A(2/3+q'/3)-O(\xi). \tag{S3}
$$

在 $B_d$ 内取权 $w_j=1/H(z_j+\eta)$，外部权为零。这个权有界，给定 $d,\eta$ 后其总变差有限。确切地，设 $f(z)=1/H(z+\eta)$，它在 $[0,d]$ 上光滑递增，则
$$
w=f(d)\mathbf 1_{B_d}-\int_0^d f'(z)\mathbf 1_{B_z}\,dz .
$$
因此对 (S1) 中任一测度
$$
\left|\lambda\int w\,d\theta-2bJ_\eta(d)\right|
\le (2f(d)-f(0))\xi . \tag{S4}
$$
特别地，以 $\tau^2$ 为单位，两状态之和的加权网格风险乘以 $\lambda$ 至多是 $2J_\eta(d)(q+q')+O(\xi)$。

在同一查询下两点的传感器均值相距至多 $(z_j+\eta)\sigma$。由于 $H$ 递减，成对风险下界为 $H(z_j+\eta)|\Delta z-t_j\Delta F|^2$。在 $B_d$ 内乘以 $w_j$ 恰好留下整个平方目标差。令 $k=P\mu(B_d)$，对该动作球内的 $k$ 个不同网格查询，任意实数中心 $t_*$ 的均方差之和除以 $P$ 至少为 $((k/P)^3-(k/P)/P^2)/12$。这来自排序后相邻查询的间隔至少 $1/P$ 和等间距 $k$ 点的方差。取 $t_*=\Delta z/\Delta F$ 并用 $|\Delta F|\ge m\,u$，得
$$
\frac{\lambda}{\tau^2}\langle w_j(R_j(x)+R_j(x'))\rangle_j
\ \ge\ \frac{(\kappa D_*)^2}{12}
\left(M^3-\frac{\lambda^2}{P^2}M\right),\qquad M=\lambda\mu(B_d).
\tag{S5}
$$
(S1) 给出 $|M-2dp|\le\xi$。由于 $p$ 有界，$M$ 也有界，$\lambda\le (\log 2)/(\kappa r)$，离散修正为 $O_\kappa(r^2)$。联立 (S3)–(S5) 后有
$$
(\kappa D_*)^2d^3p^3
\le 3J_\eta(d)(q+q')+O(\xi+r^2)
\le 6J_\eta(d)(3p/A-2)+O(\xi+r^2).
\tag{S6}
$$
因 $y^3-3y+2=(y-1)^2(y+2)\ge0$ 对 $y=p/A\ge0$ 成立，(S6) 右边至多为 $6J_\eta(d)(p/A)^3+O(\xi+r^2)$。由 (S3)，充分小的 $\xi$ 保证 $p\ge A/3$。若 (S2) 有严格裕量，可先选 $\xi_0$ 再选 $r_0$，使总误差小于 $\big((\kappa D_*)^2d^3-6J_\eta(d)/A^3\big)(A/3)^3$。这证明所称局部排除。

## 有理证书与全局推论的范围

取 $d=171/50,\ \eta=1/100000$。[证书](shell_certificate.py) 调用固定起点的整数高斯重叠包围；新增的 256 格积分采用正的修正弦线。具体地，$|H''|<2$ 在 $[0,d+\eta]$ 上成立，将两端下界各减去 $(d/256)^2/4$ 后所得弦线处处低于 $H$。在正半轴 $u\mapsto 1/u$ 凸，取修正端点倒数的弦线就从上方包围了 $1/H$，其积分由有理梯形和精确给出。由此
$$
J_\eta(d)\le\frac{224317133072661453965919}{12800000000000000000000},\qquad
\sqrt{6J_\eta(d)/d^3}<1.621297466859231959<1.62130 .
$$
完整命令为本目录下的 `python -B shell_certificate.py`。[运行记录](SHELL_CHECK.txt)

在固定 $\kappa D\ge1.62130$ 时可先取足够细的固定源划分，再取 $A<1$ 足够接近 1，保持 (S2) 的严格裕量。两个状态的风险测度可完全不同，故坏层列表也可依状态而异。计数时可按每个状态的列表分组；在 $O(\log(1/r))$ 层中选至多固定 $B$ 层仅需 $O((1+\log(1/r))^B)$ 个组。这个论证给出位数除以 $2\log_2(1/r)$ 的极限 $1$，计数中保留该对数幂损失。固定 $\kappa$ 的隐含常数、$B$ 与有效起始尺度均可依赖参数；临界等号 $\kappa D=1$ 的未知上下界仍然适用。
