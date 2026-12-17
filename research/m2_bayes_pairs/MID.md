# 中间查询间距的共同有利面积

给定一个完整锚 $I=[s_i,s_i+h]$、内部窗口 $J$ 和任意两题 $t>u$。固定一个在两题上都有大振幅的组合，取两个投影系数的实辐角 $\theta_t,\theta_u$。在这个锚上它们与实际源位置无关。置
$$
z=(s-s_i)/h,\quad y=v/\sigma,\quad
\phi_i=y+\theta_i-is/\sigma\quad(i=t,u),\qquad
d=(t-u)h/\sigma.
$$
下面的几何界对任意这两个辐角一致。在 $d_0\le d\le4\pi$、$0<d_0\le4$、$|J|/\sigma\ge8\pi$ 时，取 $e=d_0/4$。两个余弦均至少为 $e/16$ 的源在 $I\times J$ 中所占的面积份额至少为
$$
\frac{e^2}{4096\pi}.
$$
应用中固定 $d_0=1/4096$。每一对题可有各自的有利状态，面积下界对所有题对一致。两题使用同一标签和同一源状态。

**纵向。** 令 $w(z)=(\phi_u-\phi_t)/2=b+qz$，其中 $q=d/2\in[2e,2\pi]$。恒等式 $\sin e=\sin(b+e)\cos b-\cos(b+e)\sin b$ 给出 $\max(|\cos b|,|\cos(b+e)|)\ge e/4$，这里用了 $\sin e\ge e/2$。在 $z_0=0,e/q$ 两点中取达到此界的一点，得 $z_0\le1/2$。由余弦的 Lipschitz 常数为一及 $q\le 2\pi\le8$，整个 $[z_0,z_0+e/64]$ 上有 $|\cos w(z)|\ge e/8=:a$。

**横向。** 写 $\phi_{u,t}=y+m(z)\pm w(z)$。对每个上述 $z$，依 $\cos w$ 的正负选 $\theta=0$ 或 $\pi$，使 $\cos(\theta+w)=\cos(\theta-w)=|\cos w|$。任意 $y$ 窗口 $[L,L+4\pi]$ 中，总能取 $c\in[L+\pi,L+3\pi]$ 满足 $c+m(z)\equiv\theta\bmod 2\pi$。整个 $[c-a/2,c+a/2]$ 上两余弦都至少为 $a/2$。长度 $W=|J|/\sigma\ge8\pi$ 的窗口含有 $\lfloor W/(4\pi)\rfloor\ge W/(8\pi)$ 个内部不相交的完整块，所以共同好集的横向长度至少为 $Wa/(8\pi)$。对纵向好区积分再除以 $W$ 得所述面积份额。取弧心只用来估计真实标签的有利源集合；编码器不接收题对或弧心。

**形式化。** [MidPhase.lean](MidPhase.lean) 的 `mid_area` 以联合好集的零一指标为被积函数，在 $[0,1]\times[L,L+W]$ 上核验其二维 Lebesgue 迭代积分下界。中相位 $m$ 仅须可测，初始半相位 $b$ 任意。该文件独立导入 Mathlib；`longitudinal_block` 核验纵向区间，`transverse_block`、`transverse_fraction` 核验横向区间与任意长窗口的实际积分。由 $(s,v)\mapsto (z,y)$ 的常数 Jacobian 得到原矩形中的同一份额；这是书面换元。投影辐角代入，以及由矩形好集转为含对称残差标签的原先验质量，见总报告。
