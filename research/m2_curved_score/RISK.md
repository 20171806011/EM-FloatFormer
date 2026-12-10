# Original-risk budget, self-consistent tube, exponent

Let $\mathcal H$ be the high-slope message event $|k_m|\ge k_*$, and define $g=d_i/k_m$ on it, zero otherwise. All expectations include original source, uniform query, independent protocol seeds and Gaussian noises. Put $e=f-T_t-g\sigma G$, and $P=(\mathbb E e^2+\ell^2)^{1/2}/r$. On the high event the tube center $f-gY$ is observable to the proof oracle without $Q$. Its difference from $Q=T_t-gX+\ell E$ is $e-\ell E$. Independence of $E$ gives original unconditional error for this tube center at most $r^2P^2$. Also
$$\begin{aligned}
\mathbb E (f-T_t)^2
 &= \sigma^2\mathbb E g^2+\mathbb E e^2+2\sigma\mathbb E[gG e],\\
|\mathbb E[gG e]|
 &= |\mathbb E[\mathbf1_{\mathcal H}gL(f-gY-Q)]|
 \ \le C k_*^{-1} S_* rP .
\end{aligned}$$
Indeed $e=(f-gY-Q)+\ell E$ on $\mathcal H$, $g,G$ are independent of $E$ jointly, and $f-gY-Q$ is measurable with respect to the conditioning coordinates. $g$ is independent of $G$ (not necessarily of the source), even if it depends on seeds, message and bin. By $|k_m|\le1$, on $\mathcal H$, $g^2\ge d_i^2\ge d(S)^2-C h$, so $\mathbb E g^2\ge D^2-C(h+\Pr(\mathcal H^c))$. Using the **original protocol's** budget at critical equality $\sigma^2D^2=r^2$, not an oracle risk bound, gives
$$\mathbb E e^2/r^2\le C\big[h+\Pr(\mathcal H^c)+ k_*^{-1}P S_*\big]. \tag{R}$$

Write $B=\int_0^1\mathbb E(\mathbb E_G f(Y)-T_t)^2dt$, with the inner smoothing at fixed source and seeds. Since $g$ has no dependence on $G$, $B\le \mathbb E e^2$ by conditional Jensen. Conversely, choose one query in $[0,1/4]$ and one in $[3/4,1]$ with individual mean squared bias at most $5B$ each (if $B=0$ choose a zero point a.e.). They are fixed after averaging source/seed risk. The universal curvature sublevel estimate on their noiseless smoothed readers gives $B\ge cN^{-4/3}$: the event of both squared biases totaling at most $20B$ has mass at least half, but for each message its $z$ length is $O(\sqrt B)$ and its $(s,x)$ projection area $O(B^{1/4})$. Uniformity in $|t-u|\ge1/2$ follows by dividing both readers and the residual tolerance by $u-t$. At $B=0$ take a positive threshold and pass to zero.

### All slopes bounded away from zero

Take $k_*=b_*>0$, $\mathcal H$ of full mass. Put $x=r^{1/25}$, $h=x^7$, $\ell=x^{26}$. Then $h^2\ell^{-3/2}=x^{-25}=1/r$. It suffices to treat $N\le x^{-39}$; otherwise the claimed lower bound already holds. Here $X=N r^2 k_*^{-2}P/h\le C x^4 P$. From $|g|\le 3/k_*$ and the original risk, $P=O(1)$; also $P\ge\ell/r=x$, so $X\ge c x^{44}$. Write $J=1+\log(1/r)$. Equations (R),(S) give
$$P^2\le C[x^7+x^2+P S_*],\qquad
P\le C[x+J^{1/2}(x^4P)^{1/5}].$$
If $P\le 2Cx$ there is nothing to do. Otherwise subtract $Cx$ and take fifth powers, divide by $P>0$, then take fourth roots. Thus $P\le C x J^{5/8}$. Now
$$cN^{-4/3}\le B \le r^2 P^2\le C r^{52/25}J^{5/4}.$$
Equivalently $N\ge c r^{-39/25}J^{-15/16}$. The two factors (noise precision versus squared error precision) are not confused: the bit coefficient is half of $39/25$.

### Arbitrarily small/zero slopes in affine schedules

Suppose $N\le r^{-3/2-1/320}$ and put $w=r^{1/40}$. The low event $|k_m|<w$ concerns the fixed endpoint pair $(0,1)$. The geometry estimate (G), with $H=\sigma/w$ and $A=r^{-3/1280}$, gives $\Pr(\mathcal H^c)\le Cr^{3/640}$. Indeed $Ar/H=O(Aw)=O(1)$, and $NA^2r^2 H^{-1/2}\le C A^2 r^{-1/320} w^{1/2}=C r^{3/640}$.

Apply (F),(S),(R) on $\mathcal H$ with $k_*=w$, $\ell=r$, $h=r^{1/4}$. Here $P\le C/w$ by triangle inequality and $P\ge1$, so $X\le C r^{1/4-1/320-3/40}=C r^{55/320}$ and $X\ge r^{7/4}$ for small $r$. Hence $S_*/w\le C J^{1/2} r^{3/320}=:s_r$. Put $z=\|e\|_2/r$, so $P\le 1+z$. Equation (R) gives $z^2\le C(r^{3/640}+s_r+z s_r)$. Absorb the last term with $2ab\le a^2+b^2$; as $s_r=O(r^{3/640})$, $B\le Cr^{2+3/640}$. Conversely the assumed cache cap forces $B\ge c r^{2+1/240}$, impossible for sufficiently small $r$ since $3/640>1/240$. This excludes the indicated finite-resolution cap and implies the claimed lower coefficient. This estimate is deliberately conservative, not a sharp transition for slope distributions. It does not suppose the conditional risk on the low-slope cells is at most the entire-budget average.
