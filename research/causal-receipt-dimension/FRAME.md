# Sharp witness size by a rational calibrated construction

Fix $k\ge3$. Use $k$ labels, $k+1$ old histories indexed by $\star,1,\ldots,k$, and one optional read. We construct a strictly positive joint tag-bit channel. One explicit nonnegative tolerance works for **every proper subgroup**, but fails for the whole group even with randomized policies and arbitrary public fees. We use the [all-price radius reduction](RADIUS.md).

## 1. Reports, signs and calibration

Let $u=1/k$, $0<t\le 1/(4000k^2)$, $a=t/4$, and choose three distinct labels $\ell,r,z$. Define

$$
p_o=\mathbf1_{\{o=r\}}-\mathbf1_{\{o=\ell\}},\quad f_o=p_o/4,\quad
\sigma_\star(o)=1,\quad \sigma_i(o)=2\mathbf1_{\{o=i\}}-1 \quad(1\le i\le k).
$$

Set the centered posterior at history $i$ to $\mu_i=f+a\sigma_i$. It lies strictly between $-1/2$ and $1/2$. Every row's squared report error at $f$ equals $a^2$ if its probabilities sum to one. We need **simultaneous** fairness and equal informed value, not merely a collection of abstract ellipsoids.

For each row separately write $A=\sigma_i(\ell)$, $B=\sigma_i(r)$, $C=\sigma_i(z)$ and $S_i=\sum_o\sigma_i(o)$. Adjust only the first three designated masses from uniform:
$$
q_i(\ell)=u+tX,\qquad
q_i(r)=u+tY,\qquad
q_i(z)=u-t(X+Y).
$$
Here $X,Y$ are correction coefficients, unrelated to the target bit. Other masses stay at $u$. Solve
$$
\begin{aligned}
[1-t(A-C)]X-[1+t(B-C)]Y&=u S_i,\\
(1-2tA)X+(1+2tB)Y&=2u(A-B).
\end{aligned}
$$
Substitution gives exactly
$$
\sum_o q_i(o)\mu_i(o)=0,\qquad
\sum_o q_i(o)\mu_i(o)^2=(2u+t^2)/16=:U.
$$
For the first equation expand the mean of $p+t\sigma_i$ and divide by $t$. For the second use $\sigma_i^2=1$ coordinatewise: the uniform cross term is $2ut(B-A)$, and the two correction differences relative to the zero pole are $1-2tA$ and $1+2tB$.

Each of the four bracketed or parenthesized coefficient magnitudes is between $1/2$ and $3/2$. The determinant is a sum of two positive products and is at least $1/2$. The two right sides have magnitude at most 1 and 4 respectively. Cramer's rule gives $|X|,|Y|\le15$. In particular
$$
|q_i(o)-u|\le v:=40t,\qquad kv\le u/100 .
$$
Thus every tag has positive probability; the strict posterior bounds give positive probability for each truth value at every tag. For any prescribed contrast cap $R>1$ one can take a positive rational $t$ small enough for $(u+v)/(u-v)\le R$. The construction is rational for rational $t$.

## 2. Lower bound: the full group cannot improve at all

For a proposed displacement $y$ put
$$
T=\sum_o y_o,\qquad M=\sum_o |y_o|,\qquad
L_i(y)=\sum_o q_i(o)\sigma_i(o)y_o.
$$
Expansion gives
$$
E_i(f+y)=a^2-2aL_i(y)+\sum_o q_i(o)y_o^2.
$$
If all rows improve strictly, every $L_i(y)>0$. But
$$
|L_i(y)-u\,\sigma_i\cdot y|\le vM .
$$
Hence, with $b=vM$, the all-positive row requires $uT+b>0$ and the other rows require $2uy_j-uT+b>0$ for every $j$. These imply $uy_j>-b$, whence $uM\le uT+2kb$. Since $kb\le uM/100$, this forces $uT\ge0.98uM$. Summing the other rows gives $(k-2)uT<kb\le0.01uM$, a contradiction for $k\ge3$. Therefore the full radius equals $a^2$, achieved by $f$.

## 3. Upper bound: every deletion improves by a uniform amount

If history $\star$ is removed choose $y=-\mathbf1$. If history $j$ is removed use $y_j=2-k$, $y_o=1$ elsewhere. In both cases $\sigma_i\cdot y\ge1$ for every remaining row, $\sum_o |y_o|\le2k$ and $\max_o |y_o|\le k$. Thus $L_i(y)\ge u-2kv\ge u/2$. With $s=a u/(2k^2)$ use the report $f+s y$. Each remaining error satisfies
$$
E_i(f+sy)\le a^2-aus+k^2s^2
=a^2\left(1-\frac{1}{4k^4}\right)=:\epsilon_* < a^2.
$$

Any proper subgroup fits in one such deletion. The inequalities are for a **single inclusive tolerance $\epsilon_*$**. In particular the example does not rely on switching a strict endpoint convention. Since the full-group minimum is $a^2$, even common independent lotteries fail there. The old name width in this example at $\epsilon_*$ is exactly two: one name fails, while any division into two nonempty parts works.

For $k=3$, $t=1/36000$, the full cost is $1/20736000000$ and the common proper-subgroup cap is $323/6718464000000$. These small numbers certify a geometric distinction, not a large performance effect. The construction and its strict threshold are formalized in [Calibration.lean](Calibration.lean) and its dependencies.
