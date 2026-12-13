# The uniform lower bound: large jumps constrain small ones

Use the rules in [MODEL.md](MODEL.md). Let $0<\lambda\le1$, $p=(1+\lambda)/2$, and let $A$ have height $t$, fair mass $x$ and remaining budgets $(r,s)$. Write $w=r+2s$. The two child masses are $x+d,x-d$ with $0\le d\le\min(x,1-x)$, sorted **by fair mass**, not by controlled value. Three available policies are:

1. wait and retain both budgets;
2. spend one pre opportunity to bias the higher-mass child with probability $p$;
3. after seeing a fair proposal, retain a high one untouched and use one post attempt on a low one.

The third policy induces the same unconditional **current bit** law as the second. But its two-unit charge in $w$ applies on only half of the proposals. That distinction drives the argument.

## 1. The exact nonlocal constraint

Let $\Phi,\phi$ denote the standard normal CDF and density. For real $a$ put
$$
 G_a(u)=\Phi(\Phi^{-1}(u)+a),\qquad G_a(0)=0,\quad G_a(1)=1.
$$
For $a\ge0$, $G_a$ is increasing and concave. For every admissible split,
$$
 pG_a(x+d)+(1-p)G_a(x-d)\ \ge\ G_a(x)
 \quad\text{for all }x,d\quad\Longleftrightarrow\quad \Phi(a)\le p. \tag{1}
$$
Necessity uses $x=d=1/2$. For sufficiency, concavity makes the left side concave in $d$ for fixed $x$, so it is enough to handle $d=0$ and the largest allowed $d$.

For $z\in\mathbb R$ let $M(z)=\Phi(z)/\phi(z)=\int_0^\infty e^{zv-v^2/2}\,dv$. Hölder's inequality makes $\log M$ convex. For $u=\Phi(z)$ the logarithmic elasticity
$$
 \frac{uG_a'(u)}{G_a(u)}=\frac{M(z)}{M(z+a)}
$$
is nonincreasing in $u$ for $a\ge0$, and nondecreasing for $a\le0$. Consequently $G_a(u)/G_a(2u)$ is nondecreasing on $(0,1/2]$ for $a\ge0$, and nonincreasing for $a\le0$; differentiate its log in $\log u$. For $x\le1/2$ this gives $G_a(x)\le\Phi(a)G_a(2x)$. For $x\ge1/2$ apply the reversed inequality to $G_{-a}(1-x)=1-G_a(x)$ to get
$$
 1-G_a(x)\ge (1-\Phi(a))(1-G_a(2x-1)).
$$
Both endpoint tests follow. The constraint is global in $d$, unlike a diffusion approximation.

## 2. Endpoint regularization

Fix any finite $C\ge2$. Restrict $0\le a\le C$. Choose a small $\delta>0$, write $q=1-2\delta$, $u=\delta+qx$, $R=\phi(\Phi^{-1}(u))$, $g=\phi(\Phi^{-1}(u)+a)$, and set
$$
 F_a(x)=G_a(u)-(1-x)G_a(\delta)+x(1-G_a(1-\delta)).
$$
This is smooth on the closed rectangle, with $F_a(0)=0$, $F_a(1)=1$, $F_0(x)=x$. Put $D=\partial_x F_a$, $E=\partial_a F_a$. Direct differentiation gives
$$
 \begin{aligned}
 D &= qg/R+G_a(\delta)+1-G_a(1-\delta),\\
 -\partial_{xx} F_a&=a q^2 g/R^2,\\
 E &= g-(1-x)\phi(\Phi^{-1}(\delta)+a)-x\phi(\Phi^{-1}(1-\delta)+a).
 \end{aligned} \tag{2}
$$
For $a$ satisfying (1), the affine adjustment and the split $u\pm qd$ give the strict useful margin
$$
 p F_a(x+d)+(1-p)F_a(x-d)-F_a(x)
 \ge \lambda d\,[G_a(\delta)+1-G_a(1-\delta)]\ge\lambda\delta d. \tag{3}
$$

For sufficiently small $\delta$ depending only on $C$, $E$ is positive inside $(0,1)$, vanishes linearly at both endpoints and is bounded above by $g$. Here is a uniform check. Let $H(u)=\phi(\Phi^{-1}(u)+a)$ and $z=\Phi^{-1}(u)$. Then
$$
 H'(u)=-(z+a)e^{-az-a^2/2},\qquad
 H''(u)=(a(z+a)-1)e^{-az-a^2/2}/\phi(z).
$$
The derivative first decreases, then possibly increases. At the left endpoint $z=-L$ with $L=-\Phi^{-1}(\delta)>C$, its value is positive while the chord slope is nonpositive. At $z=L$ its negative magnitude is at least $L e^{-CL-C^2/2}$, whereas the chord magnitude is at most $\phi(L-C)/q$. For large $L$ the former is larger. Thus the derivative crosses the chord slope once, from above. The graph is strictly above the chord in the interior. Compactness, including the nonzero endpoint derivatives, gives $E\asymp x(1-x)$ uniformly, and $|\partial_a E|\le K E$ since $\partial_a E$ vanishes at both endpoints and has bounded $x$-derivative. All constants from this point may depend on $C,\delta$ and the smoothing parameter below, never on the budget, mass or $\lambda$.

## 3. Soft cap and time shift

Fix $0<\eta<1/4$. Let
$$
 B=\min\{C,\Phi^{-1}(p)/\lambda\},\qquad
 b(z)=(1-\eta)\int_0^z\frac{dv}{1+\exp((v-B)/\eta)},\qquad z\ge0 ,
$$
taking the second term in the minimum as infinity at $\lambda=1$. Since $\Phi(y)-1/2\le y/\sqrt{2\pi}$ we have $B\ge\sqrt{\pi/2}$. The integral to infinity is $(1-\eta)[B+\eta\log(1+e^{-B/\eta})]\le B$. Also
$$
 0<b'(z)\le1-\eta,\quad |(\log b')'|\le1/\eta,\quad
 0<b(z)/z\le1-\eta\quad(z>0).
$$
The function $b$ is increasing and concave with $b(0)=0$. As $\eta\downarrow0$, $b(z)/\min(z,B)\to1$ uniformly in $z>0$ and all such $B$. Indeed the ratio is minimized at $z=B$ and the integral to $B$ is at least $(1-\eta)(B-\eta\log 2)$.

**Finite lower bound.** There is a finite $S_0=S_0(C,\delta,\eta)\ge2$ such that for every height, event, pair of nonnegative integer budgets and $0<\lambda\le1$,
$$
 V_{r,s}(A)\ \ge\ F_a(x),\qquad S=t+S_0,\quad z=w/\sqrt S,\quad a=\lambda b(z). \tag{4}
$$
This is a statement at every mass and every subtree, not just at a balanced root. The bound does not posit convergence of a rescaled control process. It will be proved by verifying finite Bellman inequalities with uniform margins.

Induct on $t$ simultaneously over both budgets. At $t=0$ use the endpoints; at $w=0$ use $F_0(x)=x$. If $r+s\ge t$, **hold the same parameter $a$ fixed** down the entire tree. Use pre if available and otherwise policy 3; after any branch there are still at least as many opportunities as rounds. Inequality (3) applies since $\Phi(a)\le p$. This proves the saturated case without evaluating a child profile above the horizon. Constant events are immediate.

Suppose $1\le r+s<t$ and $0<x<1$. Put
$$
 z_+=w/\sqrt{S-1},\qquad z_{-j}=(w-j)/\sqrt{S-1},
 \qquad a_+=\lambda b(z_+),\qquad a_{-j}=\lambda b(z_{-j}),
$$
where $j=1$ for pre or $j=2$ for post and $j\le w$. Since $w\le 2(t-1)\le\sqrt S(\sqrt S+\sqrt{S-1})$, we have
$$
 z_{-j}\le z\le z_+,\quad z_+-z=(1+O(1/S))z/(2S),\quad
 0\le z-z_{-j}\le j/\sqrt S.
$$
In particular all changes are $O(1/\sqrt S)$, even as $z$ grows. Write $E_a(y)=\partial_a F_a(y)$ and use $D,E$ without arguments for their values at $(x,a)$. The logarithmic derivative bounds on $b'$ and $E$ give
$$
 \begin{aligned}
 F_{a_+}(x)-F_a(x)&=(1+o(1))\lambda b'(z) E\,z/(2S),\\
 0\le F_a(y)-F_{a_{-j}}(y)&\le(1+o(1))j\lambda b'(z) E_a(y)/\sqrt S\qquad(0\le y\le1).
 \end{aligned} \tag{5}
$$
Indeed integrate $b'$ on the corresponding intervals, then integrate $E$ in $a$ at fixed mass. At $y=0,1$ both sides on the second line vanish. All $o(1)$ here and in the local comparison tend to zero **uniformly** as the lower cutoff $S_0$ grows with $C,\delta,\eta$ fixed. In particular these are relative estimates even at tiny $x,\lambda,b'(z)$.

## 4. Choosing the action

With $D,E,R,g$ evaluated at the parent, put $h=1+\eta/3$ and
$$
 d_*=\frac{h\,b'(z)E}{D\sqrt S}.
$$
This tends uniformly to zero since $D\ge\delta$.

**Small split, $d\le d_*$: wait.** By (2), the curvature loss in averaging $F_{a_+}(x\pm d)$ rather than using $F_{a_+}(x)$ is at most
$$
 (1+o(1))\,\frac{a q^2 g}{2R^2}\,d_*^2 .
$$
Indeed $a_+/a\le z_+/z=1+O(1/S)$ by concavity, and $g/R^2$ is positive and smooth on the compact rectangle. Divide by the first gain of (5). The upper bound on the ratio becomes
$$
 (1+o(1))\, h^2\,\frac{b(z)b'(z)}{z}\,
 \frac{E}{g}\left(\frac{qg}{RD}\right)^2
 \le (1+o(1))h^2(1-\eta)^2<1
$$
for sufficiently large $S_0$. Hence the expected child guarantee covers the parent.

**Larger split, $d>d_*$: intervene.** Compare first to the tilted continuation at unchanged parameter $a$:
$$
 T=p F_a(x+d)+(1-p)F_a(x-d).
$$
For pre the actual inductive continuation is the same expression with $a$ replaced by $a_{-1}$. For post it is
$$
 \tfrac12 F_{a_+}(x+d)+
 \tfrac12\left[\lambda F_{a_{-2}}(x+d)+(1-\lambda)F_{a_{-2}}(x-d)\right].
$$
The retained high branch is at least its value at $a$ since $E\ge0$. For a charged child $y=x\pm d$, use $E_a(y)\le E+K d$ by the bounded spatial derivative; this is an **additive** comparison, not division by a small $E$. Line (5) gives the same total loss from $T$ in both policies:
$$
 (1+o(1))\,\lambda b'(z) E/\sqrt S+O(\lambda d/\sqrt S). \tag{6}
$$
The coefficient of the first term is $1$ for pre and $\tfrac12\cdot2=1$ for post. Use pre whenever available, and otherwise post. No fractional expenditure or expected-budget relaxation has been made.

For small $d$, the ideal gain $T-F_a(x)$ is at least $\lambda dD-K'\lambda d^2$ by (2), since $a\le C\lambda$. Choose a fixed $d_0>0$ sufficiently small that this is at least $(1-\eta/8)\lambda dD$ for $d\le d_0$. From $d>d_*$ and $D\ge\delta$, (6) is at most $(1/h+o(1))\lambda dD$. The margin $(1-\eta/8)h>1$ covers it. For $d>d_0$ use (3) at $a$: the gain is at least $\lambda\delta d_0$, while the cost is $O(\lambda/\sqrt S)$. The same sufficiently large $S_0$ works throughout the induction. This proves (4).

## 5. Removing the regularizations

At $x=1/2$ we have
$$
 F_a(1/2)-1/2=\Phi(a)-1/2-\tfrac12\big[G_a(\delta)+G_a(1-\delta)-1\big].
$$
The bracket vanishes at $a=0$ and its derivative is at most $2\phi(L-C)$ for $L>C$. Since $\Phi(a)-1/2\ge a\phi(C)$ on $[0,C]$, the relative loss can be made arbitrarily small by taking $\delta\downarrow0$ for fixed $C$.

The target gain is $M=\min\{\Phi(\lambda w/\sqrt t)-1/2,\lambda/2\}$. First truncate the argument to $\lambda C$. If $B=C$ and truncation matters, the retained fraction is at least $2[\Phi(\lambda C)-1/2]/\lambda\ge2[\Phi(C)-1/2]$ by concavity, because $M\le\lambda/2$. This tends to one as $C\to\infty$. If $B<C$ the cap at $\lambda B$ is exactly the requested minimum. The shift from $\sqrt t$ to $\sqrt{t+S_0}$ and the soft cap each lose at most their relative argument loss, by the same concavity. For any prescribed tolerance choose $C$, then $\delta,\eta$, then a sufficiently large fixed $S_0$, finally take $t$ large. This gives $V_{r,s}(A)-1/2\ge (1-o(1))M$ uniformly in $r,s\ge0$, $r+s\ge1$ and $0<\lambda\le1$ for every balanced event. No division by a positive constant independent of $\lambda$ or $w/\sqrt t$ was used.


The analytic verification above is a written argument. [Potential.lean](Potential.lean) proves the finite profile-to-policy induction and the cost cancellation algebra. [Finite.lean](Finite.lean) instantiates that induction unconditionally with a different, elementary profile, with explicit time shift $9$. It does not assert a kernel proof of the Gaussian estimates.
