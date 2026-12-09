# Active coherent switching can do some of the arithmetic, but not for free

**Result.** One first-probe comparison can already beat the $1/2$
affine error floor for a preselected frame on the same physical task.
More generally, with $K$ allowed second directions, the best possible
noiseless error with unrestricted fixed affine coefficients has
**infimum** $R_K\sim\pi/(4K)$, an explicit weighted covering radius.
No finite library computes the product exactly. A bound $G$ on the
readout coefficient of the second scalar imposes an additional
$\Theta(1/(1+G))$ scale even with arbitrarily many directions. The
sensing rule is genuinely adaptive, but only uses predeclared
comparisons; the readout never sees the selected address.

## 1. What is and is not adaptive

Use [the same coherent signed hybrid task](https://github.com/20171806011/EM-FloatFormer/commit/403966bd00e7d49a182b9572c29ffbc9965f621d).
All old reference signs are retained. Fix a queried sign; multiplication
by this already known sign can be incorporated into the fixed
coefficients, so analyze $xy$ on $x^2+y^2\le1$ in normalized real
mode amplitudes. The live state is unknown and stable over the two
genuine coherent measurements. The first axis is **fixed to
the coordinate $x$**; we do not optimize it over rotations.
After reading $x$, choose one of at most $K$ prerecorded unit-norm
directions $(a_i,b_i)$ on that same state. Receive its signed scalar
$r=a_i x+b_i y$. Every direction is a genuine paid linear measurement,
never a dummy zero/synthetic feature, a power measurement, or a
precomputed product. No free knowledge of total live power.

The decoder only gets $x,r$, and outputs the **same affine**
$c+\alpha x+\beta r$ across all second actions. It does not receive
the action/address, selected comparator table output, hidden gain,
nonlinear feature of $x$, or a route-conditioned offset or coefficient.
The proof of the lower bounds allows arbitrary choice based only on
$x$; the construction uses only fixed ordered thresholds. All new
measurement and estimation are **noiseless** in the theorem.
Write $\mathcal E_{K,G}$ for infimal worst absolute error when
$|\beta|\le G$; other coefficients may be arbitrary fixed values.
The library and coefficients are optimized before the episode.
This does not promise a gain for every pre-existing finite menu,
or turn the number of available directions into measured energy
or memory. A threshold implementation may use ordinary comparisons
to select its prepared hardware direction; its discrete control
states are an explicitly allowed resource.

## 2. Exact reduction to a priced library

For a fixed first report $x$ the feasible second mode ranges over
$|y|\le w(x):=\sqrt{1-x^2}$. If direction $i$ is chosen, the
exact worst fiber error is
$$
 \left|c+x(\alpha+\beta a_i)\right|+
 w(x)\left|x-\beta b_i\right|.
$$
This follows by evaluating the two endpoints of the linear error
in $y$. Even with arbitrary routing, dropping the nonnegative first
term gives the lower bound
$$
 R_K=\min_{z_1,\ldots,z_K\in[-1,1]}
       \max_{-1\le x\le1} w(x)\min_i|x-z_i|.
$$
Any center $\beta b_i$ outside $[-1,1]$ may be clipped for that
lower bound, which can only decrease distances. The objective
is continuous on the compact center set, so $R_K$ is attained
as a covering radius.

For the converse, fix any $\beta=G\ge1$, $\alpha=-G$, $c=0$ and
prepare
$$
 (a_i,b_i)=\left(\sqrt{1-z_i^2/G^2},z_i/G\right).
$$
The controller picks the nearest center by comparisons at the
sorted midpoint boundaries, with fixed ties; the decoder never
gets $i$. The whole computation is $G(r-x)$, so the slope is
$z_i$ and the only bias is $Gx(\sqrt{1-z_i^2/G^2}-1)$, of magnitude
at most $z_i^2/G\le1/G$. These are true unit directions precomputed
once, not live coefficient choices. A zero center represents a
real unit-axis read, not a zero sensor. If distinctness from the
first axis is required, perturb such a center before design and
take the infimum over arbitrarily small perturbations; the error
bound changes by at most the perturbation. Consequently
$$
 R_K\le\mathcal E_{K,G}\le \min(1/2,R_K+1/G)\quad(G\ge1),
 \qquad \mathcal E_{K,\infty}=R_K
 \quad\text{as an infimum}.
$$
The $1/2$ bound uses a constant readout, ignoring the two **real**
reads. No equality at finite coefficient is implied by the
unbounded construction.

**A small exact demonstrator.** Two unit directions
$(4/5,\pm3/5)$ selected by sign of $x$ and the single readout
$(5r-4x)/9$ yield $(\operatorname{sgn}x)y/3$, with either sign
at zero. Their worst error is exactly $1/3$, already below
the preselected affine floor. On $|x|\le1/3$ use $w\le1$;
on $|x|>1/3$, if $w\ge1/2$, use $|x|w\le1/2$ to get
$w(|x|-1/3)\le1/3$; if $w<1/2$, use $|x|-1/3\le2/3$.
At $x=0$, $|y|=1$ attains the bound. This is a constructive
bound, not a claim this particular two-state design optimizes
$R_2$. Even one-state optimal error remains $1/2$, as proved
in the preselected study.

## 3. Exact $(\pi/4)/K$ constant, including the endpoints

We give the argument because the weight vanishes at $x=\pm1$;
a pointwise density approximation does not by itself prove
a uniform minimax constant. First $R_K\le1/K$ by equally
spaced midpoints; on $[-1/2,1/2]$ the weight is at least
$\sqrt3/2$, so $K$ intervals of radius $2R_K/\sqrt3$ must
cover a unit-length interval. In particular $R_K\ge
\sqrt3/(4K)>0$ for every finite $K$.

For the upper asymptotic, fix a partition into $L$ intervals
of lengths $h_\ell$ and weights $w_\ell^+=\max_{I_\ell}w$.
Choose a target radius $\rho$ and use at most
$1+h_\ell w_\ell^+/(2\rho)$ equal-spaced midpoints in
interval $\ell$ (round up, and use one if needed). They
cover their whole interval at radius at most $\rho$
in the weighted metric. For $K>L$ take
$\rho=\sum_\ell h_\ell w_\ell^+/[2(K-L)]$.
The total is at most $K$. Take $K\to\infty$ and then refine
the partition for the integral upper bound.

For the lower asymptotic, fix $\delta>0$ and restrict to
$[-1+\delta,1-\delta]$, where $w\ge m_\delta>0$. Intersect
each nearest-center cell with this interval. The nonempty
parts are intervals of length at most $2R_K/m_\delta$,
because their points are within $R_K/m_\delta$ of the same
center. On such a piece with minimum weight $m$,
length is at most $2R_K/m$ and the maximum weight is at most
$m+\omega(2R_K/m_\delta)$, with $\omega$ a modulus of
continuity for $w$. Its weight integral is at most
$2R_K[1+\omega(2R_K/m_\delta)/m_\delta]$. Sum over at most
$K$ pieces and take $K\to\infty$ at **fixed** $\delta$;
then let $\delta\downarrow0$. Together the two inequalities give
$$
 \lim_{K\to\infty}K R_K=\tfrac12\int_{-1}^1\sqrt{1-x^2}\,dx=\pi/4 .
$$
One cannot read this continuum limit off the finite synthetic grid
in the replay; large $K$ on a fixed grid under-samples small cells.

## 4. A fixed coefficient bound cannot be bypassed by more switching

Even an unlimited library of unit directions cannot beat
$3/[512(1+G)]$ with a fixed readout whose $|\beta|\le G$.
Suppose its uniform error is $E\le1/2$ (larger errors already
satisfy this bound). At each selected first report
$x\in\{\pm1/4,\pm1/2,\pm3/4\}$, write $A=\beta a_i$,
$B=\beta b_i$, so $A^2+B^2=\beta^2$. At these six values
$w(x)\ge1/2$. The fiber inequality forces
$$
 |B-x|\le2E,\qquad |u|:=|c+x\alpha+xA|\le E.
$$
The inferred circle residual is a polynomial **independent** of
which switch was selected:
$$
 P(x)=x^4+(c+x\alpha)^2-\beta^2 x^2
      =x^2(x^2-B^2)+u^2-2uxA .
$$
At the selected six points, using $|A|,|B|\le G$ and $|x|<1$,
its absolute value is bounded by
$2E(1+G)+E^2+2EG\le5(1+G)E$.
Average $P(x)$ and $P(-x)$: at $t=x^2$ this is
$Q(t)=t^2+(\alpha^2-\beta^2)t+c^2$.
The weights $(5,-8,3)$ at $t=(1,4,9)/16$ cancel both lower
terms and leave **$15/32$**. Their total absolute weight
is 16, so $\frac{15}{32}\le16\cdot5(1+G)E$ as claimed.
No cancellation requires the same second direction at $x$ and $-x$.
This rules out exact recovery at finite coefficient even by an
infinite comparison set or enormous fixed first coefficient.
Combined with the construction and the constant estimator for $G<1$,
the uniform order is $\mathcal E_{K,G}=\Theta(1/K+1/(1+G))$.
For example adding directions alone is not the same as lifting
the coefficient cap.

**Calibration caution, not a noise theorem:** with the first
report fixed, an additive second-read error $e$ changes the
output by exactly $\beta e$. A nearly parallel library and
large subtraction may therefore be numerically fragile.
The displayed rates presume exact coherent amplitude, exact fixed
coefficients, and noiseless measurements; they are not a claim
that arbitrarily large coefficients are practical.

## Prior boundary and reproduction

[403966bd](https://github.com/20171806011/EM-FloatFormer/commit/403966bd00e7d49a182b9572c29ffbc9965f621d)
proved the affine floor when all directions are preselected. It
does not prohibit a route depending on the first observation:
this result quantifies exactly how that one physical change
affects the same fixed readout class. [M7 fixed-frame simulation
8150932](https://github.com/20171806011/EM-FloatFormer/commit/8150932d30d6dbc5293981b1c44b513d038826b0)
uses unrestricted arithmetic and an old encoder seeing the calibrated
state; simulating this switching in software from its two fixed
observations would itself be an added nonlinear operation.
[Adaptive parity read volume](https://github.com/20171806011/EM-FloatFormer/commit/97bcd6dfe0c239fcc3e66b6762957433afa8cba3)
counts a different finite cache/routing resource. No conclusion is
made about a first probe on an arbitrary rotated axis, a measured
power budget, or a native Stage 10 qualification.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true AdaptiveArithmetic.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks eight finite algebra facts: endpoint interval
implication, the scaled circle residual, cancellation by the even
quartic guard, its required nonzero maximum, and the fixed
compensating-coefficient identities. The real interval reduction,
continuous high-resolution integral, global envelope composition and
physical calibration assumptions are written proof. The replay
solves a rational finite interval-cover problem at its exact
breakpoints, tests the two-direction and near-parallel unit-probe
constructions and the six-point residual witness. It is not a
numerical proof of the continuum limit. No hardware, real capture,
model inference, native edit or measured energy.
