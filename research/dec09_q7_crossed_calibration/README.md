# Q7/Q15: when a crossed reference calibrates the novelty test without per-record truth

**Result.** Even two mutually independent witnesses with certified marginal
RMSE can leave innovation variance and witness contamination unidentifiable
when each physical change is unknown. For a polarity-reversible reference
with persistent common error and unknown private variances, **three
predeclared additional reads** suffice and two do not if the common error
is certified orthogonal to the two errors of interest. If it can be
coupled to them, the exact minimum becomes **four**. This is a population
covariance design requirement per matched calibration panel, not a claim
that a handful of total records estimates covariance precisely.

## 1. Same physical change, two different error quantities

Retain the [Q7 novelty-test](https://github.com/20171806011/EM-FloatFormer/commit/9c631d62044b2679c2e9008ff33500ec11b73caa)
notation: $A$ is the ordinary old-to-current contrast, $C$ is the
candidate operational witness, and in common calibrated units
$$A=\Delta+D,\qquad C=\Delta+\zeta.$$
The unknown true change $\Delta$ can vary arbitrarily per panel. The
errors are jointly centered Gaussian with a stable covariance model
across independent panels. Our calibration targets are
$q=\operatorname{Var}D$ and $c=\operatorname{Cov}(D,\zeta)$.
For the Q7 shared-error versus innovation comparison, $q-2c$ is the
signed residual-variance separation; an independently bounded absolute
covariance needs $q-2|c|>0$ or the quantitative power margin. $q,c$ have
units of *squared* calibrated receiver units.

All measurements compared inside a panel must refer to the **same**
old/current state difference; disjoint receiver systems or separate
windows are not permission to assume this. A recorded numerical estimate
is read once in a panel and reused consistently to construct its
contrasts; a particular reread is not a new low-noise sample. There
are no extra old raw truth values or per-panel physical labels in the
calculator. This is not a proof of acquisition ancestry.

### Counterexample: two fair, well-calibrated witnesses can both miss innovation

Take $k$ ordinary matched witnesses $C_j=\Delta+\zeta_j$ and suppose their
individual error variances are known. Let $T=\operatorname{Cov}(\zeta)$,
which is determined by these marginal variances and the variances of the
state-canceling differences $C_i-C_j$. Let $\Gamma$ be the covariance
of the observed differences $(A-C_j)_j$, $d=\operatorname{diag}(\Gamma-T)$,
and $c_\bullet=\operatorname{Cov}(D,\zeta)$. Necessarily
$$
\Gamma-T=q\mathbf1\mathbf1^T-\mathbf1 c_\bullet^T-c_\bullet\mathbf1^T,
\qquad c_\bullet=(q\mathbf1-d)/2.
$$
Thus off-diagonals require $(\Gamma-T)_{ij}=(d_i+d_j)/2$, but give no
additional equation for $q$. With $T\succ0$ the exact feasible
contrast-law values of $q$ are the nonnegative solutions of
$$4q\ \ge\ (q\mathbf1-d)^T T^{-1}(q\mathbf1-d),$$
intersected with any independent bound such as $q\le4\sigma^2$ for
equal old/new marginal receiver variance $\sigma^2$. This is a closed
quadratic interval when nonempty. It is sufficient, not just a
moment relaxation: take Gaussian $\zeta$ with covariance $T$ and
construct $D=c_\bullet^TT^{-1}\zeta+U_0$ with independent variance
$q-c_\bullet^TT^{-1}c_\bullet$. One matched witness gives the usual
triangle interval; adding more with known marginal error does not in
general identify the hidden split.

For $k$ mutually independent witnesses with equal known variance $v$
and $\Gamma=T=vI$, the exact allowable interval without an extra receiver
bound is $0\le q\le4v/k$. In particular, with **two** witnesses and
$v=\sigma^2$, the carried-error case $D=0$ has residuals
$(-\zeta_1,-\zeta_2)$; the fresh-error case $D=\zeta_1+\zeta_2$ has
$ (\zeta_2,\zeta_1)$ and the same joint residual law. The two physical
witness errors remain mutually independent and have the same correct
marginal RMSE. In the latter world one can realize independent old/new
errors as $S-D/2,S+D/2$ with independent $S$ of variance $v/2$.
Their actual difference variance is $q=2v$.

**Don't claim more than the gap proves.** The two worlds need not have
equal *full raw laws at a fixed known* $\Delta$. A known state variance,
many independent repetitions of one fixed $\Delta$, or genuine truth
labels may identify more from absolute levels. With an arbitrary
different unbounded change per panel, the indistinguishability is
also a **uniform** finite-sample obstruction, not just a decision to
drop useful columns: use independent proper $N(0,L^2)$ priors for the
unknown per-panel changes. For any fixed number of panels, rescale
one absolute coordinate per panel by $L$ and keep the contrast vector
unchanged. As $L\to\infty$, this absolute coordinate tends to independent
standard noise and the contrast law persists. Equal contrast laws give
the same limit in total variation when nondegenerate. If a contrast
law is singular, the same argument applies on its common linear
support: discard identically zero directions in both laws. Consequently
no test of fixed-size calibration panels uniformly beats its size
when trying to separate those endpoints from raw levels alone.
This does not assert identical conditional raw distributions at
different fixed physical changes.

## 2. A physical cross that repairs it, without an absolutely calibrated truth

The additional reference chain can make actual polarity-reversed reads.
After gain normalization its output is
$$ Z_{\pm,j}=\Delta\pm U+V_j, $$
where $U$ is one persistent error common across all reference shots
in **one** panel. Each $V_j$ is private to an actual shot, uncorrelated
with the other private errors and with $(D,\zeta,U)$, and can have a
different unknown variance. Neither the common error variance nor
any operating marginal error variance is presumed known here.
A physically reversed response of $\Delta$ while leaving an internal
additive offset unchanged before re-signing the output has this
normalized form. This is the principle of known
[polarity-reversal calibration](https://pmc.ncbi.nlm.nih.gov/articles/PMC4959397/),
not a claim of an implemented RF polarity switch. Negating recorded
bytes or allowing the state to change between signs does not implement
it. Ordinary [triple/quadruple collocation](https://doi.org/10.1029/97JC03180)
is the broader statistical context; the three-versus-four count below is
for this specific **shared-offset polarity menu**.

### When the common error is orthogonal: three additional shots, exactly

If $\operatorname{Cov}(D,U)=\operatorname{Cov}(\zeta,U)=0$, take
$+,+,-$, keeping all shots distinct. For each $B\in\{A,C\}$,
compute
$$
\frac{\operatorname{Cov}(A-Z_{+,1},B-Z_{+,2})
     +\operatorname{Cov}(A-Z_{+,1},B-Z_{-,3})}{2}.
$$
The persistent variance contributes $+\operatorname{Var}U$ and
$-\operatorname{Var}U$ to the respective covariances. Private
same-shot errors never appear on both sides of either term.
This recovers exactly $q$ for $B=A$, and $c$ for $B=C$.

Two opposite shots still do not suffice in this unknown-variance
model. Write $v=\operatorname{Var}\zeta$, $u=\operatorname{Var}U$ and
$w_j=\operatorname{Var}V_j$. For signs $+,-$, use the entire
contrast basis $(A-Z_+,C-Z_+,Z_--Z_+)$. Its covariance is unchanged
by adding $s$ to $(q,v,c,u)$ and subtracting $2s$ from both private
variances. But $q-2c$ changes by $-s$. With only one polarity, the
even simpler ambiguity transfers common variance $s$ into $u$ and
subtracts $s$ from $(q,v,c)$. Thus no one- or two-shot fixed sign menu
is uniformly sufficient.

### When the common error can couple: four additional shots, exactly

For two disjoint opposite-polarity pairs, average **within** each pair
to get $W_1,W_2=\Delta+$ private averages. The same $U$ cancels exactly
even if it is correlated with $D$ and $\zeta$. Now use different pairs
on opposite sides of each product:
$$
q=\operatorname{Cov}(A-W_1,A-W_2),\qquad
c=\operatorname{Cov}(A-W_1,C-W_2),\qquad
v=\operatorname{Cov}(C-W_1,C-W_2).
$$
These identities also apply if two genuinely separate clean references
already exist: then use them directly as $W_1,W_2$; four shots are
**not** a claim about a richer instrument menu. A single clean extra
reference **with known variance** can also suffice: subtract that
variance from the same-reference cross-products if both relevant
cross-error terms are certified zero. Neither rule follows from a new
acquisition timestamp.

For the lower bound consider $+,+,-$ (or reverse all signs, renaming
$U$). Put $r=\operatorname{Cov}(D,U)$ and $t=\operatorname{Cov}(\zeta,U)$.
In the full contrast basis
$$
(A-Z_{+,1}, C-Z_{+,1}, Z_{+,2}-Z_{+,1}, Z_{-,3}-Z_{+,1}),
$$
add $s$ to each of $(q,v,c,u,r,t)$ and subtract $4s$ from $w_3$ only.
Every covariance in the contrast basis is unchanged, yet again
$q-2c$ changes by $-s$. For example use base $(q,v,c,u,r,t)=(4,4,2,4,0,0)$
and private variances $8$ each, and compare $s=1$ with $s=-1$:
both latent error matrices are strictly diagonally dominant and
positive definite and the intended margin has opposite signs.
Same-sign-only designs already have the simpler ambiguity above.
With both gauges the conditional means of the contrasts are zero,
their joint Gaussian contrast laws **exactly** agree, and the
proper-broad-state argument in §1 applies to raw levels too.
These are exact minima for **fixed predeclared polarity schedules**,
not a theorem about an arbitrary adaptive hardware query menu.

### What is and is not missing when the marginal RMSE is known

If $v=\operatorname{Var}\zeta$ is already independently known and the
same calibrated law will be used, **one matched difference already
identifies the signed margin**:
$$q-2c=\operatorname{Var}(A-C)-v.$$
Do not buy extra crossover shots merely to estimate this one already
identified number in one regime. The hidden split $q,c$ (or
$q-2|c|$, where a sign-independent covariance cap is needed) can
still matter when qualifying the Q7 sensor model against a separately
specified innovation scale. Conversely, finding $q>0$ and some $c$
in a calibration does not prove that either transfers to a different
device, temperature, bias coupling or witness freshness class.

If one must identify **both $q$ and $c$** with $v$ already known,
the minimum is **one** added reference shot for orthogonal $U$,
**two** opposite-polarity shots for coupled $U$. In the orthogonal
case, $\operatorname{Var}(C-Z)-v$ is the entire reference-error
variance; subtract that from $\operatorname{Var}(A-Z)$ and
$\operatorname{Cov}(A-Z,C-Z)$, respectively. With coupled $U$, put
$R_A=A-Z_+$, $R_C=C-Z_+$, $W=Z_--Z_+$. Then
$$
\begin{aligned}
u&=v+\operatorname{Cov}(R_C,W)-\operatorname{Var}R_C,\\
q&=u+\operatorname{Var}R_A-\operatorname{Cov}(R_A,W),\\
c&=u+\operatorname{Cov}(R_A,R_C)
      -\tfrac12[\operatorname{Cov}(R_A,W)+\operatorname{Cov}(R_C,W)].
\end{aligned}
$$
Zero auxiliary shots determine only the signed margin, not the
split. For one coupled shot, shifting $r$ by $s$, $q$ by $2s$ and
$c$ by $s$ leaves the whole contrast covariance and known $v$ intact.
Small signed perturbations of an interior covariance are feasible,
so one shot cannot identify the split. These savings rely on the
known witness RMSE applying to this same declared regime, not a
nominal spec from a different chain.

## 3. A finite-sample planning gate, not a data claim

For the four-shot design or two truly clean reference lanes, form
$R=A-W_1$ and $S=A-2C+W_2$. The mean-free product has
$E[RS]=M=q-2c$. Declare independently justified bounds
$\operatorname{Var}R\le B_R$ and $\operatorname{Var}S\le B_S$.
For $N$ independent complete calibration panels the mean product
$\widehat M$ has variance at most $2B_R B_S/N$ by the Gaussian
fourth-moment identity. Hence with
$r_N=\sqrt{2B_RB_S/(N\delta)}$, a declaration
$\widehat M-r_N>0$ has false certification probability at most
$\delta$ when $M\le0$. If $M\ge\gamma$ and $2r_N<\gamma$, this
conservative rule certifies with probability at least $1-\delta$.
For an absolute covariance margin also form $S'=A+2C-3W_2$ to estimate
$q+2c$, splitting the calibration error allowance over the two
predeclared inequalities. This is a sufficient Chebyshev budget,
not an optimal-rate claim or the later novelty test's false-new rate.

A planning fixture $q=4,c=1,v=2$ and clean averaged-reference variance
1 gives $M=2,B_R=5,B_S=9$ (squared common units), so conservatively
$N>1800$ independent panels for certification at gap 2 with 5% error.
Repeated bytes and multiple analyses of one physical panel do not
increase $N$. An audit can validate phase convention, change matching
and lineage assumptions, but it is not allowed to designate
“same state” from output agreement. Independent matched event/time
proof from [Q15](https://github.com/20171806011/EM-FloatFormer/commit/3eb3145627550526761a74ff52a2473af4ae64c0)
is complementary to this error-covariance protocol, not provided by it.

## Reproduce and proof boundary

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --version
lean --trust=0 -DwarningAsError=true CrossedCalibration.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The rational checker independently reconstructs contrast matrices,
checks exact masking endpoints with known white witnesses, verifies
strictly positive definite covariance charts with opposite margins,
and replays crossed designs with unequal private variances. Lean
4.19 verified fifteen algebraic statements: invariant covariance
charts at two and three shots, hidden margin shifts, the fixed
polarity recovery identities under both coupling contracts, cancellation
of the unknown physical level, and the white-witness constraint and the known-RMSE recovery/minimality identities.
Gaussian identifiability, covariance-model-to-physical qualification
and the finite statistical confidence argument are written, not fully
formalized. No `sorryAx`, capture, hardware action, archive access,
empirical covariance estimate, or physical qualification claim.
