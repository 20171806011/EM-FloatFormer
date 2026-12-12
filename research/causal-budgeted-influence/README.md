# Two budgets for causal changes to a fair binary sequence

**When do resources compose, and when does observing the current bit change their price?** A controller wants a specified Boolean event to occur. On each of $n$ positions it can either spend a pre opportunity before seeing a proposal, or inspect a fair proposal and decide whether to spend a post opportunity. A pre choice emits its preferred bit with probability $(1+\lambda)/2$. A post attempt changes the observed bit with probability $\lambda$. An attempt costs one even if it fails. Keeping the proposal costs nothing and preserves the full budget. There are at most $r$ pre and $s$ post attempts **on every path**, never both on one position.

The controller knows the event. Write $V_{r,s}(A)$ for its optimal success probability, $x=|A|/2^n$ for the fair probability, and
$$
 D_n(r,s,\lambda)=\min_{x=1/2} V_{r,s}(A)-1/2.
$$
This is a minimum over balanced events, not a formula for each event. The order of play, boundary cases and exact event-wise recursion are in [MODEL.md](MODEL.md).

## Three findings

**1. Forced moves have an exact joint law.** At $\lambda=1$ and any number $m$ of successful words, one event minimizes the value simultaneously for **all pairs** $(r,s)$. Take the initial segment of size $m$ in order by weight, then lexicographically by increasing element list, reading the largest coordinate label first. Put $d=\max(n-r,0)$. Project successively onto the zero section at the largest remaining coordinate until dimension $d$; call the resulting count $P_{n\to d}(m)$. Write $Q_d(k)$ for the minimum size of a closed one-step Hamming neighbourhood at size $k$. Then
$$
 \min_{|A|=m}V_{r,s}(A)=2^{-d}Q_d^{\,s}(P_{n\to d}(m)).
$$
The two operations commute with the appropriate dimension change. The [proof](HARD.md) and [kernel-checked recursion and attainment](Hard.lean) do not assume a graph inequality as an axiom.

**2. Partial strength breaks simultaneous optimality.** For every $0<\lambda<1$ and $n\ge3$, no balanced event minimizes both the one-pre value and the fully supplied value. Equality for the latter forces every conditional fair mass to be zero, one half or one. In that case any nonempty budget already gives $(1+\lambda)/2$. Otherwise one pre gives strictly less and a full supply gives strictly more. [Proof and finite counterexamples](FINITE.md) · [Lean dichotomy](Dichotomy.lean).

**3. A different composition law emerges asymptotically.** Write $w=r+2s$. Uniformly in all integer $r,s\ge0$ with $r+s>0$ and $0<\lambda\le1$, as $n\to\infty$,
$$
 \boxed{D_n(r,s,\lambda)=(1+o(1))
 \min\left\{\Phi\left(\lambda\,\frac{w}{\sqrt n}\right)-\tfrac12,\;\frac{\lambda}{2}\right\}.}
$$
Here $\Phi$ is the standard normal CDF. The assertion is **relative** even if $\lambda$ and $w/\sqrt n$ both vanish. The sharp estimate is a **written proof**: [lower](LOWER.md) and [upper](UPPER.md). A separate unconditional finite result is fully checked in Lean: at every fair mass,
$$
 V_{r,s}(A)\ \ge\ x+\lambda\,x(1-x)\frac{r+2s}{r+2s+\sqrt{n+9}}.
$$
See [operational_floor](Replay.lean). Neither estimate converts $w$ into a literal finite budget. At $n=5,\lambda=1/2$, equal weights $(2,0)$ and $(0,1)$ have exact balanced excesses $3/16$ and $5/32$.

The coefficient two comes from timing: a post trial can imitate the same current tilt by spending only on the less favorable half of proposals. The unused half keeps its continuation resources. The **coordinate cap** matters just as much. With $r+s\ge n$ the exact balanced excess is $\lambda/2$; with zero opportunities or zero strength it is zero.

## What switches?

Odd majority (ignore one trailing bit if needed) witnesses the Gaussian regime. A coordinate witnesses the cap. The leading crossing for $0<\lambda<1$ occurs at $w/\sqrt n=\Phi^{-1}((1+\lambda)/2)/\lambda$. Near it the finite ordering can depend on the budget split even when $w$ is the same. [UPPER.md](UPPER.md) gives the exact finite comparison in the relevant range, the signed second-order term, and infinite families on opposite sides. The second-order statement compares **these two events**, not all optimizers.

## Context and limits

* In [Lichtenstein, Linial and Saks (1989)](https://doi.org/10.1007/BF02125896), [Theorem 3.3 and Section 6](https://www.academia.edu/51390710/Some_extremal_problems_arising_from_discrete_control_processes), pure pre control already has simultaneous extremizers. They discuss partial influence with bias $\epsilon=\lambda/2$, the one-opportunity interpolation, and the difficulty of intermediate budgets. The statement here for $s=0$ describes the **balanced asymptotic value** and two witnessing regimes. It does not classify all finite optimizers, all masses at partial strength, or establish priority for resolving a historical question.
* [Etesami, Gao, Mahloujifar and Mahmoody (2021), binary-message result](https://opencryptology.org/2021/1464/versions/20240114T061328Z.pdf#page=1) treat full replacement after a proposal, including sharp threshold masses and computational aspects. [Harper (1966)](https://doi.org/10.1016/S0021-9800%2866%2980059-5) is the classical cube vertex-isoperimetric source. No novelty is asserted for the single-mode full-control laws or the classical geometry.
* The [preceding stopping-price result](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/README.md) used the same integer charge $c_n(m)$. The present one-pre excess at mass $m/2^n$ is exactly $\lambda c_n(m)/2^n$ ([selective_one](Replay.lean)). Multiple opportunities require a different analysis. These are abstract finite probability models, not a theorem about physical energy, arbitrary memory resources or unobserved external signals.

## Check the package

[Verification scope and toolchain](COVERAGE.md) · [exact finite record](EXACT.json) · [Lean record](LEAN.txt) · [fresh replay](FRESH.txt) · [integrity manifest](SHA256SUMS).

Run `bash verify.sh --cpu` with Python 3.10+, or `bash verify.sh --fresh` with the prebuilt Lean 4.36.0 and mathlib setup. No network, external data or GPU is used.
