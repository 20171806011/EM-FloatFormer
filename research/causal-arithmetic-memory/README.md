# Arithmetic controls the price of a stable filter

Fix any **real** calibrated accuracy $1/2\le w\le1$. Let $M_w(\varepsilon)$ be the least number of persistent pre-read names needed to keep conditional excess at most $0<\varepsilon\le1$ at **every finite observed word**. The writer is deterministic and homogeneous. It can stop, take one independent physical reference, rewrite to three possible post-read names, and then answer one of two late binary questions. The benchmark is the full-history optimum at that same word and that same **actual** accuracy $w$.

The rate $\Theta(1/\varepsilon)$ is **not** common to all irrational accuracies. Let $\|x\|$ denote distance to the nearest integer and define
$$
 D(w)=\liminf_{d\to\infty}d\,\|dw\|,\qquad
 V(w)=\liminf_{\varepsilon\downarrow0}\varepsilon\,M_w(\varepsilon).
$$
For this fixed experiment, with absolute constants,
$$
 \boxed{\quad D(w)/2^{22}\ \le\ V(w)\ \le\ 145\,D(w)/2.\quad}
$$

* **Uniform rate.** $M_w(\varepsilon)=\Theta_w(1/\varepsilon)$ exactly when $w$ is badly approximable: $\inf_{d\ge1}d\,\|dw\|>0$. The upper constant is uniform; the positive lower constant may depend on $w$.
* **Recurrent cost.** At every irrational $w$, $\limsup_{\varepsilon\downarrow0}\varepsilon M_w(\varepsilon)\ge2^{-25}$. At every rational it is zero, since a finite exact machine exists.
* **Oscillation.** At every irrational that is not badly approximable, the normalized price has lower limit zero but upper limit bounded away from zero. The raw width is monotone as tolerance tightens. It is **the product $\varepsilon M_w(\varepsilon)$**, not width itself, that repeatedly falls and rises.

The [previous reference result](https://github.com/20171806011/EM-FloatFormer/blob/b39d472f057f7bbb8a72460891849c147b26bb90/research/causal-reference-quotient/README.md) established the rational exact-memory criterion, a uniform upper bound and sharp order at $1/\sqrt2$. Here the comparison covers all real accuracies. The mechanism stays fixed, both normalized filters contract by $1/2$, and the two late losses are unchanged. Good rational approximants are **compilation aids only**. The machine sees the actual stream and the actual reference; it never reads the true mode, hidden truth or uncompressed posterior.

## A numerical separation with no floating-point premise

Put $D_0=4$, $D_{n+1}=D_n^{\,n+3}$ and $\alpha=1/2+\sum_{n\ge0}1/D_{n+1}$. This is one fixed Liouville accuracy. The [integer certificates](EXAMPLE.md) give:

| tolerance, from loose to tight | certified normalized price $\varepsilon M_\alpha(\varepsilon)$ |
|---|---:|
| $2^{-65}$ | $\ge2^{-25}$ |
| $2^{-120}$ | $\le(144\cdot 2^{48}+1)2^{-120}$ |
| $2^{-257}$ | $\ge2^{-25}$ |

Each flanking price divided by the middle price is **at least** $2^{95}/(144\cdot 2^{48}+1)>977{,}343{,}669{,}134$. These are inequalities, not estimates of the three optimal widths. A much smaller executable check runs a 34,025-name surrogate on a word where its report is strictly suboptimal under $\alpha$, yet within the certified cap. No actual observation law was rounded away.

[Model](MODEL.md) · [Inherited geometric facts and proofs](PROOF.md) · [Arithmetic proof](ARITHMETIC.md) · [Explicit example](EXAMPLE.md) · [Formal scope and reproduction](COVERAGE.md)

Run `bash verify.sh --cpu`, or `bash verify.sh --fresh` with the pinned tools. These are width statements for a synthetic conditional Bayes problem, not measured sensor precision, calibration estimation, or a general theorem for smooth tasks.
