# One accuracy, two different scales of difficulty

## Explicit irrational

Let $D_0=4$, $D_{n+1}=D_n^{\,n+3}$ and $s_0=1/2$, $s_{n+1}=s_n+1/D_{n+1}$. Set $\alpha=\sup_n s_n$. The first denominators are $4,64,2^{24},2^{120}$. The sequence $s_n+2/D_{n+1}$ decreases (use $D_{n+2}\ge2D_{n+1}$) and bounds all the $s_i$. Hence
$$
 1/D_{n+1}\le\alpha-s_n\le2/D_{n+1}.
$$
In particular $\alpha$ is a legal calibrated accuracy. Each $s_n$ has denominator dividing $D_n$, and for $n\ge1$ its reduced denominator is exactly $D_n$: these denominators are powers of two and the new numerator is odd, since the previous numerator is multiplied by an even integer before adding one.

For every $p$ there are arbitrarily large $d=D_n$ with $0<\alpha-s_n<d^{-p}$. A rational $\alpha$ with denominator $b$ would require $\alpha-s_n\ge1/(bd)$, impossible. This proves irrationality and the Liouville approximation property directly. In particular $\inf_d d\|d\alpha\|=0$. By [the arithmetic theorem](ARITHMETIC.md) the normalized width has lower limit zero and upper limit at least $2^{-25}$.

## Three finite tolerances

Take $d=D_n$, $Q=D_{n+1}$, $n\ge1$. Because $s_n$ is reduced, for $0<h<d$ the distance of $hs_n$ to every integer is at least $1/d$. Since $Q\ge4d^2$,
$$
 \|h\alpha\|\ge 1/d-2d/Q\ge1/(2d).
$$
Thus the finite-scale bound (B) applies at $\varepsilon=1/(131072d^2)$ and gives $\varepsilon M_\alpha(\varepsilon)\ge2^{-25}$. Separately, designing at $s_n$ gives $M_\alpha(1/Q)\le(12d)^2+1$ by the exact transfer bound (A). The terminal receipt is always produced at $\alpha$.

Taking the first lower bound at $d=2^{24}$, the upper at $Q=2^{120}$, and then the lower at $d=2^{120}$ yields the [three inequalities on the front page](README.md). Their normalized price comparison is
$$
 \frac{\min\{2^{-65}M_\alpha(2^{-65}),\ 2^{-257}M_\alpha(2^{-257})\}}
      {2^{-120}M_\alpha(2^{-120})}
 \ \ge\
 \frac{39614081257132168796771975168}{40532396646334465}.
$$
Only finite arithmetic is needed to check these bounds, not enumeration of the astronomical machines. As required by nested feasible sets, the least number of names itself cannot decrease when the tolerance tightens.

## An executable error under the original law

The smaller approximation $s_1=33/64$ satisfies $|\alpha-s_1|\le2^{-23}$. Any canonical exact machine for $s_1$ works within $2^{-24}$ at $\alpha$. This need not imply the same decisions. [The oracle](oracle.py) constructs and minimizes one such writer, using 34,025 pre-read names and three post-read names, then runs it on the following **chronological** word (letter $2A+B$):

```text
01111232323030301212
```

The normalized coordinates are $(1355713,23)/2097152$. At $R=0$, low question, the surrogate score minus threshold is exactly $-1/201326592$. The true score is strictly **above** threshold because $\alpha-s_1\ge2^{-24}$ and the score increases by $(\alpha-s_1)(x-y)$. The machine reports zero.

To check the actual conditional excess, bound $\alpha$ between $s_2+1/D_3$ and $s_2+2/D_3$. For this word every one of the four true scores minus its threshold has constant strict sign on that interval, by exact endpoint arithmetic and affinity. Thus the regret for the fixed table is affine there. Direct latent summation at both endpoints gives the exact enclosing interval in [EXACT.json](EXACT.json), strictly between zero and $2^{-24}$. The physical mechanism, old observations and active loss were not replaced in this comparison. The width 34,025 is a feasible width on the true problem, **not** its proved minimum.

The independent check also identifies all strict record denominators for $\alpha$ through 300,000 as $1,2,31,64,262111,262175$. It uses the same rational enclosure, certifies unique nearest integers and separated distance comparisons at every step, and checks the previous minimum at each record. This is a finite audit, not a proof by a list of records.
