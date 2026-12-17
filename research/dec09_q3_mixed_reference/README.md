# Q3: one mixed power read can separate three causes, but only in the single-change regime

A weak signal alone cannot say whether the transmitter became weaker, the path attenuated, or the receiver gain fell. A local receiver-injected reference or a transmitter bypass on its own still merges two of those explanations. In a constrained civilian calibration model, **one aggregate power read combining both reference paths** separates all three, provided its two signatures are far enough apart. The correct mixture is not necessarily half-and-half when the initial measurement is uncertain.

## Physical model and minimum extra read

Normalize each **power** by its known baseline. The transmitter, aggregate propagation path, and common receiver changes are positive factors $t,h,g$; amplitude ratios are their square roots. The main received power is $m=thg$. The auxiliary window sums two orthogonal tone powers:

- One comes from the **same transmitter** through a separately verified stable bypass path, not the unknown main path.
- The other is a **known stable local injection**, inserted upstream of the receiver gain being diagnosed.
- Both must see the same receiver power gain as the main signal in the same physical state. The baseline power fraction of the bypass tone is $w\in[0,1]$. Summing the two powers before returning a number yields $r=g[(1-w)+wt]$. This needs two physical reference components and one reported auxiliary scalar, not an assumption that one pure pilot somehow does both jobs.

Assume exactly one factor changes and $m\ne1$. The three possible noiseless signatures are:

| Changed factor | Mixed reference ratio r |
|---|---:|
| Physical path | $1$ |
| Transmitter power | $1+w(m-1)$ |
| Receiver gain | $m$ |

The main ratio alone is identical in the three examples $(m,1,1)$, $(1,m,1)$, and $(1,1,m)$. A pure injection ($w=0$) merges transmitter and path; a pure bypass ($w=1$) merges transmitter and receiver. Any strict mixture lies between the two extremes and separates all three. Thus **one additional real scalar** is attainable and necessary under the sparse-change and calibrated-mix assumptions. The path label denotes the aggregate gain on the main path, not identification of a reflector, mechanism, or direction.

## Sharp bounded-noise decision

Let normalised main power be reported as $M\pm s$, with positive interval $[L,U]=[M-s,M+s]$. Let the absolute error bound on the reported mixed reference be $\eta$. The bounds describe a rectangular adversarial uncertainty set, not probabilistic independence. Include baseline normalization and calibration errors in those bounds. The exact compatibility bands of the mixed reported value are

- Path: $[1-\eta,1+\eta]$.
- Transmitter: $[1+w(L-1)-\eta,1+w(U-1)+\eta]$.
- Receiver: $[L-\eta,U+\eta]$.

Conditioning on the main read, take every compatible cause. One gives a certificate, multiple give abstention, and none flags a violation of the model or bounds rather than a forced answer. If $[L,U]$ includes 1, the contract makes no attribution: no-change or near-no-change ambiguity has not been excluded.

When the interval lies on one side of 1, write $a$ and $b$ for the nearest and farthest possible distances from 1. In the order of the three bands (reversed for a decrease), the two adjacent gaps before adding reference noise are $wa$ and $a-wb$. Every possible report is uniquely attributable exactly when

$$\min(wa,a-wb)>2\eta.$$

An equality makes two closed uncertainty bands meet. Overlap is a real ambiguity: for each band every intermediate point is feasible from some main change in its given interval, plus at most $\eta$ error. With a controllable mix the optimum is

$$w_\star=\frac{a}{a+b},\qquad \max_w\min(wa,a-wb)=\frac{a^2}{a+b}.$$

The minimum is maximized at the intersection of the increasing and decreasing gap lines. The mix must be chosen **after the main uncertainty is available and before measuring the auxiliary ratio**, not selected after observing that auxiliary value. With exact main measurement it becomes a 50:50 power mix and requires $|m-1|>4\eta$. With main uncertainty the optimal share of the transmitter-tracking tone can be smaller. This optimization assumes a mix-independent certified error bound; if changing the mixture changes the calibration error, compare the actual margin minus twice that mixture’s bound.

**Concrete degeneracy.** For $M=2$ and $s=1/2$, equal mixing doesn't always identify the cause even with noiseless mixed power: $r=3/2$ can arise from a transmitter-only true ratio of 2 or a receiver-only true ratio of $3/2$. A $1/4$ transmitter fraction instead gives distance $1/8$ between adjacent unexpanded bands, so for $\eta<1/16$ the three causes are guaranteed distinct. This example uses power ratios, not dB or amplitude as inputs.

## What one mix cannot determine

If simultaneous changes are permitted, for every $t>0$ the same $m,r$ are produced by $g=r/[(1-w)+wt]$ and $h=m/(tg)$. For instance with $m=2,r=3/2,w=1/2$, both $(t,h,g)=(2,1,1)$ and $(1/2,2,2)$ fit exactly. The sparse explanation is not established by a good fit to the two numbers alone.

One extra independent mix of different known weight in the **same** state suffices for this more general problem. For $w_1<w_2$, the map $r(w)=(1-w)g+w(gt)$ is affine, so two measured points determine $g$ and $gt$. Then $t=(gt)/g$ and $h=m/(gt)$. If both reference powers have bounded ratio error $\eta$, the sharp componentwise linear recovery errors are at most $\eta(w_1+w_2)/(w_2-w_1)$ in $g$ and $\eta(2-w_1-w_2)/(w_2-w_1)$ in $gt$. These follow from the absolute coefficients of the two linear extrapolations; opposite signed errors attain each. Nearby weights are ill-conditioned, and ratios have no safe finite accuracy if an inferred positive denominator can approach zero. Interslice AGC changes invalidate the assumption of the same $g,t$.

## Checkable observation contract

`contract.py` accepts rational-valued main/mixed ratios, bounds, and mixture fraction. Require independently sourced receiver operating-point and clock/window IDs in an actual instrument log. Its provenance gates explicitly demand verified orthogonality, common receive gain, stable local injection and bypass, same-state support, single-change model and baseline-inclusive error bounds. Asserting those flags in JSON does not independently verify them. The executable outputs compatibility bands, the abstention/incompatibility decision, and the recommended mixture and margin. It does not manufacture a physical label from a large value.

    python -B contract.py --self-test | cmp - exact-check.txt
    lean --version
    lean Attribution.lean | cmp - lean-axioms.txt

The exact checker exercised 2,376 rational interval/weight cases plus 36 full two-mixture recoveries. Six Lean 4.19 declarations cover scaled-integer weight separation, the universal margin bound and optimum witness, disjoint intervals and both exact ambiguity examples. Continuous real/noise and instrument-model arguments are written above, not formalized end to end. No `sorryAx`, acquisition, or model run.
