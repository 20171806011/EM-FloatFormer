### G12. Matching adaptive acquisition across the whole sublinear delay range

**Theorem G12.** For (13z), $0\le U_n=o(n)$, and any of the three interpolation conventions, assume W's regime and $C_Q\Delta^2\le(1-\eta)h_*$ with a fixed $0<\eta<1$, including analog. For small enough $h_*$ there are archives and rules with
$$
 k_n\le C(m_*+\mathcal A_n), \tag{13ab5}
$$
and the required full and local caps up to $o_n(1)$. The same length-first interpretation and constants as G10 apply, independent of the range or mesh sequence. Together with G11 this gives a two-sided order. In particular the full endpoint at fixed mesh still has expansion (9) on refinement, and Q1's opposite strict margin is infeasible. The range can be chosen as a function of the tolerances before taking length large.

Here are some consequences. They count **accesses**, not computation or finite-length encoder storage constants.

* For any fixed finite $U$ the order is $m_*$ at analog, and $m_*+\log(2+U)/B_\Delta$ at ADC. The analog comparison constants are independent of $U$ but the length required need not be. The ADC denominator grows only like the log of the log of the inverse mesh.
* With $D\asymp\log n$, acquisition in analog costs order $1+\log\log\log n$ for large $n$, in addition to the ordinary local budget up to constant factors. For $D\le(\log n)^\alpha$ with fixed $0<\alpha<1$ it is bounded. For $D\ge(\log n)^{1+\gamma}$ with fixed $\gamma>0$ it costs order $\log D$. A fixed sufficiently fine **nonzero** mesh already forces order $\log D$ for unbounded $D$, even when the analog addition is bounded.
* The additive crossover is not a count of phase, clock or delay parameters. In particular taking length first at each delay range is not equivalent to letting the range grow proportionally to a fixed positive power of length less than one. None of these estimates concerns unknown offsets that remove a nonvanishing fraction of the word from the aperture.

**Proof strategy.** It suffices by G10 to return one common integer $d$ with $|u-d|\le1$ except with probability $h_*^8+o_n(1)$. We will use an ordinary cross-correlation search down to a *list* of about $\log n$ plausible delays. A shorter list permits larger source amplitudes **simultaneously over the remaining possibilities**. We exploit this successively, with a different decision once the ADC ceiling binds. This is where both variable-precision and variable-length terms enter. Let
$$
 \mathcal S_0=\{-\lceil U\rceil,\ldots,\lceil U\rceil\}.
$$
It has size at most $2D+1$. The sets below consist of integers in $\mathcal S_0$; they represent possible continuous delays by closed radius-one intervals.

#### First screen with ordinary amplitudes

At a block of $M$ consecutive receiver ticks near $n/2$ use (13ab) without any virtual shift, with $r$ ranging over $\mathcal S_0$. Store the needed source quadrants in at most $O(D+M)$ nats. Compute for each lag the maximum of the same modulus scores over the coarse frequency grid of step comparable to $c_0/M$. In the periodic calculation the response factor is $p_n(r-u)$, since the physical delay here is $u$ itself. The proof of (13ab) is unchanged: the shift matrix is unitary even far from zero. The nearest lag has response magnitude at least $2/\pi-o_n(1)$ and every $|r-u|>1$ gives at most $1/2$ by $D=o(n)$ and the kernel bound. Hence for all large $M$ and sufficiently small mesh the nearest score exceeds $0.56g$ except with probability $C e^{-c M}$; each lag farther than one exceeds or equals $0.56g$ with probability at most $C e^{-cM}$. Here we used a union over $O(M)$ carriers at a fixed small accuracy. Knowledge of $g$ is not required to rank the scores.

For $M=O_{h_*}(\log n)$ this calculation transfers **simultaneously** over the lags to the other models, with $o_n(1)$ added to the resulting failure bound. Couple the whole source register and include the independent exterior if necessary. Conditional on that input the $M$ analog measurements have the same noise covariance in the two models. Their squared mean differences in expectation are $O(Mn^{-1/3})$: at each centered observation the two interpolation rows differ by $O(n^{-2/3})$ per entry within $n^{1/3}$ of the shifted location by the Riemann bound, and the sum of either squared tail is $O(n^{-1/3})$ since the location stays in the middle half for all large $n$. Divide by $s$ for Gaussian KL and use W3. The lags use this same raw block and the same now coupled source.

If $D>L^2$, just take the highest score, with $M$ a sufficiently large multiple of $\log(eD)+\log(e/h_*)$. The bound follows by a union bound, since $\log D\le2\log(D/L)$ here. Return the resulting integer. Otherwise $D\le L^2$. Choose a fixed $a_0\in(0,1)$ and put
$$
 A_{\mathrm{in}}=C_{\mathrm{in}}\log(e/h_*),\qquad
 H_0=\left\lfloor L(a_0/A_{\mathrm{in}})^4\right\rfloor .
$$
This tends to infinity at fixed tolerances. If $|\mathcal S_0|\le H_0$, keep that whole set without any screening. Otherwise keep the $H_0$ highest scores, breaking ties by address, using
$$
 M=\left\lceil C\big(\log(e/h_*)+\log^+(D/L)\big)\right\rceil .
$$
The chance the retained set has no integer within one of $u$ is $\le C(1+D/H_0)e^{-cM}+o_n(1)$: if the nearest score is good, this failure requires at least $H_0$ bad far scores; use their expected count. For fixed sufficiently large $C_{\mathrm{in}}$ and then $C$, the bound in both screen cases is $\le h_*^8/4+o_n(1)$, since $\log A_{\mathrm{in}}=O(\log(e/h_*))$. In all cases $M=O(m_*+\mathcal A_n)$.

#### Synthesizing rare reference patterns from the *source*, not from a pilot port

Suppose the current list $\mathcal S$ has size $1\le H\le H_0$. Define
$$
 A(H)=a_0(L/H)^{1/4},\qquad A_{\max}=T_\Delta/(8g_{\max}),\qquad
 A=\min(A(H),A_{\max})
 \tag{13ab6}
$$
with $A_{\max}=\infty$ in analog. Thus $A(H)\ge A_{\mathrm{in}}$ and the ADC ceiling, if present, is also larger than any required **fixed** constant by taking $h_*$ sufficiently small. We allow $A_{\max}<A_{\mathrm{in}}$. The previous screen uses typical symbols; the new observations will be exceptional. The receiver knows their addresses by looking only at charged source information and the common tape.

For any chosen $\nu\in[-\pi/2,\pi/2]$, we want three separate addresses with signal magnitudes, before gain and carrier,
$$
 A,\qquad A(2+\cos(\nu u)),\qquad A(2+\sin(\nu u))
 \tag{13ab7}
$$
to within fluctuations of bounded scale for **every true $u$ represented by the list**. It is important not to prescribe a large-amplitude pattern over the full *diameter* of a scattered list. We give the construction.

**Interpolation window.** There is a nonnegative function $K_0(t)=c\,\operatorname{sinc}(t/16)^4$ such that $\sum_{j\in\mathbb Z}K_0(t-j)=1$, with $K_0(t)\le C(1+|t|)^{-4}$. Also each $K_0(t-j)e^{i\nu t}$ is recovered exactly from its integer samples by sinc interpolation. To prove both assertions, write $\operatorname{sinc}(t/16)$ as the integral of $e^{i t\theta}$ under a uniform probability density on $[-\pi/16,\pi/16]$. The fourth power therefore has a continuous density on $[-\pi/4,\pi/4]$ in this integral representation, positive near zero, by fourfold convolution (the first two give a triangular density). Write the integral with $d\theta/(2\pi)$ and choose $c$ so the resulting multiplier equals one at zero. Translation and modulation multiply it by a character and shift its band, respectively, leaving the support inside $(-\pi,\pi)$. For any of these functions $F$, its multiplier has Fourier coefficients $F(l)$ in the expansion with $e^{-i l\theta}$. They are absolutely summable by the fourth-power decay. The series equals the multiplier: the averages of its partial sums through order $m-1$ are convolution with $m^{-1}|\sum_{j=0}^{m-1} e^{ij\theta}|^2$ under normalized angular measure. This kernel integrates to one by orthogonality and tends uniformly to zero away from zero by the geometric sum. Uniform continuity thus gives convergence to the multiplier, as well as to the absolutely convergent series. Integrate the series against $e^{i t\theta}$ to get sinc interpolation. For the partition identity, apply the same coefficient calculation to $K_0(t-l)$ as a function of the integer $l$ (reflect and translate the kernel), and evaluate its multiplier at zero. This proves the assertions.

Let $B=\lceil A\rceil+3$, let $\Lambda$ be the union of integer intervals of radius $B$ around the **negatives** of the retained integers, and let $W_0(t)=\sum_{j\in\Lambda}K_0(t-j)$. Then $0\le W_0\le1$, $|\Lambda|\le C H A$, and $1-W_0(-u)\le C B^{-3}$ for a represented $u$. For the three addresses use target means on local integer offsets $l$ given by the samples of
$$
 A W_0(t),\quad A(2+\cos(\nu t))W_0(t),\quad
 A(2-\sin(\nu t))W_0(t),
$$
respectively. The sign in the last expression uses the evaluation time $-u$. Denote one such sequence by $\mu_l$. It is real and nonnegative, and
$$
 \sum_l (|\mu_l|+|\mu_l|^2)\le C H A^3 ,
 \tag{13ab8}
$$
since $\sum_l W_0(l)=|\Lambda|$ and $\sup|\mu_l|\le3A$. Prescribe only the offsets $|l|\le\lceil 4L^2+20\rceil$. The ignored absolute tail is $O(A|\Lambda| L^{-6})=o_n(1)$ uniformly, because $D\le L^2$, $A\le a_0 L^{1/4}$ and $H\le H_0$. Thus sinc evaluation gives (13ab7) to deterministic error $O(1)$ by exact interpolation and the window bound, not a sum of uncontrolled sidelobes.

**Producing a mean by flags.** One trial at a candidate center uses just coarsened source labels and independent public coins. On a real Gaussian axis of variance $1/2$, for any required $\mu\in[0,3A]$ one can flag with probability at least $\exp[-C(\mu+\mu^2)]$ so the conditional mean is $\mu$ and the centered conditional value has a uniform exponential moment of its square. For small $\mu$ accept the positive sign always and the negative with probability $1-p$, where $p=2\mu/(E|X_{\mathrm{axis}}|+\mu)$. Symmetry gives mean $p E|X_{\mathrm{axis}}|/(2-p)=\mu$, and the probability cost and moment bound follow. Use this up to half the positive sign mean, including zero. Above it, group bins into intervals of common width between one and two (take $\lceil1/\Delta\rceil$ mesh bins for ADC and width one at analog), with a boundary at zero. The two adjacent conditional centroids bracketing $\mu$ exist since $3A+5<T_\Delta$ for sufficiently small mesh. Their interval probabilities are at least $e^{-C(1+\mu^2)}$ by the Gaussian density. Give them the barycentric weights with mean $\mu$ by accepting in each interval with probability equal to its desired weight times the smaller of the two prior probabilities divided by that interval's prior probability. Other values fail. The centered deviation is bounded by four. The fixed unit in this last exponent is absorbed by $C(\mu+\mu^2)$ on this range. At either precision it suffices to store signs and these grouped labels up to the available whole groups or an axis threshold of order $n$, whichever comes first, merging the rest by sign. This costs $O(\log n)$ nats per position even for arbitrarily fine input. No information within an ADC cell is used.

Flag independently on each site for its desired real mean and leave the imaginary axis untouched. By (13ab8) the probability that all flags pass at one candidate is at least
$$
 \exp(-C H A^3)\ge \exp(-C a_0^4 L/A)\ge n^{-1/16}
$$
on choosing $a_0$ sufficiently small, or the fixed minimum $A$ sufficiently large. Conditional on passing, centered site deviations are independent and uniformly subgaussian by the exponential-square bound and Q5 step 1. The same is true for the unconstrained symbols outside the prescription. The sinc evaluation of their centered sum has a uniform subgaussian bound on each axis by the squared row norm at most one. There is no requirement that all deviations individually be tiny.

**Making the trials independent where needed.** For clarity we describe a deterministic allocation that also validates adaptive changes of the list. Reserve up to $\lceil L^3\rceil$ probe slots, with $\lfloor n^{1/8}\rfloor$ possible trial centers per slot; the read bound below uses fewer slots for large $n$. Put all centers in the interior, and separate them and the screen by at least $n^{1/2}$ ticks, possible since their total span at this spacing is $o(n)$. Store all grouped labels in their prescribed windows, even at unused slots. This costs $O(n^{1/8} L^6)=o(n)$ nats in worst-case cardinality. The separate screen and G10 data also fit the rate. Test one slot at a time, choosing the first passing center for its desired profile. A trial failure at all centers of the slot triggers a default. Only the passing **receiver sample** costs a read, since every flag and all trial searches use the index and independent coins alone.

For this part of the proof only, replace the measurement at every potential center and at the screen by sinc interpolation truncated to the source radius $\lfloor n^{1/3}\rfloor$ around that center, using the screen center for the whole screen. Couple the entire source and any exterior. Each actual raw mean differs in mean square by $O(n^{-1/3})$ uniformly by the same Riemann and tail calculation as for the screen, since $D\le L^2$. The number of potential observations is $O(n^{1/8}L^3+M)$. The joint Gaussian noise KL conditional on the source, averaged over it, is therefore $o(1)$. This gives $o(1)$ total variation before **any** choices, even for the periodic interpolation and after ADC. In this truncated comparison model every slot uses disjoint source and measurement variables from all earlier slots and the screen. The rule ignores future slot labels and coins until their turn. Consequently conditional on the past, for a fixed next desired profile, trials are independent and the all-fail probability is $\le\exp(-c n^{1/16})$. The first passing center has exactly the law conditional on its own flags. Its measured signal has the required conditional mean up to $O(1)$ and a uniform subgaussian fluctuation. Earlier failed trials do not change that law. The scalar post-gain noise and unknown unit phasor preserve the required tail bounds. For ADC the ideal phasor times the desired gain-scaled amplitude lies inside the cutoff by (13ab6), so by nonexpansive clipping and rounding the observed magnitude differs from its ideal by at most the pre-ADC perturbation norm plus $2\Delta$. This step does not assume that actual noisy samples cannot clip.

#### List contraction and the adaptive cost

At one stage choose $r$ frequencies and form an $r$-vector from (13ab7), using three slots per frequency. If $m_{\ell,0},m_{\ell,1},m_{\ell,2}$ are the three observed magnitudes, use
$$
 Y_\ell=m_{\ell,1}-2m_{\ell,0}+i(m_{\ell,2}-2m_{\ell,0}).
$$
When the list still represents $u$, outside slot failures the inequality
$$
 \left\|Y-g A(e^{i\nu_\ell u})_{\ell=1}^r\right\|
 \le \sqrt{Ar}/16 \tag{13ab9}
$$
fails with probability at most $C e^{-cAr}$ for sufficiently large $A$. Indeed each component error has a uniform conditional exponential moment of a small constant times its squared modulus, including the bounded deterministic offset. Multiply these moment bounds over fresh slots at fixed stage design, or condition successively with successful-slot indicators, and use Markov. The bounded term per component is absorbed by taking the minimum $A$ large. This proof concerns the independent truncated model; all subsequent decisions transfer with the single $o_n(1)$ comparison error.

Retain exactly those integers $d$ in the list for which some $u'$ within one of $d$ and some $g'\in[1,g_{\max}]$ fit (13ab9) with those parameters. This is a compact search; any ties in choosing a fit for final use may be broken by least parameter values, with measurability from minimization of continuous functions on compact intervals (equivalently approximate by finite nets). For two fits with difference $z$ of delays,
$$
 \sum_{\ell=1}^r |1-e^{i\nu_\ell z}|^2\le r/(64A).
$$
Indeed $|g e^{ix}-g'e^{iy}|^2=(g-g')^2+gg'|e^{ix}-e^{iy}|^2$.

For a given stage call an ordered pair $d,d'$ bad if the last display is possible for some $z\in[d-d'-2,d-d'+2]$ with $|z|\ge1/4$, including pairs with $d=d'$. We justify two deterministic choices of frequencies. Draw independent uniform frequencies in $[-\pi/2,\pi/2]$ just for the existence proof. At fixed $|z|\ge1/4$ the probability that $|1-e^{i\nu z}|\le C_0/\sqrt A$ is at most $C/\sqrt A$: count periods in the interval of length $\pi|z|$ and use the linear lower bound for sine up to $\pi/2$. A bad pair forces at least half the components to be small also at a point of a mesh of spacing $\le1/(10\sqrt A)$ in the allowed pieces, by the uniform frequency bound. There are at most $C\sqrt A$ such points by choosing a regular mesh including endpoints. A union over subsets therefore bounds the bad-pair probability by
$$
 C\sqrt A\,(C A^{-1/4})^r . \tag{13ab10}
$$
All lists are subsets of a finite set at each length. Satisfactory deterministic frequencies may be fixed separately for each list by the expectation argument below; the tape need not convey source-dependent real numbers.

* **Uncapped stage** ($A=A(H)< A_{\max}$). Use a fixed sufficiently large $r_0$ so (13ab10) is at most $A^{-6}$ for the required large $A$. Choose frequencies with at most $H^2 A^{-6}$ bad ordered pairs, by averaging. If this upper bound is below one, any two fits differ in delay by less than $1/4$. Return the nearest integer to a fitted delay in this case. If continuing, write $H'$ for the new count. Among its ordered pairs at most $5H'$ have integer differences of magnitude at most two. All others must be bad, so
$$
 (H')^2-5H'\le H^2 A^{-6},\qquad
 H'\le 5+H A^{-3}\le 6H A^{-3}
$$
since continuation requires $H\ge A^3$. This is a bound even on a wrong but nonempty list. An empty list triggers a default. At a continuation $\log A(H')\ge (7/4)\log A(H)-(\log6)/4\ge(3/2)\log A(H)$ for sufficiently large initial amplitude. Equivalently the list shrinks by an accelerating factor.
* **Capped stage** ($A=A_{\max}\le A(H)$). Take
$$
 r=\left\lceil C\left(1+\frac{\log(eH)}{\log A}+\log(e/h_*)\right)\right\rceil .
$$
Then (13ab10) times $H^2$ is below one, so choose a design with **no** bad pairs. Finish as in the previous stopping case. The rate of growth of $\log A_{\max}$ is comparable to $B_\Delta$ for sufficiently small mesh, by the prescribed cutoff. This final stage costs at most $C(1+\log D/B_\Delta+\log(e/h_*))$ probes. There is at most one capped stage.

At successful stages the true delay always remains a fit, so the final rounded integer is within $3/4$ of truth. Clip the returned integer to $[-\lceil U\rceil-1,\lceil U\rceil+1]$ in all cases. The increasing uncapped amplitudes make the sum of $C e^{-cAr_0}$ at most $h_*^8/4$ for large enough $C_{\mathrm{in}}$, by a geometric bound starting at $A_{\mathrm{in}}$. The capped failure is at most $h_*^8/4$ by its choice of $r$. Together with the screen, negligible slot failures and joint comparison this is the required selector guarantee.

To count stages let $H_1$ be the first retained list size. If nonempty, $\log A(H_1)\ge c(1+\log^+(L/D))$ using $H_1\le 2D+1$, the fixed $a_0$, and the minimum initial amplitude. During any continuing path $\log A(H)$ increases from this by at most $(\log H_1)/4$. Since each continuation multiplies this logarithm by at least $3/2$, their number is bounded by
$$
 C\left[1+\log\left(1+\frac{\log D}{1+\log^+(L/D)}\right)\right].
$$
Thus the preallocated slots suffice on every path. The selector uses $O(\mathcal A_n+\log(e/h_*))$ actual probes. It is the same on every question and uses no W4 table. G10, charging it afresh each time, proves (13ab5). The full and strict-infeasibility conclusions follow as in G10 since the additional accesses are $o(n)$ at fixed tolerances and the subexperiment with zero offsets is present. $\square$

This construction uses source-only side information in the **index**, no tagged pilots in the receiver. It relies on unbounded Gaussian source support, a linear front end up to the stated ADC, an ideal interpolation law, and length before the tolerance limits. The powers of $\log n$ in the trial allocation are not a recommendation for finding rare patterns in an available laboratory recording. In particular (13ab3) is a converse argument, not a numerically stable decoder.
