# Q7: how much path-only perturbation buys back an unidentifiable mixture?

**Exact-order answer, in a controlled one-bit model.** Keep normal genuine reads undisturbed. Randomly mark a fraction $\rho$ of independent episodes for a private diagnostic flip of probability $\eta$ that can enter **only the actual freshly acquired candidate path**. At a known witness flip probability $\xi$, the matched minimax squared-error rate along one explicit four-class ambiguity family is
$$
\min\left\{1,\ \frac{\eta+\xi}{N\rho\eta^2}\right\}.
$$
At a perfect **outside witness** the useful dose is linear, $N\rho\eta$. With a noisy witness and perturbations weaker than its noise, it becomes $N\rho\eta^2/\xi$. This is an error bound for distinguishing mixture proportions, not permission to degrade normal measurements or a claim that detector randomness proves acquisition. If all reported values are perturbed uniformly **after** the replay/live selection, no amount of such perturbation helps in this family.

## Measurement and timing contract

Start from [the one-bit Q7 experiment](https://github.com/20171806011/EM-FloatFormer/commit/80bdaf4d6a4b88876cdcfe405188e655d1cfea95). A candidate can be a literal cached sign $X$ or a fresh measurement at state $S_1$. The independent axes are delivery lineage (copy/live) and whether the physical sign remained the same (same/changed); their *population proportions* need not factor. The fair old sign $S_0$ has fixed conditional reliability $a=1/2$ in the hard benchmark, so $X$ flips independently with probability $1/4$. The independent outside witness is $Z=S_1 E_Z$, with flip probability $\xi$. It is genuinely sampled at the same late aperture, outside both the replay path and the perturbation path.

For a true live candidate, the *unperturbed* detector is ideal in this small benchmark: it reports $S_1$. A random $J\in\{0,1\}$ is assigned before the new acquisition but independently of the old sign, transition, old noise, and fate of the candidate as copy or live. Only when $J=1$ and the candidate is genuinely live does a known independent private coin flip that read with probability $\eta$. $J$ is public to the audit; **the realized flip coin, physical labels, and the copy/live flag are not supplied to the estimator**. The state, acquisition budget, sampling aperture, drift, validity selection, and replay/live route cannot be changed by $J$ or by the private flip. Planned and realized route/flip receipts are with the independent controller for after-scoring checks only.

“Only on the actual fresh path” is the important part. In a controlled fixture the flip can be implemented even on a freshly digitized bit *ahead of* the copy-versus-live multiplexer, if it is inseparable from the actual physical acquisition and cannot be applied to a cached bit. We do not require adding uncontrolled analog noise before the ADC. A common transformation of the already observed reports, possibly randomized conditional on $(X,Y,Z,J)$ but not given an independent path receipt, is a hypothesis-independent kernel and preserves equality of full data laws. It cannot create the new distinguishing evidence. If the rule can perturb buffered raw data again or supplies the evaluator with a true-route/physical state label, that is a different experiment.

No field detector is assumed independent or perfectly calibrated by default. The zero baseline live-error law here is a deliberate controlled limit; a real detector with nonzero baseline live error must count and qualify that rate and its noise coupling first. A known additional independent flip on an already imperfect strictly live path with flip rate $p_0$ gives total live error $p_0+\eta(1-2p_0)$; outside the modeled perfect baseline that also introduces background and pre-existing distinguishing information. No bound below is asserted for unknown or carried hardware error, unknown reference coupling, an intervention affecting the source/route, or reused source epochs presented as independent.

## The diagnostic event and an explicit hard family

Let $B_*=XS_1$ and $\theta=P(B_*=+1,\mathrm{live})$. A perfect late witness would make $B_*$ accessible on every episode; the actual witness flips it independently with probability $\xi$. Consider the following valid class proportions, in the order copy+same, copy+changed, live+same, live+changed:
$$
(p_{\rm CS},p_{\rm CD},p_{\rm LS},p_{\rm LD})=
  \left(\tfrac58-\tfrac32\theta,\ \tfrac18+\tfrac12\theta,\
        -\tfrac18+\tfrac32\theta,\ \tfrac38-\tfrac12\theta\right),
\qquad \tfrac18\le\theta\le\tfrac38 .
$$
Since old error is independent and the old sign fair, the above family has
$$
P(B_*=+1)=1/2,\quad
P(\mathrm{live},B_*=-1)=1/4,\quad
P(\mathrm{live},B_*=+1)=\theta,\quad
P(\mathrm{copy})=3/4-\theta .
$$
Every proportion stays strictly positive. Physical change as a whole stays at $1/2$, but the copy mass and its relation to physical change vary.

Observe $A=XY$ and $B=XZ$. The simultaneous sign symmetry makes the discarded sign fair conditional on $(A,B)$, for every $\theta$ and $J$. Thus this is not a restriction to moments in the lower bound: the four grouped masses and a fair orientation are the complete triple law. For $J=1$, the two mass-bearing tests are
$$
\begin{aligned}
e_\theta&=P(A=-1,B=+1\mid J=1)=(1-\xi)\eta\theta+\xi(1-\eta)/4,\\
f_\theta&=P(A=-1,B=-1\mid J=1)=\xi\eta\theta+(1-\xi)(1-\eta)/4.
\end{aligned}
$$
The remaining two masses are $1/2-e_\theta$ and $1/2-f_\theta$. Derivation: on a copy, $A=+1$ always. For a live row with $B_*=+1$, the new path must flip to give $A=-1$; for a live row with $B_*=-1$, it must *not* flip. Independently flip $B_*$ with the witness error to produce observed $B$. At $J=0$ set $\eta=0$ in the law: both terms lose all dependence on $\theta$. At $\xi=0$ the event $X=Z,Y\ne X$ has no background and is a thinned true occurrence; at nonzero $\xi$ it has a background from the wrong witness sign. This explains the two regimes without relying on an empirical curve.

## Sharp finite-rate claim and quantifiers

Let $N\ge1$ be an integer, $0<\rho\le1$, $0<\eta\le1/2$, $0\le\xi\le1/2$. These are known in the **explicit one-parameter family** just defined. All $N$ episodes are independent and assigned *Bernoulli* $J$ independently as above. The data in both bounds are the full $(J,X,Y,Z)$ transcript. **$N\rho$ is the expected number of calibration episodes**; nothing conditions on the event that exactly $N\rho$ were selected. If $\rho=0$ or $\eta=0$ the law is independent of $\theta$, and the exact minimax squared risk for $\theta$ is $1/64$ by the constant midpoint rule and endpoint ambiguity.

For positive $\rho,\eta$, define $M=(\eta+\xi)/(N\rho\eta^2)$. The infimum over all estimators, including independently randomized ones, satisfies the uniform bounds
$$
 \frac1{1600}\min(1,M)
 \ \le\ \inf_{\hat\theta}\sup_{\theta\in[1/8,3/8]} E_\theta[(\hat\theta-\theta)^2]
 \ \le\ \frac32\min(1,M).
$$
Constants do not depend on $N,\rho,\eta,\xi$ in the stated ranges. The four mixture proportions are affine in $\theta$, and copy fraction is $3/4-\theta$; thus the same order holds for joint four-rate max-coordinate squared loss (fixed changed constants) in this family. The endpoint $\xi=1/2$ is included **only for this locked one-parameter family**. A completely uninformative witness is insufficient to recover arbitrary four proportions merely from that claim.

**Upper.** Count $K=\sum_i1[J_i=1,A_i=-1,B_i=+1]$. Its unconditional distribution is $\mathrm{Bin}(N,\rho e_\theta)$. An unbiased estimate is
$$
 \hat\theta=\frac{K/(N\rho)-\xi(1-\eta)/4}{(1-\xi)\eta}.
$$
Its exact variance is $e_\theta(1-\rho e_\theta)/(N\rho((1-\xi)\eta)^2)$, bounded by $3M/2$ since $e_\theta\le3(\eta+\xi)/8$ and $1-\xi\ge1/2$. Clipping to the parameter interval cannot increase squared error. The constant midpoint has squared error at most $1/64$; using whichever bound is smaller establishes the upper rate. This is not the claim that the unbiased estimate is the exact minimax estimator.

**Lower against the complete experiment.** For $\theta_0,\theta_1$ in the interval the four-cell conditional $\chi^2$ at a flagged episode is exactly
$$
\eta^2(\theta_1-\theta_0)^2
\left[(1-\xi)^2\left(\frac1{e_0}+\frac1{1/2-e_0}\right)
    +\xi^2\left(\frac1{f_0}+\frac1{1/2-f_0}\right)\right]
\le 25\frac{\eta^2}{\eta+\xi}(\theta_1-\theta_0)^2 .
$$
The equality also holds for all eight orientation-labeled cells because the orientation is a fair, common factor. For the inequality use $e_0\ge(\eta+\xi)/16$, $f_0\ge1/16$ and $e_0,f_0\le1/4$, so both complements are at least $1/4$. At an unflagged episode the two laws coincide; on the full law including the flag the $\chi^2$ is **exactly $\rho$ times the flagged divergence**. For product distributions, $1+\chi^2$ multiplies (sum the squared likelihood ratio against the denominator law), and total variation is at most $\tfrac12\sqrt{\chi^2}$ by Cauchy–Schwarz.

Now take $\theta_\pm=1/4\pm\delta$ with
$$
\delta=\min\left(\tfrac18,\sqrt{M}/20\right).
$$
The exponent in $1+\chi^2$ for the entire transcript is at most $1/4$ since each term is bounded above by $25\rho\eta^2(2\delta)^2/(\eta+\xi)$ and $1+x\le e^x$. Thus total variation is less than $1/2$. More directly than a testing reduction, at each observed transcript the sum of the two weighted squared losses is at least $2\delta^2$ times the smaller probability of that transcript (and the same inequality holds averaging over independent estimator coins). The maximum risk therefore dominates $\delta^2(1-\mathrm{TV})$, which implies the stated, slightly conservative, lower constant. This step rules out improvements from using both late-product strata or estimators other than the displayed event estimator.

## Fixed total expected flip dose and what to do with an unknown mixture

For a *predeclared* deterministic list of known dose probabilities $\eta_j\in[0,\eta_{\max}]$, $0<\eta_{\max}\le1/2$, the same argument uses effective dose
$$
 I=\sum_j g_\xi(\eta_j),\qquad
 g_\xi(d)=\frac{d^2}{d+\xi}\quad(d>0),\qquad g_\xi(0)=0.
$$
The chi-square product exponent has the same bound with $N\rho g_\xi(\eta)$ replaced by $I$. For the upper bound use weights $w_j=\eta_j/(\eta_j+\xi)$ for positive doses: subtract each event background $\xi(1-\eta_j)/4$ then sum with weights $w_j$ and divide by $(1-\xi)I$. The variance is at most $3/(2I)$, since $\operatorname{Var}(1[E_j])\le3(\eta_j+\xi)/8$ and $w_j^2(\eta_j+\xi)=g_\xi(\eta_j)$. Unassigned rows contribute zero. This matches the fixed-list minimax order for $I>0$; the zero-dose case is the unresolved ideal baseline. No minimax allocation claim is made for a policy that selects the dose from the current candidate or past outcomes.

Charge the intended expected flip dose $L=\sum_j\eta_j$. It is the expected number of coin successes if every assigned path were live; the mean number of actually modified live-path outputs is $P(\mathrm{live})L$ under the no-route-effect and common-population contract. For the same population the costs are proportional, and none of the copy slots is flipped. With a maximum allowed intensity,
$$
 I\le L\,\frac{\eta_{\max}}{\eta_{\max}+\xi}.
$$
The inequality is just $d/(d+\xi)\le\eta_{\max}/(\eta_{\max}+\xi)$. Spending the cap on as many episodes as possible and assigning any remainder to one more attains the bound when $L$ is a multiple of the cap, and achieves its order in general (choose peak $\min(L,\eta_{\max})$ if $L$ is smaller than one maximum dose). With Bernoulli assignment the corresponding cost is **expected**, e.g. $N\rho\eta_{\max}=L$ and effective scale $N\rho g_\xi(\eta_{\max})$; realized assignment count varies. A fixed number of capped trials chosen without replacement from independent opportunities also works with a known count. At $\xi=0$ any fixed allocation gives $I=L$; concentrating dose does not help that crossover regime. At $\xi>0$ the cap strategy recovers the best *effective-information order* at the declared dose budget, not an exact optimal policy for every finite-sample loss, amplitude constraint, freeze latency or hardware cost.

**Use the ordinary log to recover nuisance frequencies on a general population.** In normal trials as defined above, $X\ne Y$ occurs exactly for $\mathrm{live},B_*=-1$. Thus $L_-:=P(\mathrm{live},B_*=-1)$ is estimated on independent matched unperturbed trials. The diagnostic event probability becomes $(1-\xi)\eta L_++\xi(1-\eta)L_-$, where $L_+=\theta$. Also $P(B_*=+1)=[1+E(XZ)/(1-2\xi)]/2$ when $\xi<1/2$. Subtract $L_+,L_-$ in their respective $B_*$ strata to get $C_+,C_-$. The signed difference $(C_+-C_-)/a$ or $(L_+-L_-)/a$ identifies the same-vs-changed split within its lineage because private old errors are calibrated and independent. A blind implementation logs those plug-in estimates as well. With known $a$ and $1-2\xi$ bounded away from zero and $0<\rho\le1/2$, the added variance of subtracting $L_-$ with the unflagged Horvitz–Thompson mean is at most a constant times $\xi^2/[N(1-\rho)\eta^2]$, no larger in order than $M$. The witness/old decoding adds ordinary root-$N$ uncertainty with constants depending on those reliability bounds. This extension states sufficiency and conditioning, not an extra globally exact finite risk formula. If near singularity, or clipping masks model failure, report uncertainty instead of assigning individual provenance.

## Reproduction and limits

See [AUDIT.md](AUDIT.md) for the controller discipline, cost and separate label receipt. The bundled replay uses only synthetic signals and demonstrates exactly which fields are read before or after commitment. Distinct files or timestamps cannot certify independent physical acquisition. [The parent Q7 bench](https://github.com/20171806011/EM-FloatFormer/blob/80bdaf4d6a4b88876cdcfe405188e655d1cfea95/research/dec10_q7_quantized_receipt/PROTOCOL.md) defines the cabled two-sign qualification; this follow-up changes only random diagnostic dose design, not physical state selection.

```sh
python3 -B exact.py | cmp - EXACT.json
sh replay.sh | cmp - SYNTHETIC_AUDIT.jsonl
python3 -B guards.py | cmp - GUARDS.txt
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
```

Lean 4.36.0 with pinned mathlib compiles and independently kernel-replays 18 declarations, covering admissible rates, event mixtures, inverse, the chi-square identity and explicit bound, per-trial variance constant, the finite smaller-probability squared-risk inequality, two-point exponent algebra, and effective-dose cap. The probability-product/TV argument, instrument assumptions and blind stage physical implementation are written, not proved in Lean. The exact Python suite enumerates primitive rational rates and the complete flagged trial laws, including 5,400 complete flagged-trial chi-square comparisons, 360 uniform postprocessing negative controls, and 324 peak-dose checks. Five receipt mutations also reject before adjudication. No RF equipment, public recordings or host model were invoked for this result.
