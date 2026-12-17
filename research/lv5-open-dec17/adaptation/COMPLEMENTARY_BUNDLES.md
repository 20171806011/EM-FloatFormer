# Complementary references must sometimes be bought together

The [fallible-reference theorem](./FALLIBLE_REFERENCE.md) asks what is identifiable **after** a reference protocol has been chosen. Here the decision comes before the packet seal: which individually inconclusive probes should be acquired together, how much of their joint result must persist, and how can the purchases fit a hard prefix budget? This note gives exact coverage and cost frontiers for a finite differential-sensing model. It does not validate a real sensing fixture.

## 1. A differential task and three different guarantees

There are \(m\ge2\) calibrated binary positions, as in inspecting a bank of optical switches in a common acquisition window. A new packet is an arbitrary word \(X\in\{0,1\}^m\). The encoder has **no free copy** of that word. It chooses a bundle \(S\subseteq[m]\) before seeing any current probe values or the late query. A paid probe at \(j\) returns \(Y_j=X_j\oplus U\), where \(U\) is an unknown mask common to that bundle. One may use calibrated fixed sign offsets and subtract them first. \(U\) can drift arbitrarily from packet to packet and be arbitrarily correlated with the true data; the only simultaneous-read promise is that the mask cancels from differences *within* the declared group and window. When the private mask is fair conditional on the underlying word, each individual probe read is uninformative, while a joint difference is exact. Acquisition-window integrity is an assumption: individually correct marginal laws do not establish it.

Every probe costs one, including the anchor. Duplication within the same window produces no new value; no new measurement of this packet is allowed after its seal. The purchased width \(k=|S|\) may be constrained by a hardware cap \(K\). Seal a \(B\)-bit payload label. Previously chosen bundle identity, calibration context, clock, and random code/dither which does not depend on current readings are separate **charged** state, not extra data channels. No label, program update, or side register may cross the cut carrying current probe information outside \(B\). A simple implementation may reserve \(\lceil\log_2\binom m k\rceil\) bits for a uniform subset index, plus its width/context, rather than claiming a free shared tape. At fixed \(m\), these are constant per-packet resources in addition to the growing account. Other allocations between payload and metadata are not optimized here.

The query names a pair of positions \(e=\{i,j\}\) and asks for \(X_i\oplus X_j\). The decision can be a correct bit or “insufficient evidence”; an incorrect bit is forbidden. This is **zero-error coverage with abstention**, not a claim about the best encoder that may return wrong uncertain answers. For each fixed word and fixed query, coverage is the probability of a non-abstaining answer over private controller coins.

We distinguish three timing contracts:

1. **Late oblivious query.** The query is selected independently of this packet's private bundle, code coins and label, and revealed only after the seal. Guarantee a coverage level for every fixed pair, packet and preceding input sequence, averaging over the retained private phase rather than conditioning on earlier decisions that expose it.
2. **Early query.** The pair is known before purchasing; no other future query needs to be covered.
3. **Exposed-label query.** At a fixed reporting tick, the questioner may inspect the entire sealed label and retained bundle/code state before choosing the pair. The average over private coins still governs coverage; we do not suppose the questioner may instead choose whether the clock advanced. This is not an arbitrary stopping-time statement.

Words, masks and oblivious candidate queries may be chosen in any fixed sequence, not selected after seeing the newly hidden random coins. The hard physical budget through tick \(t\) is \(a t\), pathwise on **every** execution. An initial quiet phase of \(N\) ticks can build reserve before the coverage guarantee begins. Independent events use fresh current packets; spending on separate events neither recovers a sealed packet nor guarantees matched masks at different event times.

## 2. Exact one-packet coverage with a data seal

For a bundle of \(k\) measured positions, the maximum worst-pair coverage in the oblivious contract is exactly
\[
\boxed{\displaystyle \frac{\binom{\min(k,B+1)}2}{\binom m2}}
\]
when the bundle size is fixed but its identities may be randomized. For a specific fixed proper subset \(S\), the displayed quantity is the optimal **average** over uniform full-group pairs and uniform raw words, not pointwise coverage of pairs outside that set. A uniformly chosen bundle (or a uniformly chosen sub-bundle of the useful width) gives the pointwise guarantee. In particular buying more than \(B+1\) probes in the packet cannot improve optimal coverage in this contract. This holds for arbitrary nonlinear encoders and label-dependent selective answers, not merely for one fixed set of recoverable edges.

**Achievability.** Buy a uniform bundle of useful width \(\min(k,B+1)\), or discard surplus probes if a width of exactly \(k\) is prescribed. Use one measured point as anchor, store every other useful point's XOR against it, and answer exactly those pairs inside the useful bundle. A pair XOR cancels the mask even if it was chosen adversely. The probability of being included is independent of the true word. The anchor is paid and its value need not cross the seal.

**Converse.** Use a uniform raw word, uniform independent query, and a permitted fixed mask (take zero). Give the decoder all the pre-record bundle/code coins. After conditioning on them and on incoming state, a deterministic encoder partitions the \(2^k\) observed words into at most \(2^B\) cells. A pair involving an unmeasured point cannot be answered on a cell: an unmeasured bit can flip with no change to the probe transcript. Within a cell \(C\) of probability \(p=|C|/2^k>0\), draw the graph of experimental positions whose edge parity is constant on \(C\). These are exactly the candidate non-abstaining edges. A connected component of size \(z\) forces \(z-1\) independent affine parity equations (take a tree), and every edge within that component is constant by cancellation along paths. If \(r=\sum(z-1)\), then \(|C|\le2^{k-r}\), so \(r\le\lfloor\log_2(1/p)\rfloor\). Moreover \(\sum\binom z2\le\binom{r+1}2\), since merging two positive ranks only increases the graph's possible edge count.

A rare label may certify far more than \(\binom{B+1}2\) pairs; this **cannot** be ignored in the bound. Its contribution is at most \(p \binom{\lfloor\log_2(1/p)\rfloor+1}2\). Let \(F\) be the linear interpolation through \((0,0)\) and the dyadic points \((2^{-r},2^{-r}\binom{r+1}2)\). On a segment from \(2^{-(r+1)}\) to \(2^{-r}\) its slope is
\[
2\binom{r+1}2-\binom{r+2}2=(r+1)(r-2)/2 .
\]
The slopes decrease as \(p\) increases, and the interpolation is continuous at zero, so \(F\) is concave. Each step-shaped contribution bound is below that interpolation because its slope on that segment is \(\binom{r+1}2\), at least the chord's slope, and they agree at the right endpoint. Pad unused cells with probability zero. Jensen now bounds the sum by \(2^BF(2^{-B})=\binom{B+1}2\). Also no cell certifies more than \(\binom k2\) edges. Their minimum gives the claim. Conditioning on coins does not assume the policy itself must be deterministic: there are finitely many possible inputs/queries, so an almost surely zero-error randomized policy is zero-error against all of them for almost every fixed seed in this proof.

If a controller is allowed adaptive measurements depending on earlier observed values *inside the packet*, and any resulting data-dependent acquisition record is kept inside the payload seal, the same fixed-width two bounds still hold: a leaf can't determine an unprobed parity, and with all coins fixed the full raw cube is still partitioned by the payload label. The exact joint **variable-width** expenditures below are proved for precommitted bundles. With adaptive width the fixed-memory bound alone does not establish their exact price, so we make no such extrapolation.

## 3. Hard credit frontiers and the price of not knowing the query

Let \(L=\min(m,K,B+1)\), and suppose \(L\ge2\). After a sufficient fixed preamble, the best simultaneous coverage for every oblivious query and fixed-word sequence at every subsequent packet, with hard \(a t\) cumulative spending, is
\[
\boxed{\rho_{\rm late}=\frac{\binom L2}{\binom m2}\min(1,a/L).}
\]
Here probabilities are over the hidden operating coins on a fixed sequence, not conditioned on a history that reveals the controller's private phase. With \(L<2\) coverage is zero.

Indeed for any chosen bundle of size \(k\le K\), the expected number of certified edges under the uniform test is at most \(\binom{\min(k,B+1)}2\wedge\binom m2\). Its coverage per probe is maximized at \(k=L\), at rate \((L-1)/2\) edges per unit, and its absolute maximum is \(\binom L2\). Thus at any tick the uniform-test coverage sets a lower bound on expected probe consumption. Summing after the quiet prefix and using the hard bound on each execution (hence also in expectation), then letting time grow, proves both limits. The proof chooses no test query after seeing the private bundle.

For realization use the whole \(L\)-point useful bundle with time-marginal frequency \(\beta=\min(1,a/L)\), and buy nothing otherwise. A balanced trigger with private phase \(U_0\) is
\[
I_s=\lfloor\beta s+U_0\rfloor-\lfloor\beta(s-1)+U_0\rfloor
\]
on the \(s\)-th operating tick. At rational \(\beta\) use a uniform phase on the finite grid of its denominator, so each trigger has mean \(\beta\) and every prefix has at most \(\beta s+1\) triggers. Reserve \(L\) from the quiet phase, e.g. \(aN\ge L\). Charge a full batch before executing it and spend at most \(a(N+s)\) at every prefix; a clock is itself counted. Choose the subset uniformly only on triggered events. Rational parameters suffice, with limiting values approached from below otherwise. At \(a=0\) there is no positive coverage. One cannot simultaneously demand a fresh positive purchase probability after **every** realized history under a hard insufficient rate: an all-positive finite history can exhaust it. Balanced marginal frequencies, not an assumed series of independent affordable actions, are what this construction delivers.

Knowing the pair before acquisition allows two probes and one payload bit, giving \(\rho_{\rm early}=\min(1,a/2)\) when \(B\ge1\) and \(K\ge2\). Fewer than two measured positions cannot verify its parity under the uniform test. Thus two seemingly equivalent small purchases across different packets need not substitute for one informative within-packet experiment. The difference is both a joint experiment requirement and a timing price.

### Seeing the sealed state makes a different frontier

Under exposed-label queries any packet with an unmeasured location has an uncovered pair, which an observer can select. For a full \(m\)-point bundle, a cell certifying all pairs is contained in one global-complement class of words. There are \(2^{m-1}\) classes of size two. If \(2^B<2^{m-1}\), at least one label must be a non-full catch-all, so at most \(2(2^B-1)\) out of \(2^m\) words can have full coverage in a deterministic code. This is tight by assigning individual labels to \(2^B-1\) selected classes and the remainder to a refusal label. An independent uniform word dither, chosen before measuring and removed from the reported parity, gives the same success probability pointwise in every fixed word. The dither is charged metadata, not hidden payload. Even when the observer knows the dither, every query is answered on the full cells.

Define
\[
\phi_B(m)=
\begin{cases}
(2^B-1)/2^{m-1}, & B<m-1,\\
1,& B\ge m-1 .
\end{cases}
\]
For \(K\ge m\) the exact exposed-label coverage is \(\min(1,a/m)\phi_B(m)\), attained by the same funded balanced trigger at full width. For \(K<m\), it is zero. This is not a bound for a questioner who is allowed also to stop exactly when a bundle is missing or a refusal label is observed. In particular small \(B\) does **not** imply zero exposed coverage if full bundles are occasionally bought; some rare cells can answer every pair.

For example \(m=8,\ B=3,\ a=3/2\) gives \(9/112\) coverage when a four-probe useful bundle is allowed, \(3/112\) under a strict width-two hardware cap, \(3/4\) when told the pair first, and \(21/2048\) when the late questioner sees the label and all eight probes can be bought. These regimes differ even when all probes have identical marginals.

## 4. Partitioned context information and exact pooling in one regime

Partition the physical positions into disjoint groups \(j\); each group has \(m_j\) positions with a certified common mask for its own window, so across groups the masks need not agree. The possible late pair lies wholly in one group. Set \(L_j=\min(m_j,B+1,K)\ge2\), \(Q_j=\binom{m_j}2\), and demand pointwise coverage \(\rho_j\) for each group. Define a useful-bundle firing rate and a minimum unit cost
\[
\beta_j=\rho_j\,Q_j/\binom{L_j}2,\qquad
c_j=L_j\beta_j.
\]
If some \(\beta_j>1\), even a dedicated event for that group cannot meet its target.

**If the active group is revealed before purchase**, the cost per occurrence is exactly \(c_j\). Use that group's private balanced trigger on its own occurrence count. For any fixed group sequence, if the available prefix budget dominates \(\sum_j c_j n_j(t)\) plus a bounded reserve \(\sum_j L_j\), this gives a common hard-solvent policy. Here \(n_j(t)\) counts operating occurrences. Under unrestricted fixed context traffic the long-run hard-rate requirement is \(\max_j c_j\); if known exposure constraints are tighter the cumulative condition can save credit. This is an acquisition policy using an authenticated class label, not an inference of jointly valid probes from marginal statistics.

**If the active group is not revealed until after the seal**, a common policy must meet every group guarantee on the same pre-purchase situations. The required average cost is at least \(\sum_j c_j\). For the lower bound fix uniform raw values in all groups; condition on the measured values outside the tested group. They are independent of the tested group's raw word under this prior. With a fixed bundle, the earlier seal argument bounds performance for group \(j\) by its useful-width envelope, even if the data label encodes relationships to other measured groups. This forces average spend at least \(c_j\) **in that group**. The same distribution over pre-query purchases serves all tests, so the group costs can be summed. No oracle declares which test constraint is currently being evaluated.

If \(\sum_j\beta_j\le1\), this lower bound is tight: use an exclusive menu with a full \(L_j\)-bundle from group \(j\) on a fraction \(\beta_j\) of packets, otherwise nothing. A finite rational template, hidden uniform rotation, and a pre-funded worst partial-template cost give the joint hard prefix accounting with the exact marginal frequencies. The useful payload \(B\) is reused, not added between groups. If \(\sum_j\beta_j>1\), this particular sparse schedule is not viable, and the same lower bound need not by itself capture the additional interference between simultaneous group probes and label width. For broader finite models one may enumerate deterministic precommitted designs (bundle plus seal/read rule) and optimize a mixture: each lawful fixed input/query imposes a linear coverage constraint, and each design has its true bundle cost. A rational periodic template with a reserve realizes such a mixture on the modeled fixed input stream. If the measurement fault can choose a legal outcome *after* inspecting the chosen design, use the design's worst legal coverage indicator in that constraint, not a hidden draw interpreted as IID precision. This finite optimization is not a general efficient solver and does not presuppose additive probe quality.

Two disjoint four-point groups with \(B=2,\ K\ge3\), and \(\rho_j=1/4\) suffice to see the difference. Here \(L_j=3,\ \beta_j=1/2\). A late group costs at least 3 probes per operating event in the long run and exclusive hidden-phase triples attain it; an early correct tag costs only \(3/2\). Each triple has identical individual probe quality. Knowing which combinations need to coexist in the same seal creates the budget saving.

## 5. When no budget allocation can repair the reference law

In the stylized signed probe model let the legal vector of flips belong to a calibrated set \(\mathcal E_v\) independent of the arbitrary raw word, at the selected joint acquisition window. For a queried measured pair \(\{i,j\}\) its target is robustly determined by that transcript **if and only if** \(E_i\oplus E_j\) is constant over all legal \(E\in\mathcal E_v\). Sufficiency is subtraction of the known parity offset. Necessity: two feasible error vectors with distinct pair parity fit the same observed \(Y\) with respective raw truths \(X=Y\oplus E\), which give different target answers. This persists even with all positions measured. Equivalently, the pair parity must vanish on the span of differences of admissible error vectors. This difference-set condition is about the joint kernel support, not how often each individual reference looked right. In the main model the offset is zero for same-window same-mask pairs, so even adversarial common mask drift is harmless.

For two positions compare two channel laws, both with error marginal \(1/10\) on each coordinate at every fixed truth. Law A flips both with probability \(1/10\), else neither. Law B flips just the first with probability \(1/10\), just the second with probability \(1/10\), else neither. Under fair independent raw truths the visible pair of readings is uniform in both laws, while physical parity error is \(0\) versus \(1/5\). In law B every observed pair admits both target parities, so a verifier with zero wrong answers must abstain. If the per-packet flips persist under repetition, any number of additional reads of the same latent displayed values leaves the ambiguity intact. This counterexample is about assuming a joint cancellation certificate from individual calibration; spending efficiently conditional on that certificate is a separate theorem. A physical fixture must measure same-window *joint parity faults*, not just certify two single-probe marginal accuracies.

## 6. Reproducible checks and boundaries

The [predictions were saved first](BUNDLE_PLAN.md). [bundle_exact.py](bundle_exact.py) enumerates 15, 4,140 and 32,768 unlabeled seal partitions for its selected widths/budgets, including cells with a variable answerable set. It verifies 1,105 rational support inequalities and the equal-marginal different-joint noise negative. [Exact output](bundle_exact.json).

[bundle_replay.py](bundle_replay.py) executes six fixed synthetic cases, 196,608 packets, no errors on accepted answers and no spending violations at any prefix. It separately cross-checks 1,248 edge/slot comparisons by enumerating hidden phases in the two-group experiment. Realized acceptance fractions for its one-group cases are about 7.85%, 2.63%, 75%, and 1.03%, respectively. The two-group cases deliver about 25% each, with average probe rates about 3 and 1.5. These finite gains are sanity checks of the mechanism, not confidence intervals for a field installation or proof of the analytic converse. [Replay](bundle_replay.json). Run both Python scripts with \(\texttt{python3 -B}\).

The argument uses elementary binary rank/graphic components and a zero-error partition bound, related to [Edmonds and Fulkerson's matroid formulation](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf) and [Witsenhausen's zero-error side information problem](https://doi.org/10.1109/TIT.1976.1055607). No literature priority is asserted. The calculated frontiers depend on the late question asking a pair parity, exact shared-mask cancellation inside a calibrated window, finite payload labels, and the stated coverage timing. They do not certify a real electromagnetic reference or a trained encoder. No Stage19, physical readings, GPU training, or previous blind data were touched.
