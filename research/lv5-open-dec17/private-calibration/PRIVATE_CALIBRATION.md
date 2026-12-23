# R56: The exact price of a private noisy calibration hint

## One mechanism, two different knowledge costs

An archive observes x∈{0,1}^n and a private early signal e about an unknown world θ. At sealing, it writes one of at most 2^B labels. No hidden token lets e reappear after seal. Later a target j arrives, and a paid probe of indexed channel i returns the marked value x_j if i=θ, and a common null otherwise. All unsuccessful replies are exactly the same (no timing or secondary calibration leakage, repeated probes cannot change the mechanism). The archive never receives θ directly unless its calibration happens to reveal it. Target, true world and signal are selected without access to an uncharged randomness seed. The labels and paid reads are the resources, not any physical radio or energy assumptions.

Below are two results: a structural zero-error frontier for arbitrary finite world supports and multiple adaptive probes; and a prior-averaged positive-error frontier with a private rather than shared noisy hint. The latter only needs two worlds but demonstrates why storing calibration separately, or comparing hints by their information alone, can give the wrong resource answer.

## 1. Exact zero-error cover under an arbitrary support-only hint

For a possible early report e let S_e be the nonempty set of worlds compatible with it. The payload words x are arbitrary independently of e and world. Suppose at most k late indexed probes per query, with unrestricted adaptive choice. For each label ℓ and target j choose a set A_(ℓ,j) of at most k world indices and a fallback b_(ℓ,j)∈{0,1}. A label can represent (e,x) exactly iff for **every** j

    S_e ⊆ A_(ℓ,j)    OR    x_j = b_(ℓ,j).

The exact minimum number of labels is the minimum cover of all (e,x) by sets of this form. For a fixed e each set is a subcube (the free coordinates are precisely the j whose probe set covers S_e). An encoder selects a covering label. This is an unrestricted finite characterization, not a claim to a closed-form value or efficient optimizer for arbitrary supports.

Necessity: follow the probe decision tree with all responses null, for a fixed label and target. Its attempted indices form the set; at termination it has one fallback value. If S_e has an index outside this set, an adversary can realize the all-null path with that world and the label must answer correctly there. Sufficiency: use the set as the ordered probe plan, return the correct marked value on a hit and the fallback only after nulls. Thus within this indexed model adaptive schedules do not evade the set constraint even though adaptivity was allowed. The same zero-error necessity holds with independent coins by fixing a good tape for finitely many supported cases. This would fail if unsuccessful replies carried discriminating calibration information; the common-null assumption is substantive.

If any report has |S_e|>k then that report's entire n-dimensional cube requires 2^n distinct labels, and n archive bits are achievable by storing x. This is true even if that report is extremely rare. If all support sets fit individually, encoder-only hint knowledge still does **not** automatically make a decoder probe plan correct: sharing the entire hint or a suitable cover index is a distinct cost. As a finite illustration take four worlds, six reports whose supports are the six different pairs, k=2 and n=2. Exact width is two bits (four labels). To see why three labels cannot suffice: with only three fallback points every report must be covered by at least one probe-set occurrence, as otherwise its four payloads could not all be represented. The three labels provide exactly six coordinate probe-set occurrences and each covers only one of these reports, so every report is targeted once. The unique targeted subcube for that report is a line in the two-bit square, and the other two fallback points must form the complementary parallel edge. But each label is the unique targeted label of one report at each of its two axes. The other two fallback points cannot simultaneously form a line in both directions. Hence no three labels; storing x attains four. Reporting which of the six supports it is solely as a separate common probe plan would require six possible plans, not four. Reducing the remaining-world *cardinality* of each report is not the same as broadcasting the right plan at zero cost.

## 2. Exact private BSC-hint trade: one archive bit

Now θ is uniform over two worlds, x is independent uniform on {0,1}^n, j uniform on its n positions, and e is θ flipped with independent probability p, 0≤p≤1/2. The encoder sees e and x; the decoder sees only **one archive bit**, j, and one paid probe result. It is allowed to choose the probe and its fallback using archive label and target. The criterion here is prior-average bit error over θ,e,x,j. Independent private or shared randomness cannot improve that average: condition on any accessible tapes, fixing a deterministic pair of policies with the same average upper bound; randomness unknown to the other party can still be fixed in the converse as a hypothetical pair. A deterministic optimum exists.

Write a_{ℓi} for label ℓ's chosen world at coordinate i, b_{ℓi} for its fallback bit. Without loss output the true bit on hit; if an algorithm ever chooses not to probe, adding a probe cannot worsen a guess. Define the conditional failure cost of a candidate label by

    C_ℓ(e,x) = Σ_i 1{x_i≠b_{ℓi}} · (p if a_{ℓi}=e, otherwise 1−p).

The best encoder chooses the less costly label. The exact optimal error is 1/4−max E|C₀−C₁|/(2n), because E(C₀+C₁)=n/2 independently of all decoder choices. This weighted mismatch includes the implicit tradeoff of sending control knowledge versus encoding a payload-dependent value. It does not require the label to be a separate report of e.

### Polynomial-size exact optimizer, not heuristic random coding

Let δ=1−2p and use independent Rademacher sums S_j (S_0=0), each a sum of j fair ±1 variables. The exact answer is

    R_BSC(n,p) = 1/4 − (1/(2n)) max_(k+a+b=n) V(k,a,b;p),

where k,a,b are nonnegative integers and, with the two expectations taken over the same canonical independent distributions (not requiring a joint coupling),

    V = 1/2 E | kδ/2 + S_k/2 + p S_a + (1−p) S_b |
      + 1/2 E | kδ/2 + S_k/2 + (1−p) S_a + p S_b |.

This is a finite optimizer with O(n²) category triples, each computable from three binomial count distributions. Here k coordinates have opposite probe choices across labels, a have both probe world 0, b have both probe world 1. At the maximizing policy the two fallback words can be antipodal and all opposite-probe coordinates have the same label/world orientation.

**Why unrestricted policies reduce to those categories.** Fix e and condition on all other coordinates. At one coordinate let w₀,w₁ be its conditional miss weights (each p or 1−p). If fallback bits coincide, its contribution to C₀−C₁ is (w₀−w₁) times a fair Bernoulli. If fallback bits are opposite, the contribution instead has the same mean (w₀−w₁)/2 and symmetric spread (w₀+w₁)/2; the original spread was |w₀−w₁|/2. Replacing equal fallbacks by opposite cannot decrease the conditional expected absolute value: for any fixed offset, the average of its two absolute values at symmetric positions is nondecreasing in the spread. Apply this to each coordinate, no dependence across coordinates given e. On opposite-probe coordinates the deterministic shifts are ±δ/2 and scales always 1/2; common probes give zero shift and scale p or 1−p. The shifts have opposite signs across e. For each e the random sum is symmetric, and its mean absolute value is even and convex in an added shift, hence nondecreasing in absolute magnitude. Align all opposite-probe orientations to maximize this magnitude. Conditional e=0 gives one summand of V, e=1 swaps weights and flips common shift, giving the other. All resulting policies exist, so this proves equality, not just a designer's bound.

### Small sharp risk comparisons

For n=2 the exact optimum is **p/4**. Conditional mismatch weights are at least p, so the optimal two-word binary Hamming quantizer distortion D₂(1)=1/4 yields this lower. To attain, use fallback 00 on label 0 and 11 on label 1, probing that label's world. If x is one of these two words, send its label (a miss still answers correctly); for either mixed word send e and only a miss on its one differing position matters. For 0<p<1/2 this strictly beats two standalone extremes: send e but use no payload in the label (error p/2), or ignore e and encode the two-word quantizer (error 1/8). No strategy must spend an extra bit to separately retain the hint for this dual use.

Now replace the private BSC by a private erasure report: it reveals the true θ with probability 1−η and returns blank with probability η, independently of x. For identical B=1 and one probe, optimal prior error is **η D_n(1)/2**, where D_n(1) is the optimum uniform two-word average Hamming distortion. On the blank event, both worlds remain independent uniform even conditional on the payload-dependent label, so each probe misses half the time and two fallback words cannot do better. Achieve this using the same decoder (probe the label's world, then fallback to its assigned word), sending θ on a reveal and the optimal quantizer label on blank. For n=2 set η=h₂(p), giving equal mutual information I(θ;e)=1−h₂(p) in both experiments, but errors p/4 vs h₂(p)/8. The latter is strictly larger for 0<p<1/2 by strict concavity of h₂ above its chord 2p. This comparison is about distinct exact risk frontiers with the same information amount; it does not declare either observation more informative for all decision losses. Both models require n bits for zero error when a full-support report remains possible and one probe is allowed.

## 3. Fairness, paid randomization and limits

The displayed optimum averages over uniform true world, payload and coordinate, as well as calibration noise. It is already a lower bound on worst conditional error over fixed world, payload and target, and should not silently be presented as a deterministic minimax value. With **separately supplied shared randomness** this bound is also attained for ex-ante worst fixed (θ,x,j), leaving only noise and seed as sources of risk: use a uniform XOR mask for n payload bits, cyclic uniform target shift over n positions, and a uniform flip of the two world labels. The transformed case is uniform for every original case; the BSC or erasure report transforms consistently, the actual probe is mapped back to its real index and the returned bit is unmasked. No extra paid probes or label bits are needed, but the seed is n+log₂ n+1 entropy bits (order 2^(n+1)n) available at both ends; if it must be kept with the archive this is a separate resource. A uniform seed selected by an adversary *before* their input choice is a different order and not covered. No larger read menu with informative misses, repeated query state, nonlinear image sensor, hardware or correction of waveforms is implied.

## Replay

Run python3 audit.py and compare to audit.json. Direct integer exhaustive policies over fallback words and probe assignments are compared with the reduced binomial optimizer, including noiseless, almost noiseless, and uninformative cases. Exact check of the six-report subcube cover tries every pair of coordinate probe sets and fallback and certifies there is no three-label cover. No timing/model data or outside experiment was run.
