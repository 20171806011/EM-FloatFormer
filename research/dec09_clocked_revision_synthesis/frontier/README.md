# Clock calibration does not replace an old baseline or identify a fresh lineage

This is the exact cache/read analysis for the companion **unwrapped** two-tone clocked-revision fixture, not a wrapped FFT-bin relabeling model. Its task is signed change in **physical Hz**, not absolute phase between clocks. Two independent reference tones can recover rate and LO. They do not recover a missing old baseline, prove which lineage supplied the fresh tone, or turn repeats of the same wrong receipt into evidence about the requested epoch. A known wrong-lineage receipt can nevertheless be useful if a stronger, independently validated relation holds between the lineages.

No new recording, inference, or external experiment was run. The executable companion fixture crosses old cache, one versus two references, and matched/wrong/stale receipts; exact-check.txt below verifies the optimal resource frontiers on its finite value tiers.

## 1. The physical quantity and its calibration

Let U_A,U_B be independently calibrated old carrier frequencies. Old raw input is gone after writing the C-label cache, before either query A or B is known. In the requested new epoch let V_A,V_B be the true new carrier frequencies. A query i asks for Δ_i=V_i−U_i, with absolute error strictly less than the separation threshold (we take fixed output tolerance 0≤e<10 Hz). Both U,V use the two physical tiers {200,220} Hz, so distinct possible changes differ by at least 20 Hz.

At the new sampler, an unwrapped rate d in cycles/sample is

    d=(v−L)/F,
    F in samples/second, L and v in Hz.

A rate is not itself a physical carrier frequency, and independently clocked records need not share F or L. With two known physical references 100 and 300 Hz and distinct, ordered, unaliased measured rates d_1,d_2 in the same acquisition, the affine lock is unique:

    F=200/(d_2−d_1),    L=100−F d_1,    v=L+F d_target.

The reference identities, co-acquisition and provenance are declared by the fixture; none follows from numerical alignment.

**One-reference alias even with a perfect old cache.** New clock (F,L)=(1000,0) with target v=200, and (1200,−20) with target v=220, both give d_1=1/10 and d_target=1/5. They can have identical target/reference IQ sequences by choosing the same phases in sample coordinates (as the companion receipt fixture does), and the same old cache. For old U_i=200 their needed answers are 0 vs +20 Hz and their tolerance intervals do not meet. Same-lineage repetitions of just these normalized observations do not distinguish the worlds. The second reference gives d_2=3/10 vs 4/15, which separates this pair. This counterexample excludes a separate absolute timestamp, known sampler duration, or another independent reference.

**Bounded coordinate errors, without using a clock-noise distribution.** Suppose independently admissible errors in the three measured rate coordinates are bounded by ±η, with disjoint ordered intervals and the target interval lying strictly between the two reference intervals. The resulting decoded carrier interval is exactly [v−2Fη,v+2Fη]. Indeed 100+200(d_target−d_1)/(d_2−d_1) increases with the target rate and decreases with either reference rate in that domain. Its two extremizers move both references together to one end and the target to the opposite end; the denominator is unchanged. At η=1/1000 and either concrete clock, the two physical tiers are separated by a 210 Hz midpoint despite these errors: the four explicit oracle intervals are in exact-check.txt. This is a rectangular worst-error calculation. It does not give stochastic independence to multiple observations, and it makes no promise at alias boundaries or overlapping rate intervals.

## 2. Exact old-cache / matched-read frontier

Once the clock lock and receipt identity are known, use the following optional finite repeat-noise layer for the estimated **new frequency tier**. It is the binary post-calibration kernel from the [mode-read exchange study](https://github.com/20171806011/EM-FloatFormer/blob/8479fcc45403394ce55fffebf507a29f207fa0f9/research/dec09_mode_read_exchange/README.md), not an empirical noise fit for the physical clock: one persistent session flip with probability δ and, conditional on it, independent read flips of probability p. The minimax binary tier error for q reads is β(q)=δ+(1−2δ)τ_q(p), where τ_q is the exact iid BSC majority error with fair ties. We call a read budget soft if β(q)≤ε for the desired worst-state failure ε<1/2. Purely exact calibration/measurement is soft with β=0. Reference acquisition cost is not hidden in q: these are q observations of the target tier under the stated calibration, not a claim about reference instrumentation cost.

Allow all 16 combinations of the independent old and new pairs. With two-reference lock and a verified target-lineage/current-epoch receipt:

- **If the read budget is soft, exactly four old labels (two bits) suffice and are necessary.** Store U_A and U_B; estimate the requested V_i's tier and subtract. For the lower bound fix the complete fresh pair to (200,200). If two old pairs collide, one of the two queries has distinct signed changes while the same fresh transcript has identical laws. At least one world has error ≥1/2 regardless of q. This is why a cache storing only the **old pairwise difference** cannot replace both absolute old values: (200,200) and (220,220) give the same old difference but different requested changes at a fixed new value.
- **If the read budget is hard, no old-cache size suffices on this support.** Fix the old pair and vary only the requested current tier. The two answers have disjoint tolerance intervals and a decoder constitutes a binary test of the fresh tier; its worst-state error is at least β(q). No additional past information separates these two independent future possibilities.

For example across two repeated-tier kernels with identical conditional single-read error 1/4, iid (δ=0,p=1/4) gets below ε=1/10 first at seven target reads (289/4096). The persistent kernel (δ=1/8,p=1/6) never gets below 1/10 in the same session. Thus the plotted exchange is an **old-baseline requirement** plus a **fresh-measurement threshold**, not "many fresh reads erase all old bits." These exact memory counts assume deterministic old encoding; the decoder may randomize, including fair ties.

## 3. What known mismatch can and cannot be repaired by memory

**Independent support, known wrong lineage or stale epoch.** With the true two-reference frame established, suppose the calibrated receipt is 220 Hz from B, or from a known prior epoch of A, while the query asks A now. Hold the receipt and the entire old pair fixed; true current A can be 200 or 220. Under the independent support the same receipt, even repeated noiselessly, is compatible with changes separated by 20 Hz. No cache stores the independent, unobserved new A. Returning the received 220 as an instrument diagnostic may be correct; using it as the requested new A is not. A receipt can be correctly calibrated and still not answer the query.

**A precisely bounded exception with a cache repair.** Restrict the same frequency tiers to the six worlds in which both lineages have the **same signed additive change**, V_A−U_A=V_B−U_B. This is a distinct support promise, not anything inferred from the two clock references. The fresh tap is fixed on B and correctly labelled B in the **current** epoch, even if the late requested answer is A. Then:

- With a soft read, exactly **two old labels (one bit)** suffice: store U_B, not the requested U_A; estimate V_B and subtract U_B. The shared-shift law makes that difference the correct answer for either query.
- With no old label, world (U=(200,200), V=(220,220)) and world (U=(200,220), V=(200,220)) have the same observed V_B=220 but requested Δ_A of +20 vs 0. They also share U_A=200, so even a cache of the requested old scalar alone fails. The relevant surviving baseline is the one that the new receipt is actually attached to.
- With a hard read, even full cache cannot rescue the independent fresh degree of freedom: fixing U=(200,200), V can be (200,200) or (220,220), requiring the binary test of B.
- The shared relation is promised only **at the requested epoch**. It cannot authorize stale B or stale A as current evidence.

Combining these gives a single small decision table:

| Acquisition and support | Exact old requirement for worst-state ε<1/2 |
|---|---|
| One reference with the alias pair, even target-aligned | Impossible for any old cache; same normalized receipt |
| Two references, current target-aligned, independent U,V | 2 bits if β(q)≤ε; otherwise impossible |
| Two references, known wrong/stale receipt, independent U,V | Impossible for any old cache; requested new state unobserved |
| Two references, current known B receipt, **certified shared shift** | 1 bit for U_B if β(q)≤ε; otherwise impossible |

A clean benchmark should vary these axes separately instead of calling them all “additional data.” Cross two versus one independent references, true receipt lineage and epoch, old-cache budget, and **declared/validated** relation support. The same calibrated numeric value appears in the positive and impossible cells; the decisive difference is whether it is tied to the question or joined through a proven relation. A capacity calculation on a wrapped logical bin ring is a separate abstraction and is not used to deduce any part of this unwrapped Hz result.

## 4. Reproduce and align with the companion

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true ClockedFrontier.lean | cmp - lean-axioms.txt
    python3 -B verify.py --physical-json /path/to/joint-clocked-revision/exact-check.json | tail -1 | cmp - joint-cross-check.txt

The rational Python checks all 15 partitions of the four old vectors on 16 independent-state worlds and six shared-change worlds; verifies 64 exact normalized phase positions for the aliased observations; computes all rate-error corners; and independently confirms the companion's 24-cell receipt output, alias/stale witnesses and high-tier interval. Lean 4.19 checked 12 declarations including affine clock-lock uniqueness, the exact normalized aliases, cross-multiplied interpolation monotonicities, disjoint tolerance certificates, old-label injectivity and the explicit wrong-baseline counterexample. The operational minimax/cache arguments and the use of bounded or stochastic observation models are written proofs, not end-to-end Lean statements. No model inference or RF experiment was involved.
