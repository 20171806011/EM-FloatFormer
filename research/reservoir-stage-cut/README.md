# Where is the old bit now? A selective-reset control for a two-stage memory readout

**Decision:** A final signal can agree sample-for-sample under every passive input and still admit different allocations of memory to a device and its readout. A signed contrast between two *identical recent input histories* distinguishes two simple allocations when either an intermediate state or a selective reset is available. Moving the reset earlier can reverse which stage appears necessary. This is an executable synthetic benchmark control, **not** a fit to a physical device, a new reservoir-memory metric, or an energy measurement.

## Why use this control?

[Das et al., Fig. 6(f) and Methods](https://arxiv.org/html/2511.08346v1) describe a magneto-ionic reservoir for a Mackey–Glass drive, imaged at 16 frames/s. For the unsmoothed, 64-feature readout the authors report opposite trends with input rate depending on whether apparent memory is expressed in frames or input steps. Their metric aggregates eight lag-specific regression coefficients of determination: it is not a count of independently retrievable bits. Separately, the output smoothing can involve a causal 51-sample filter (first-to-last frame spacing 50/16 = 3.125 s). Causal does not mean memoryless. The paper itself discusses the contribution of smoothing; the unsmoothed trend reversal is **not** an artifact of that filter. See the [published article record](https://research.aalto.fi/en/publications/reservoir-computing-in-a-lithium-based-magneto-ionic-device/).

We did not find a source for paired independent physical resets, matched prehistories and digital readout resets for that experiment. The same group's [Zenodo deposit](https://doi.org/10.5281/zenodo.15267035) supplies figure data, analysis scripts and an example video for a **different** 2025 PR Applied paper. We do not use it as an independent repeat of Fig. 6(f), estimate the device's memory time, or assert no other data exist. Instead the test below gives known positive, negative and cancellation controls for a future attribution experiment.

## Fixed inputs and access contract

Take a front-end surrogate D and a causal software readout R, sampled together. Each stage has a direct path plus one delayed tap of fixed age **one second**: D outputs v(t)=x(t)+a x(t−1 s) and R outputs y(t)=v(t)+b v(t−1 s). These delay lines are synthetic building blocks, not models of magnetism, the Savitzky–Golay filter, or camera noise. Four arms expose one scalar each: instantaneous input, the same software filter on a memoryless identity front end, raw D, and filtered D. They share the same drive, capture times, one scalar decoder, and maximum *per-stage* tap lookback. Both software arms have the same filter and buffer allowance; raw arms intentionally bypass it. The filtered-device path spans up to two seconds because it has two stages. All memory sources are accounted for.

Without intervention the final response is x(t)+(a+b)x(t−1 s)+ab x(t−2 s). This ordinary commutativity of cascaded linear filters makes (a,b)=(1,2) and (2,1) indistinguishable **for an observer of only x and y, with both assignments possible**, regardless of passive drive. An intermediate tap v or a separately known filter can distinguish them. The test is not a claim that the coefficients in the cited experiment are unknown.

## What the tests discriminate

**Passive lag prediction is not evidence of storage by itself.** A population-optimal one-scalar linear decoder predicts x(t−1 s) from each arm; the class is the same, the coefficient fits each arm. We enumerate the complete weighted binary triple law, not independent training/test records. On a symmetric Markov drive that retains its sign with probability 7/8 per one-second step, the instantaneous arm alone scores R²=9/16 despite having no storage. Under iid signs it scores zero. With (a,b)=(1,2) the iid instant/filter-only/raw/filtered scores are 0, 4/5, 1/2 and 9/14; swapping gains exchanges the two middle scores but leaves the final score fixed. R² here is the squared population correlation, not an amount of energy or an estimated retention time.

**Paired test, without regression.** Flip just the old sample from −1 to +1, replay exactly the same remaining input, initialize both FIFOs afresh for each twin and use the same reset schedule in each. Read the signed endpoint half-difference (y_plus−y_minus)/2; nonzero means the intervention's sign affected this scalar at the fixed deadline. The following are in arbitrary output units, not probabilities. D or R cuts clear only that stage's stored past, immediately before the named sample. They preserve the direct path and do not modify the other buffer, input, or clock.

| Age at query | (a,b) | No reset | D at −1.5 s | R at −1.5 s | D at −0.5 s | R at −0.5 s | Both at −0.5 s |
|--|--|--:|--:|--:|--:|--:|--:|
| 1 s | (1,2) | 3 | 3 | 3 | 2 | 1 | 0 |
| 1 s | (2,1) | 3 | 3 | 3 | 1 | 2 | 0 |
| 2 s | (1,2) | 2 | 0 | 2 | 2 | 0 | 0 |
| 1 s | (1,−1) | 0 | 0 | 0 | −1 | 1 | 0 |

For the two-second-old sample, D holds it through the early cut time; it enters R at −1 s. A late D reset leaves its effect intact while a late R reset removes it. An early cut gives the opposite diagnosis. With cancelling taps the one-second sample has **zero** passive effect and **two nonzero** opposite reset contrasts; saying “no stage remembered” would be wrong. The paired readouts compare cloneable synthetic episodes in the same units, not repeated measurements of one physical trajectory. These toy signatures do not uniquely localize arbitrary nonlinear, correlated, unobserved physical states.

**What would count on hardware:** recapture independent randomized histories with the same recent input, raw unfiltered readout at synchronized times, and an explicit measurement of reset selectivity or access to the stage boundary. Log delay in seconds and input symbols, actual digital state/lookback, and whether a physical reset disturbs the readout. If only final filtered output is observable or resets cannot be isolated, report system-level retention rather than attributing it to the medium. Wall-plug energy would require a separate measurement of drive, capture, filtering and readout.

## Replay and coverage

    python3 verify.py > fresh.txt && cmp EXACT.txt fresh.txt
    lean --version       # Lean 4.19.0
    lean --trust=0 StageCut.lean > fresh-lean.txt && cmp LEAN.txt fresh-lean.txt
    sha256sum -c SHA256SUMS

The standard-library Python FIFO is checked against an independent direct-path expansion on every length-seven binary tape, three delays, all 64 pairs of per-stage one-or-no-reset choices, and six gain pairs (1,032,192 sample comparisons). The paired experiment makes 5,184 signed checks across 8/16/32 Hz on independently initialized tapes; these are deterministic unit checks, not independent physical recordings. The exact weighted passive correlations and signed tables are in EXACT.txt. No floating tolerance, learned model or external download is needed.

Lean checks arbitrary passive signal equality under stage exchange for integer gains, and eight signed isolated-pulse identities for a two-tick delay and early/late cuts at the stated relative positions. LEAN.txt is the actual axiom output; no sorry or user axioms. The three frame rates, arbitrary nonzero common tails, the explicit FIFO-to-formula comparison, and the correlation table are covered by finite exact replay, not a new end-to-end Lean proof of the experiment. No claim of novelty for filter commutativity or of measured performance in any physical laboratory.
