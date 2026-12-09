# Q11: why a coordinate swap does not establish physical evidence use

The intact / coordinate-swap / status-only / full-erasure comparison is a useful alarm for dependence on an input block. It cannot, even with noiseless scores and every available donor swap, establish that a host used the **task-relevant physical coordinate** rather than a correlated nuisance inside that block, or that status has no effect while coordinates are present. Here is a counterexample with physically realizable baseband inputs and a minimal matched-intervention redesign.

This addresses the [host-evidence question](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md), using the [separate coordinate/status interface](https://github.com/20171806011/EM-FloatFormer/blob/a2f665f2eed0fc1735e5d210b6b3b1c7583613f8/research/stage10/common/contracts.py#L364-L393) as motivation. It is not a diagnosis of any particular trained host or hardware capture.

## 1. An exact observational equivalence

Let P∈{0,1} be the true target: the sign of a relative phase (which of ±π/2). Let N∈{0,1} be a nuisance amplitude setting, and S∈{0,1} an ancillary status bit. A recording with any P,N can be produced as two complex samples

    z_1 = A_N,   z_2 = i (−1)^P A_N,   A_N = N+1.

The sign depends on P, not on the amplitude. The physical-coordinate block exposes (P,N), and S is a separate field. The initial recording collection happens to have P=N=S, equally often zero and one, for example due to the order of capture. S need not be a physically meaningful control; the proposed matched experiment below only uses status assignments supported by the acquisition protocol.

Consider three deterministic hosts. With ordinary full inputs they output:

    Physical host: P.
    Proxy host:    N.
    Gated host:    P at S=0, otherwise N.

Each outputs a default zero when the coordinates are removed. The four legacy conditions give the outputs below, for original setting s and any donor setting b:

| Condition | Supplied input | Output of every host |
|---|---|---|
| Intact | (s,s,s) | s |
| Replace the whole coordinate block | (b,b,s) | b |
| Status only | (missing,missing,s) | 0 |
| Full erasure | all missing | 0 |

So the three hosts are identical **on every evaluated example**, not just in accuracy. The agreement holds for any choices of valid legacy donors, and even if the swapped output is scored against the donor truth as well as the original truth. In the opposite-donor case, receiver-truth accuracies are 1, 0, 1/2, 1/2. The proxy host never uses P; the gated host uses the nonphysical status in ordinary inputs and ignores P in one valid status regime, despite identical status-only and erasure behavior.

On valid acquisitions with matched N,S and only P changed, the three hosts instead show physical-direction effects (1,1), (0,0), and (1,0) at S=0,1. At fixed P, toggling the nuisance reveals complementary effects. These are not arbitrary impossible coordinate edits: changing the sign of z_2 at fixed amplitude gives both physical cases. Conversely, at fixed phase sign the common gain can change while the answer is still the same. If a status stratum lacks a valid paired acquisition, make no claim for that stratum.

Even granting **all** block swaps among the initial recordings, the tested full-input support is exactly P=N. At each of four matched nuisance/status combinations, one of the two P levels is untested. There are sixteen deterministic extensions agreeing on all tested cells, realizing every vector of four matched directional effects in {0,1}^4. On balanced valid P,N,S, their possible accuracies span 1/2 to 1. No label rescore or larger same-support test set resolves this.

## 2. What matched interventions identify

For a matched, valid nuisance/acquisition context n and status setting s, let μ_ps(n) be the probability the host answers “1” under a genuine acquisition with target P=p (mean over a prespecified decoding randomness protocol). The primary effect is

    D_s(n) = μ_1s(n) − μ_0s(n).

Since the true binary answer is P, balanced accuracy of the two phase levels in this matched context is exactly (1+D_s(n))/2. D_s measures a task-aligned response to **this physical contrast**, not just any output flip. Run it at both valid status settings when possible; D_1(n)−D_0(n) identifies whether responsiveness changes across status settings on this contrast. If S is merely an observed stratum rather than an independently assigned factor, this is a comparison of stratum-specific contrasts, not a causal intervention on S. Average the effects over the same nuisance distribution in both strata or report strata separately. A nuisance-only manipulation at fixed P is a useful falsifier for reliance on correlated physical coordinates.

A separate estimand is the probability B of a **correct paired directional flip**: answer 0 on the P=0 member of a pair and 1 on its P=1 member. Record joint outputs under a declared pairing of old recording/session and decoding seeds or repeats. Knowing just the two marginal probabilities p_0,p_1 does not identify B; it gives the sharp interval

    max(0,p_1−p_0) ≤ B ≤ min(1−p_0,p_1).

The lower and upper bounds are achieved by suitable joint tables with the same marginal probabilities. D_s is the fraction of correct flips minus the fraction of reversed flips under any common coupling. So aggregate or per-cell scores alone need not say how often the host consistently follows the answer within a matched pair.

### Minimal support and sharp partial identification

In an unrestricted finite host response model, a linear contrast sum_c w_c μ_c is identified from tested cells O **iff** every nonzero-weight cell is tested. In fact, denoting the known contribution by K, the sharp interval is

    [K + sum_{c not in O} min(w_c,0), K + sum_{c not in O} max(w_c,0)].

The means on untested legal cells can independently range in [0,1], and both endpoints are attained by assigning zero or one there. This statement is about an agreed set of legal inputs and imposes no smoothness, functional form, or shared decoder-noise assumptions. For a single D_s, two matched P levels are necessary and sufficient. For the 2×2 P-by-status interaction at fixed nuisance, every one of four cells has nonzero coefficient and all four are therefore necessary, absent extra assumptions. Unsupported strata should be marked missing or bounded, not completed with deliberately corrupted inputs as if they were legitimate captures.

The result does not deny that a clean swap can identify dependence on the manipulated **block** at the tested inputs. If P is the only independently changed, relevant part of a legal matched input and its effect is measured, that swap is already a valid directional intervention. Nor can any behavioral ablation distinguish two internally different implementations with the same complete input-output function on the relevant support. The target proposed here is reproducible, task-aligned behavior, not an inference about attention, weights, or the model's private reason.

## 3. Suggested Q11 change before a larger run

1. Keep the existing four arms as diagnostics. Label whole-block donor swaps (and missingness conditions) separately from physical causal tests. If feasible, keep both original-label and manipulated-valid-label scores; do not leave the truth convention implicit.
2. Freeze the encoder, host, prompt, and nonphysical metadata rules before collecting matched pairs. Choose a physical contrast with a known answer change, such as relative phase sign under fixed amplitude, reference, acquisition status, and sample format. Capture both directions, or generate the paired stimulus upstream of the **frozen** encoder. Verify what changes in the actual host record; if status, route, prompts, or incidental coordinate proxies also move, the manipulation does not isolate the proposed channel. Merely flipping unchecked bytes does not establish matched physical validity. Record whether a direct physical decoder can recover P from the interface, to separate a missing representation from a host that fails to exploit one.
3. Where legal, cross the contrast against both status settings and independently vary one known nuisance at fixed true answer. Randomize or counterbalance order, hold out whole recording/device groups, and use a predeclared pairing for stochastic answers. Publish D_s with its context and uncertainty, correct and reversed pair counts, the nuisance effect, and unsupported cells. A status-only null cannot replace the in-support interaction test.

The minimal acceptance evidence is not “the full block mattered.” It is “holding this valid context fixed, changing the intended physical fact changed the answer in the predicted direction; changing the nuisance did not.”

## 4. Reproduction and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true HostEvidence.lean | cmp - lean-axioms.txt

Lean 4.19 checked nine declarations, including exact equality of all legacy predictions, matched physical and nuisance effects, a missing-cell witness for every interaction coefficient, and sharp paired-count/interval ingredients. Independent exact Python verifies the four distinct synthetic baseband stimuli, all 16 observationally equivalent extensions, 768 missing-cell linear contrast bounds, and 384 marginal-count pair settings. The general partial-identification and experimental design arguments are written. No host model, laboratory receiver, real RF data, or new measurements were used.
