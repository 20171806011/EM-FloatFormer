# Noisy reciprocal calibration: when a labeled anchor can locate an old window

**Decision.** On a reciprocal passive combiner, visibly different labeled coherent anchors help to certify which old input was decisive, but the error amplifies as the **inverse separation of those anchors**. That dependence is necessary even on a lossless, fully occupied two-port with an exact entire equal-power scan. A single independently calibrated, nonzero unequal-input pilot can bypass the fragile anchor factor on that two-port, with an explicit bound for both old and new meter errors.

This extends the [exact two-window ambiguity](https://github.com/20171806011/EM-FloatFormer/commit/657ab9e81e986ffc7218c430d0fbcb8235f159ff), the [exact reciprocal block classification](https://github.com/20171806011/EM-FloatFormer/commit/9d6ae45b9396e4fafe21354be1cf8457f76a244a), and its [formal algebraic bridge](https://github.com/20171806011/EM-FloatFormer/commit/cf3c6c28d291770e48f97d523d28f193f6cd5d2e). The preceding [crossed phase-bank stability result](https://github.com/20171806011/EM-FloatFormer/commit/19fbcb7a2472115256b3d24c27ed193bcacba1e7) is about an XOR code and a crossed distribution, not physical reciprocal calibration. No empirical data, model accuracy, or nonlinear receiver is covered by this note.

## 1. One reciprocal edge needs two labeled anchors, not a support classification

Assume coherent, narrowband, linear reciprocal transfer U, with registered input/output IDs and row norms at most 1. For comparing measurements we require shared complex phase reference, stable gain and fixed transfer throughout calibration and the intended intervention. Let c=U·1 be the labeled complex common-input output, and let
```text
K[i,j] = U[i,j] * conjugate(sum of U[i,k] over k != j).
```
A second feasible transfer V has anchor d and corresponding K'. Symmetry gives the same complex value u=U[i,j]=U[j,i] in rows i and j, and similarly v for V. In each row,
```text
u conj(c_i) = |u|² + K[i,j].
```
Subtract the two transfers and then the two rows for i≠j. The unknown change in |u|² cancels across the reciprocal edge:
```text
(v-u) conj(c_i-c_j)
  = (K'[i,j]-K[i,j]) - (K'[j,i]-K[j,i])
    - v conj((d_i-c_i)-(d_j-c_j)).
```
This identity is exact without assuming any sparsity. Taking magnitudes, using |v|≤1, and converting complex-amplitude change to power change gives
```text
||v|² - |u|²| <= 2 ( |∆K[i,j]| + |∆K[j,i]| + |d_i-c_i| + |d_j-c_j| )
                     / |c_i-c_j|.                 (nonzero denominator)
```
One may use the tighter entry-specific |u|+|v| instead of 2 and keep |v| on the anchor terms. This compares **every pair of admissible transfers**; a constrained fit, if feasible, is one representative, not evidence that its point prediction is unique. If the receipts have separate disk radii ε for each c or K, use twice each radius for inter-world differences and lower-bound the denominator by `|ĉ_i−ĉ_j|−ε_c,i−ε_c,j`; a nonpositive lower bound yields no certificate from this route. Intersect with the trivial interval [0,1] and any tighter prior constraints. For unitary U the diagonal is also constrained by the off-diagonal powers and exact row energy. Exact reciprocity is essential; unverified approximate symmetry has no implicit budget in this result.

### Practical reduction: only 1+3n equal-power excitations for the required K's

For one column j change **only its phase** to φ, keeping all input magnitudes fixed and all other inputs at phase zero. The power is `P_i(φ)=baseline_constant+2 Re(exp(iφ) K[i,j])`. Retain one common φ=0 baseline and use π, +π/2 and −π/2 per column. The real part is `[P_i(0)−P_i(π)]/4`; the imaginary part is `[P_i(−π/2)−P_i(+π/2)]/4`. If per-power absolute meter error is ≤ε, the component errors are ≤ε/2 and the per-K complex error is ≤ε/√2, **with no sum over n entries**. Each input setting may be read at each output; 1+3n counts distinct settings, not all scalar receipts. This suffices for the stability identity, not for recovering all off-diagonal products or predicting arbitrary dense held views. Phase-setting errors or nonlinear gain changes must be accounted for separately.

## 2. The inverse anchor separation is necessary, even on full support

Choose positive r,s, r²+s²=1, r≠s, and let ζ=exp(iα). The reciprocal two-port U has diagonals rζ, r conj(ζ) and off-diagonal is. It is unitary. Form V by exchanging r and s everywhere, then multiplying by the global phase `g=(r+is)/(s+ir)=2rs+i(s²−r²)`. These are different registered transfers, not a port relabel. Each row has norm one and the two row cross-products are exactly equal across U and V, so every equal-input-amplitude power scan agrees. In particular, repeating balanced scans cannot separate them under matched measurement errors.

Each coherent common-input anchor of V differs from the corresponding U anchor by
```text
(gs-r) ( exp(±iα) - 1 ).
```
Since |gs−r|=D:=|r²−s²|, the per-anchor distance is 2D|sin(α/2)|. Thus the midpoint of the two anchor vectors is an admissible **shared old receipt** at complex error radius η=D|sin(α/2)|, for both anchors. Its labeled inter-port gap is `γ_obs=|r+gs| |sin α|`, nonzero if 0<α<π. For r,s bounded away from zero and small α, η/γ_obs is within absolute constant factors of D, the discrepancy in any one switched tap power. Taking r,s near each other gives arbitrarily small D and arbitrarily accurate measurements without losing full support; taking α small while keeping D fixed makes the old receipts arbitrarily accurate at fixed power ambiguity. This is a matching local order lower bound, not a loose sine upper bound or a proof based only on the singular α=0 setting.

For an **indexed** intervention on coherent original inputs (1,1), compare the two old windows on output 1. A legal edit multiplies one input by the same ρ∈(0,1) without changing the other input or the transfer. The difference between window-1 and window-2 power drops is exactly `(1−ρ²)(|U[1,1]|²−|U[1,2]|²)`: the common cross term cancels. This changes sign between U and V. The nominal held balanced powers, even with ideal error, do not choose the correct causal rank. Any estimator based on the common receipt has worst-case tap-power error at least D/2; a randomized binary rank answer has worst-case success at most 1/2 at that receipt. With independently repeated metrology that demonstrably shrinks the error radius below the required margin, the compatibility set may shrink; this is a fixed bounded-error, not unlimited-sample Gaussian impossibility.

## 3. One extra calibrated intensity replaces the anchor denominator

For the declared two-port, choose **two nonzero** certified pilot amplitudes z₁,z₂ with Δ=|z₁|²−|z₂|² ≠0, unrelated to the target edit. On output 1 let q=|U[1,1]|² and p=U[1,1] conj(U[1,2]); p is K[1,1] in this two-tap row. The response is
```text
Y = |z₂|² + Δ q + 2 Re(p z₁ conj(z₂)).
```
Using old complex-product radius ε_p and newly measured power radius η_Y, subtract the estimated cross term and divide by Δ. This yields the certified bound
```text
|q_hat − q| <= (η_Y + 2 |z₁ z₂| ε_p) / |Δ| .
```
No coherent anchor enters. A rank verdict on the all-ones original is valid when the resulting interval lies on one side of 1/2. At fixed pilot energy E, the numerator cost from ε_p is ε_p sqrt(E²−Δ²), so the strongest *legally available* imbalance minimizes this sufficient radius under a fixed absolute meter budget. For two specified compatible worlds with exactly the same p, the independent pilot readings themselves are separated if and only if `D |Δ| > 2η_Y` (closed-interval midpoint lower bound). That exact pair statement is inherited from the exact-archive case; the new worst-case error bound also charges the uncertain old p. With correlated errors use the appropriate joint feasible interval, not an independence assumption. This pilot claim does not generalize to arbitrary dense multiport orientations without additional observability: a two-input excitation in a different system may share other unknown taps.

**Concrete no-noise-scan / noisy-anchor witness.** Take r=4/5, s=3/5 and ζ=(24+7i)/25. The true U anchor gap is 56/125; the squared radius needed for the shared midpoint is 49/31250 <(1/25)². With ρ=1/2 the two drops are 384/625 and 1011/2500, in opposite order in the two transfers. The independent co-phased pilot `(12/13,5/13)` yields powers 14661/21125 and 10496/21125 (gap 833/4225). Even if η_Y=1/20 and the old p radius ε_p=1/500, the above estimate has error ≤869/11900, less than 7/50, which is either true q's distance from 1/2. Thus the pilot separates even with finite errors in both the old scan and new read. If metrology cannot bound the reference frame, input amplitudes, or gain independently, do not apply the numeric certificate.

## Reproduce and checked scope

```sh
python3 verify.py
lean --trust=0 -DwarningAsError=true MultiportStable.lean
sha256sum -c SHA256SUMS
```

[Exact rational CPU replay](cpu-result.json) verifies 273 pairs of reciprocal calibrations, 40 grouped phase-stencil coefficients including dense 4-port unitary cases, both indexed ranks and the pilot budgets. No receiver measurements, trained model or GPU. [Lean 4.19.0](MultiportStable.lean) checked 15 declarations ([axioms](lean-axioms.txt), no `sorryAx`): coordinate-level reciprocal differencing and cancellation, scaled edge and pilot error bounds, stencil extraction, and the exact full-support unitary example with overlapping noisy anchors and separating pilot. The general complex norm/triangle argument, continuous family, local-order lower bound and metrology assumptions are written proofs, not fully embedded Euclidean-complex Lean semantics.
