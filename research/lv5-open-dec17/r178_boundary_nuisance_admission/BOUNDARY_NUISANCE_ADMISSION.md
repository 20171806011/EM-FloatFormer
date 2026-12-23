# Quadratic noise-calibration threshold near equal targets (R178)

In R177 the nuisance cost grew as the inverse squared decision margin in regular interior regimes. When the two true target signs are almost always equal, the same local pricing theorem changes: the production pair count stays inverse-square, but the number of paid nuisance anchors becomes inverse-linear. At a tighter equality promise the nuisance queries may not be needed at all.

## Calibrated synthetic model and boundary identity

Keep the R176 continuous sign/sufficient-ADC model, conditional independent symmetric channel flips with probability p, production pair mismatch π, true target mismatch θ, and one-bit risk r; two bits have risk p. The allowed tickets are R177's same-root production pair Bernoulli(π) and a trusted local truth Bernoulli(p) or a validated common-input Bernoulli(g(p)) with \(g(p)=2p(1-p)\). In the latter case the injected electrical-like input equality, local noise transport, and independence of the replicas must all be stipulated. One ticket does not secretly contain another. Qualification roots independently reset, late scoring truth stays separate, and actual B-bit storage, temporary ADC registers, counters, and readouts are ledger items distinct from qualification.

Define s∈[0,1/2) by g(s)=π. For θ≥0 we have π≥g(p), so p≤s. Direct algebra gives
\[
 r=s-\frac{(s-p)^2}{1-2p}.
\]
In particular \(s\) is the true **worst feasible** one-bit risk at fixed observable π, achieved by θ=0 and p=s. In an admissible interval close to that endpoint, the risk loss moving away is quadratic, and the derivative at constant π is θ=O(s−p). If s≤ε, a certified upper bound s≤ε suffices to admit one bit with no local p measurement. This one-sided observation also shows why symmetric interior-design lower bounds cannot be extrapolated by just substituting θ=0 into a formula.

## Local margin strip and sharp costs

Fix a known target ε in an interior compact interval of (0,1/2). Let Δ>0 be known and small enough, and restrict the candidate worlds to the strip
\[
 \varepsilon+\Delta\le s\le\varepsilon+5\Delta,\qquad
 0\le s-p\le4\sqrt{\Delta},
\]
with the R176 feasible θ range. Focus on the two separated classes \(r\le\varepsilon-\Delta\) and \(r\ge\varepsilon+\Delta\). In this strip (for sufficiently small Δ), the good-vs-bad test also coincides with whether 1 or 2 bits is the smallest qualifying format: in the bad case there is no admissible one-bit archive but 2 must be safe **for the selected axis alternatives**; to ensure safe fallback throughout the strip restrict the decision parameter set in addition to p≤ε. This restriction contains both lower-bound constructions below and only shrinks the upper-bound domain. Always keeping two when p≤ε is a conservative protection policy but not reliable minimum-format selection; the requirement here is small decision error under each class.

For δ bounded away from 1/2, exact-order minimax paid cost is
\[
 \Theta\!\left[
    c_{\mathrm{pair}}\Delta^{-2}\log(1/\delta)
    +c_N\Delta^{-1}\log(1/\delta)
 \right],
\]
where c_N is the cheaper valid local nuisance offer. Both a hard budget upper and worst-case expected adaptive-cost lower hold; constants are uniform for the fixed compact interior ε range. No derivative assumption on approaching p=1/2 is implied.

**Upper.** First estimate π with accuracy O(Δ) and invert g to estimate s with accuracy O(Δ); g' is uniformly bounded away from zero here. Estimate p to accuracy O(√Δ), either by a true anchor or by inverting validated common-input g(p). Clip s to its declared interval and p to its declared enclosing compact interval with width O(√Δ); real θ estimates need not be instantiated. Across this bounding rectangle, derivatives of r as a function of s,p are bounded O(1) and O(√Δ) respectively, including the small extension where a noisy estimate p can exceed s. With small enough constants the plug-in error is less than Δ, so both margin classes are correctly separated on the joint confidence event. Hoeffding and a union bound yield fixed caps O(Δ^-2 log1/δ) paired tickets and O(Δ^-1 log1/δ) nuisance tickets. If confidence remains unresolved, an honest policy retains the larger admissible format or reports no coverage of optimality, not an unlicensed small seal.

**Nuisance lower.** Fix s0=ε+3Δ. Find p=s0−d for which \(d^2/(1-2s0+2d)\) equals respectively 2Δ and 4Δ. Each solution exists uniquely at positive d and is Θ(√Δ), stays inside the feasible strip and p≤ε for sufficiently small Δ. Their one-bit risks are ε+Δ and ε−Δ. The entire cheap observation law is identical because s0 fixes π. A nuisance ticket has KL O(Δ) across the two alternatives, whether truth or valid g(p), by interior Bernoulli probabilities and p gap O(√Δ). Chain rule and data processing to the binary decision require Ω(Δ^-1 log1/δ) informative visits, even with adaptive mixtures of costly offers or expected stopping budgets. Sampling only cheap tickets cannot identify the minimum format in this paired regime.

**Production lower.** Fix p0 by using s0=ε+3Δ and choosing d with \(d^2/(1-2s0+2d)=3\Delta\), making r(s0,p0)=ε. Compare s0−2Δ and s0+2Δ at that same p0. Their r values are separated past the ε±Δ margins because \(\partial_s r=(1-2s)/(1-2p0)\) tends to 1 uniformly as Δ decreases. Both are feasible, p0≤ε, and both kinds of nuisance tickets are identically distributed; their cheap pair KL is O(Δ²). Thus Ω(Δ^-2 log1/δ) matched production roots are necessary. The two worst-case costs bound at least half their sum, matching the available fixed design to order. For sequential rules the nonnegative KL chain bound uses expected visit counts under the first alternative; padding/truncation followed by the finite-support decision argument gives the same conclusion and no claim that rare unbounded runs vanish for free.

## Tight promises and transport

If a separately trusted promise bounds 0≤s−p≤w=o(√Δ), the quadratic deficit is uniformly o(Δ). For the fixed two-sided Δ-margin selection, an O(Δ)-accurate estimate of s alone then suffices; nuisance purchase is avoidable. The particular strip used for the lower has widths Θ(√Δ), not this tighter promise. With an externally justified p transport tolerance τ, the local risk uncertainty at fixed observable s is O(√Δ·τ+τ²) near the boundary, by direct quadratic comparison with denominators bounded below. Thus τ=o(√Δ) is negligible relative to the margin in this regime, whereas τ on the √Δ scale can mask the exact iso-observable pair above. An unverifiable shared p or unpaired reset cannot supply that promise. An unknown accuracy requirement ε cannot be inferred from the score; a future tolerance not disclosed at seal time defines a different objective, e.g. retain two bits or build an interval and postpone the seal (paying for actual accessible raw). Unknown Δ would need a sequential precision policy or declared resource budget, not the same fixed caps.

No RF, instruments, live capture or native model evaluations were performed. Replay with python3 audit.py | cmp - audit.json. The audit checks iso-observable versus fixed-nuisance rational grids, and the tighter promise envelope; it is not Monte Carlo corroboration of the rate proof.
