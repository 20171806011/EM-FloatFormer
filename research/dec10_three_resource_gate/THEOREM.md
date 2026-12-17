# Three different failures in one held task: old computation, fresh signal, and write direction

## 1. Locked physical/algorithmic interface and loss

Use a controlled calibrated signed scalar baseband experiment. Two independent old pilot modes carry X,Y ∈ {−1,+1}; the intact cache gives their exact signs. After sealing, a genuine new independently keyed coherent sign Z ∈ {−1,+1} is drawn. It is not a replay of an old pilot and is independent of the old signs and of calibration receipts in this fixed source. The reference task is a declared gated mixer output,

    Fθ(X,Y,Z) = αXY + βZ + Z(θ₁X + θ₂Y),    α, β > 0,    θ₁²+θ₂² ≤ R².

This can be constructed on a calibrated bench: the first term is a product of two independently instrumented old signed coordinates, the new-epoch sign modulates the direct path β and the two independently settable cross couplings to the old signs. Capture the signed scalar truth separately from the implementation being tested. The signs and commanded mixing directions are dimensionless; target, α, β, both θ entries, and additive feedback bounds are in the same calibrated signed amplitude units. The utility is amplitude squared, not cents, energy, accuracy, RF deployment probability, or number of ADC samples. Absolute scales can be made small enough for an ideal linear calibrated operating region. This is a contract for the controlled source and reference path, not a validated model of a real receiver's transfer.

For each θ and fixed calibration-receipt history, take arithmetic mean squared error over the eight equally weighted controlled (X,Y,Z) sign combinations **with that same θ**. Then take worst case over θ and all legal deterministic feedback errors. This ordering is essential: probe feedback must not encode the chosen benchmark sign triple, and θ is not silently redrawn per sign. Counts of eight are designed truth cells, not eight independent deployments. An affine implementation may choose coefficients using the entire calibration history, but after that its output in the visible raw signs is one fixed affine expression. Precomputing an interaction and supplying it as a “raw coordinate” changes this interface. No constraint is assumed on the length of the affine program, only its evaluated function class. A quadratic readout can use XY, XZ and YZ.

Separate the ports:

- OLD: before sealing observe X and Y. Comparisons that omit Y explicitly alter this fixed retained record. Even unbounded OLD capacity cannot see an independent future Z or a new-session unknown coupling that did not affect old receipts.
- FRESH: for the task epoch independently read actual Z (one coherent sign read). Giving a software formula, previous bit, or calibration pilot does not give Z.
- CAL: once the new setting is fixed, a separate calibrated **signed** reference probe with a declared unit vector u ∈ R² yields m=u·θ+e, with |e|≤η. E.g. inject independent, known coherent test drives into the two couplings, then read their combined residual from an independent reference after deducting the fixed baseline. Calibration is ahead of the eight scored settings and sees no actual Z from those settings; no noise independence or probability assumption is used. Two such references are two physical checks, not one paid bit or one joint terminal output. Under two probes the second unit direction may depend on the first report. No clipping, arbitrary amplification, direct read of the target truth, or data-dependent precision change is included.

## 2. Which changes can lower the prediction error?

The eight signs form a controlled factorial panel. Products XY, Z, XZ and YZ are mutually orthogonal over this panel and have norm one. In particular:

1. With intact X,Y and no FRESH, even an arbitrary function of the **entire exact old record** has risk at least β²+θ₁²+θ₂² at a fixed θ. Conditional on X,Y, the Z term has conditional mean zero, so the lower bound is the irreducible conditional variance. Predicting αXY reaches it. No extra past bit or computation law can impersonate a true independent future sign.
2. With Z genuinely read but an affine readout of the three signs, arbitrary coefficients c,d,e,f give risk

       α² + θ₁² + θ₂² + c²+d²+e²+(β−f)².

   Thus no affine reader can use the already present XY relation. Merely reading Z again or disclosing θ precisely does not grant the missing operations. Adding the product features permits the respective terms on this same old record.
3. If Y was **discarded at sealing** and only X was kept (not even a surrogate for Y), the comparison is different. Even exact Z, known θ and an arbitrary readout of X,Z leave α²+θ₂² at fixed θ. Preserve Y or a sufficient old statistic. This is not a universal lower bound for every shorter cache or a claim that additional late hardware cannot ever access old Y; the source and port restriction specify the collision.
4. After the quadratic reader is available and Z is genuinely read, a two-coefficient patch p in the XZ,YZ slots has risk ||θ−p||². Calibration now acts on parameter uncertainty, not missing episode evidence or insufficient arithmetic. More raw sign draws from the same exogenous source do not reveal θ without same-plane corrected reference truth.

Worst-case squared loss under the exact toy contract:

| Allowed task readout | Actual new Z? | Independently signed calibration reads | Sharp worst loss |
|---|---|---:|---:|
| Affine | no | any, even exact parameter truth | α²+β²+R² |
| Arbitrary old function | no | any, even exact parameter truth | β²+R² |
| Affine | yes | any, even exact parameter truth | α²+R² |
| Quadratic (or arbitrary output) | yes | 0 or 1 | R² |
| Quadratic (or arbitrary output) | yes | 2 | min(R²,2η²) |

The last two rows are exact minimax values. Their lower bound allows arbitrary readers once observations are fixed, not just arbitrary quadratic coefficients. Exact layers and gains for the restricted cases are separate; adding classification accuracy or expectation over random calibration would use a different scoring contract.

## 3. What one versus two independent bounded feedbacks actually guarantees

If one unit vector u is probed, any antipodal θ=±R v perpendicular to u can both have report 0 even with **zero** error. A decoder after that report sees the same X,Y,Z, so the mean of its two risks equals its risk at θ=0 plus R². That identity follows by squaring the two predictions' opposite residuals and averaging the signs. Some compatible world therefore loses at least R², even for wholly nonlinear software. The zero patch attains R². This is a **worst-case** guarantee, not “every possible single report is useless.”

With two signed calibration observations, take first u and the direction v(0) that the adaptive rule would use after first report 0. Before hindsight, both directions on that branch are fixed. Up to reversing the sign of the second **for the following calculation** (not changing its actual measurement), normalize notation so u·v ≥0. Let w be the unit perpendicular to u+v. Both |u·w| and |v·w| are ≤1/√2: the unnormalized perpendicular has squared norm 2+2u·v, while either squared projection before normalization is 1−(u·v)². Reversing the sign of v does not change a projection magnitude.

Take θ±=±ρw, ρ²=min(R²,2η²). Both truths are admissible; on each choose the first and then second additive error exactly minus the corresponding projection. Those errors individually have magnitude ≤η. Hence both produced reports really are (0,0), the chosen second direction is the same in the two worlds, and averaging opposite risks gives the same lower argument with ρ². This does not conflate mutually inconsistent branches of an adaptive policy. It proves the lower bound for deterministic reads and for any protocol requiring the same guarantee on every public random seed. It does not solve private randomized minimax in expectation with a world fixed before the seed.

For the matching upper bound use two actual signed orthogonal reference directions, read m₁,m₂, and take p=(m₁,m₂) when 2η²≤R², otherwise p=0. The direct use of the two exact units has squared coordinate error ≤2η², while declining to patch pays at most R². All compared arms still require the one FRESH read to know actual Z for each test instance. At η=0 the two controls recover both couplings exactly; a single control does not. A noise bound too large gives no worst-case advantage from these two measurements. Larger read budgets, different control energies, and tied stochastic errors were not analyzed.

## 4. Average permission is not permission on every late case

Assume Z and the product feature channels are already available. Consider an independently metered CAL report m along the **physical first coefficient axis**. Fix the positive side with s=m−η>0, and let u=m+η. Use only the nonempty trusted compatibility slice θ₁∈[s,u] intersected with the parameter disk. This includes θ₁=s at θ₂=0 and all both signs of θ₂ of magnitude no more than d=sqrt(R²−s²) **at θ₁=s**. These are separate compatible parameter worlds, not simultaneously true values. If the slice is empty, reject it rather than “authorizing” a patch vacuously. If |m|≤η, θ=0 is compatible and no strict mean improvement is warranted. Negative sign cases reflect θ₁ and the corresponding patch coefficient; below write only the positive branch.

**Mean release.** The mean gain of p is 2θ·p−||p||². The optimal uniform lower bound on this gain is s², attained by p=(s,0). The compatible θ=(s,0) is a matching upper witness for every p. Unless s=R, the perpendicular coefficient can retain both signs after this favorable report; an authorized average improvement does not identify the complete weight direction.

**All-case release.** At group h=XY ∈ {−1,+1}, the effect after multiplying away the unit sign Z and the irrelevant old sign is the scalar residual r_h=θ₁+hθ₂; the applied correction is p₁+h p₂. This yields pointwise squared-error gain

    r_h² − (r_h−p₁−h p₂)².

- If 2s²≤R², even at equality, each h has its own compatible world θ=(s,−h s) with r_h=0. Non-worsening there forces p₁+h p₂=0. Applying both obligations forces p=0; no nonzero patch can be safe on **all** cells even though the optimal mean guarantee is strictly positive.
- If 2s²>R², let g=s−d>0. Every admitted θ has θ₁≥s and |θ₂|≤d, hence r_h≥g for both groups. The update p=(g,0) guarantees g² gain on every cell. For any patch, choose the compatible θ=(s,−d) in group h=+1, where r_h=g, so no larger guaranteed gain is possible. The exact ceiling is (s−sqrt(R²−s²))², not the mean s².

The all-case threshold assumes a first-axis report, not an arbitrarily rotated calibration expressed in a new basis while holding the physical groups fixed. The positive regime guarantees improvements only for the eight declared sign cells of the same calibrated task. As a separate protected guard, with the new mode absent Z=0 the complete signed response stays exactly αXY under every permitted patch; no guarantee is claimed about unmodeled operating conditions or other previously learned tasks.

## 5. Minimal next controlled assay

Hold the cache and old references fixed while changing only one interface at a time: (a) cross X,Y to check the nonlinear old product using a direct verified arithmetic reader, (b) freeze the same old traces and expose or withhold the independently keyed new Z, and (c) keep both features and real Z available while locking a signed single-axis residual receipt, then compare one vs two independently calibrated axes on the local block. Predeclare which gate seeks mean improvement and which requires **no individual regression**. Use a real held same-plane scalar truth for adjudication; changing a prompt, exposing a status label or copying a score from an old record does not provide that evidence. If exact drive orthogonality, known unit vectors or a deterministic error bound cannot be independently attested, report that the contract is unqualified rather than using these thresholds on the unknown hardware. This is a mathematical run and a few exact synthetic controls, not a claim of a trained host or real measured performance.
