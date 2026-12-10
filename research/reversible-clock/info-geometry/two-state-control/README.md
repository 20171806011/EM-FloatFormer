# Why a two-state action becomes inverse time, but only to first order

The α/time term in the [reversible-clock project](https://github.com/20171806011/EM-FloatFormer/tree/0b12a86b7867ed6351863ecad3fa86b0c4929a23/research/reversible-clock/frontier-v4) emerges as a slow-driving limit in one controlled thermal model. **The first-order term is not a finite-time lower bound:** an exact binary example undershoots it in one direction and overshoots it in the reverse direction. This is an ensemble occupation-transfer model, not a device-energy measurement, and a logically reversible gate need not implement this transfer.

## Rates, bath and boundary conditions

A binary Markov chain has occupation p=Pr{1}, control q in [q_lo,q_hi] within [0,1], and rates k01=κq and k10=κ(1−q), with fixed κ>0. Infinite actuator levels q=0,1 are not allowed; if an actuator boundary equals 0 or 1, interpret that side as open. The bath temperature is Θ>0, β=1/(k_B Θ), and the energy gap E1−E0=−ℓ(q)/β with ℓ(x)=log(x/(1−x)) and E0=0. Those rates satisfy local detailed balance with equilibrium Bernoulli(q). The actual p evolves by ṗ=κ(q−p). Total duration is T and endpoint occupations a,b are fixed strictly inside the actuator range and in (0,1). Externally specified endpoint levels may be imposed by instantaneous quenches with no extra protocol cost beyond p dE1; such quenches change neither occupation nor heat. No individual trajectory feedback is used.

Production of entropy, measured in nats, is exactly

    Σ = ∫₀ᵀ ṗ[ℓ(q)−ℓ(p)] dt ≥ 0.

The sign follows from monotonicity of ℓ. Let S(p)=−p log p−(1−p) log(1−p), U=pE1, and Q_in=∫E1 dp be heat absorbed **by the bit**. Then Σ=ΔS−βQ_in, and βW=βΔU−ΔS+Σ, where W=ΔU−Q_in is work **on the bit**, including boundary quenches. Minimizing Σ at fixed boundary occupations and energies therefore minimizes work and heat delivered to the bath. For reset from p=1/2 to p=ε>0 with degenerate levels at both physical boundaries, βW=ln 2−S(ε)+Σ. The endpoint bit error is ε, not Σ. With unrestricted finite levels reset is feasible only for κT>ln[(1/2)/ε] because ṗ>−κp; exact zero error is unreachable in finite time. Positive q_lo further limits accuracy and changes the reachability time. The expansion below assumes fixed interior endpoints, not an error ε taken to zero with T.

The model and unclipped first integral appear in [Esposito, Kawai, Lindenberg and Van den Broeck, equations 1–3 and 13–18](https://arxiv.org/pdf/0909.3618). [Diana, Bagci and Esposito](https://arxiv.org/abs/1211.5340) apply the model to imperfect finite-time erasure; [Sivak and Crooks](https://arxiv.org/abs/1201.4166) derive the linear-response friction metric. We use them as precedents, not novelty claims. Our purpose is a globally certified clock objective, an explicit rate cap and a directional check against extrapolating the metric.

## Exact scalar control, including a finite actuator ceiling

Take a<b (otherwise reflect p→1−p, q→1−q), and let v=q−p=ṗ/κ>0 on an increasing path. Holding q=p costs zero if a=b. Let A=1/v, the dimensionless time per unit population change. The functionals for an increasing path are

    κT = ∫ from a to b of A dp,
    Σ  = ∫ from a to b of [ℓ(p+1/A)−ℓ(p)] dp.

At fixed p, minimize the second integrand plus ηA, with η>0. Its derivative in A is η−1/Z, where Z=A²(p+1/A)(1−p−1/A)=p(1−p)A²+(1−2p)A−1. On A>1/(1−p), Z>0 and dZ/dA>0 (already 1 at the left endpoint). Thus the minimand is strictly convex and its optimizer is the positive stationary velocity clipped at the cap:

    v_η(p) = min{ q_hi−p, [η(1−2p)+√(η²+4ηp(1−p))]/[2(1+η)] }.

Before clipping, v²=η(p+v)(1−p−v); with q_hi=1 this root is strictly below 1−p at finite η. The trajectory stays strictly inside the actuator boundaries for finite T, by comparison with extreme constant controls. The minimum-time bound is T_min=κ⁻¹ln[(q_hi−a)/(q_hi−b)] by the same comparison. It is attained by the constant cap when q_hi<1, but unattainable with q_hi=1 open. For each T>T_min, choose η by ∫ dp/v_η=κT and invert accumulated time to realize the path. The time integral decreases continuously from infinity to κT_min, strictly while some open unsaturated interval persists. For a finite q_hi, all points saturate once η≥(q_hi−a)²/[q_hi(1−q_hi)]; use the saturated path at T=T_min.

**Global certificate including backtracking.** Set H_η(p)=ℓ(p+v_η)−ℓ(p)+η/v_η>0. The fixed-p minimization gives

    ṗ[ℓ(q)−ℓ(p)] + κη ≥ ṗ H_η(p)

for every admissible positive velocity. The inequality also holds strictly when ṗ≤0, since the left is strictly positive and the right nonpositive. Integrating the derivative of a primitive of the continuous H_η on the compact subset visited by the path yields Σ+κηT≥∫ from a to b of H_η(p) dp. Our candidate attains equality; strict pointwise minimization forces its monotone velocity almost everywhere for every optimizer at the given duration. This argument allows arbitrary measurable control and nonmonotone paths, not just smooth stationary trajectories. It also supports the optimum at duration T against every T' with slope −κη, giving a strictly decreasing, strictly convex dissipation objective on the open feasible duration interval. A distinct-endpoint task with a hard deadline uses the full allotted duration. If intermediate errors or states freely propagate across physical operations, this **single-step** theorem does not imply separation into per-gate costs.

## Slow speed, Fisher geometry and the next correction

Put f(p)=1/[p(1−p)]. The instantaneous identity is

    ṗ[ℓ(q)−ℓ(p)] = (ṗ²/κ) ∫ from 0 to 1 of f(p+s ṗ/κ) ds.

The small-lag quadratic term has metric f/κ: Bernoulli Fisher information divided by relaxation rate. In equilibrium coordinate q the score of Bernoulli(q) has variance f(q), and its fixed-q correlation decays as exp(−κt) because the only nonzero generator eigenvalue is −κ. The integrated variance gives the same friction. The coefficient is dynamic: detailed balance fixes a rate ratio, not the common scale κ. The leading quadratic action is minimized by constant Fisher speed and is L²/(κT), where L=|∫ from a to b of √f(p) dp|=2|arcsin√b−arcsin√a|. In energy units the leading coefficient of an independently calibrated transfer is α=k_B Θ L²/κ. That coefficient says nothing by itself about slot holding power or the physical reliability of a gate.

The exact optimum has a direction-dependent second term. For fixed interior a<b put j=p(1−p), z=1−2p and h=√η; the interval is unclipped for all sufficiently small h. Uniform Taylor expansion gives

    v = h√j + h²z/2 + O(h³),
    1/v = 1/(h√j) − z/(2j) + O(h),
    ℓ(p+v)−ℓ(p) = h/√j + O(h³).

In the last line the order-h² terms cancel because ℓ'=1/j and ℓ''=−z/j². Therefore κT=L/h−B/2+O(h) and Σ=Lh+O(h³), with B=log[b(1−b)/(a(1−a))] obtained by integrating z/j. Invert h=L/(κT+B/2)+O((κT)⁻³), which gives

    Σ_*(T) = L²/(κT) − L² B/(2κ²T²) + O((κT)⁻³).

Reflection gives the same expression for a>b with a still the initial and b the final probability. The sign of B reverses under swapping endpoints. This is the leading term of an exact control problem, not a universal equality for finite-time dissipated work or heat.

## Exact finite counterexample on the same device and time

Choose κ=T=1 and allowed actuator [1/32,1/2] in both directions. From a=1/8 to b=1/4 the admissible trial p(t)=1/8+t/8 and q(t)=p(t)+1/8 gives

    Σ_trial = 2S(1/4)−S(1/8)−S(3/8) < 0.086337,
    L² > 0.105163.

These are directed rational enclosures, so even this explicit path strictly **undershoots** the Fisher rate. The reversed transfer with the same duration is feasible since its minimum time is ln(7/3)<1 (e>1+1+1/2). The global reverse optimum is monotone with q<p≤1/4, and f(p+s(q−p))>f(p) for s>0 because f strictly decreases on (0,1/2). Thus entropy exceeds its quadratic action, which is at least L²/(κT) by Cauchy–Schwarz applied to |ṗ|√f(p). In opposite directions the same Fisher length produces the same number, while the exact optima lie on opposite sides of it. This does not violate the second law or refute bounds using different metrics. A genuine universal bound in this control family follows from f≥4 and Cauchy–Schwarz: Σ≥4(b−a)²/(κT) for all admissible paths. This deliberately weaker expression cannot be replaced by the squared static Fisher length in general.

## Reproduction and proof scope

Run `bash reproduce.sh` with Python 3, Lean 4.36.0, `leanchecker`, and compiled mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in LEAN_PATH. The two finite intervals use exact rational log-series tail bounds and directed integer square-root/monotone Riemann bounds. Independent Decimal quadratures diagnose the second coefficient in both directions and partial/full clipping; they are not the proof or measurements. Lean checks the rate and first-law algebra, positivity/comparison of the time-density derivative, the stationary quadratic and radicand, the global-price inequality at positive and nonpositive velocities, Fisher monotonicity and f≥4, and local Taylor-coefficient cancellation. The ODE realization, integrated certificate, thermodynamic assumptions and uniform asymptotic expansion are written proofs, not end-to-end code for a physical model. The rate/actuator model is an explicit example; no priority or universal hardware claim is made.
