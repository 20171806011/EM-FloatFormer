# Fisher geometry does not identify a physical scheduling frontier

**Matched stationary distributions, Fisher metric, all stationary KL divergences, and the entire generator spectrum do not identify time or dissipation.** In a reversible four-state control model the two devices below have exactly those same data (and the same equilibrium total jump activity at a designated reference), yet their exact earliest deadlines differ by an arbitrary factor. At a common feasible deadline their minimum entropy productions can differ by an arbitrary factor too. This excludes reconstructing the joint time–capacity–energy–erasure frontier from the stated logical or information-geometric data alone. It is not a claim of new stochastic thermodynamics, nor a model of actual hardware.

## Matched devices with different logical kinetics

Use two independent classical bits X,Y. X is the labelled task coordinate. Y starts fair, remains fair and is unobserved by the controller. At any control p∈[1/8,7/8], X rates are 0→1 at κp and 1→0 at κ(1−p); Y flips in both directions at rate μ/2. Control paths p(t) are measurable deterministic schedules; no observation feedback, additional controls or charging external control power. Device A has (κ,μ)=(a,b), B has (b,a) for arbitrary a>b>0.

* Local detailed balance holds at π_p=Bern(p)⊗Bern(1/2), explicitly (1−p)κp=pκ(1−p). Every π_p and every pairwise equilibrium relative entropy coincide across devices. Fisher information along p is I(p)=1/[p(1−p)].
* The full relaxation spectra agree at **each p**. The four independent eigenfunctions are 1, X−p, Y−1/2, (X−p)(Y−1/2); the eigenvalues are respectively 0, −κ, −μ, −(κ+μ). At p=1/2 the mean total jump rate is also the same, (a+b)/2. We do not claim that mean activity is equal away from that reference.
* At fixed p and dimensionless elapsed time u, the exact logical transition on X has q→p+(q−p)e^(−u), where q=P(X=1). Each device realizes the same stochastic channel on **all** X input laws by using time u/κ; the unobserved fair Y remains fair. In fact the whole admissible protocol set on X maps under the time change s=κt. This is not a uniform rescaling of the physical device: the full spectra are identical, and the slow/fast mode tied to the labelled logical task is what changes. If the *labelled generator* or a finite-time calibrated channel is given, it is not among the matched inputs.

## Exact minimum latency and finite dissipation separation

Driving q from 1/4 to 3/4, the master equation is qdot=κ(p−q). Therefore q(t)≤7/8−(5/8)e^(−κt), with equality for constant p=7/8 by the integrating-factor formula. Exactly

    D_min = ln(5)/κ.

At that threshold constant maximal control reaches the target; for any larger deadline one can finish early and hold p=q=3/4 at no contribution to entropy production (or choose a longer continuous route). Thus there are common deadlines at which only device A can solve the very same task.

In units of k_B for entropy, the edge flux expression for entropy production is

    Σ = ∫ qdot(t) [ logit(p(t))−logit(q(t)) ] dt,
    logit(z)=ln(z/(1−z)).

This is the forward-minus-backward flux κ(p−q) times the logarithm of their ratio; the fair ancillary bit contributes zero. It is entropy production, not heat released by itself and not wall-plug/installed bank energy. For fixed isothermal bath temperature the corresponding dissipation k_BTΣ scales identically. Piecewise changes of the control itself are not assigned separate costs here. Multiplying bounds by common bath temperature does not identify device economics.

Both p and q stay in [1/8,7/8]; q remains there by the integrating-factor solution. The logit derivative is in [4,64/7] throughout this interval. For either sign of p−q the mean-value bound gives an instantaneous entropy production between (4/κ)qdot² and (64/(7κ))qdot². Cauchy–Schwarz and total displacement 1/2 give the lower bound 1/(κD), even for nonmonotone paths and with early completion. The linear path q(t)=1/4+t/(2D), with p=q+1/(2κD), is admissible when κD≥4 and gives the upper bound 16/(7κD). Writing Σ* for the infimum,

    1/(κD) ≤ Σ*_κ(D) ≤ 16/(7κD)                      if κD≥4,
    Σ*_b(D) / Σ*_a(D) ≥ (7/16)(a/b)                  at any common D≥4/b.

At a=100,b=1,D=4, the slow device has lower bound 1/4, the fast device has upper bound 1/175: factor ≥175/4=43.75. Taking a/b arbitrarily large gives unbounded nonidentifiability across matched pairs. Each individual pair does have a known spectrum; we are not asserting arbitrary variation while keeping one fixed spectrum across all ratios.

## What the metric determines, once kinetics are supplied

Within this two-rate-product model, one extra **labelled** kinetic scalar, κ (e.g. the relaxation rate of X−p at any interior p), determines its timing and dissipative variational problem. All protocols transform by s=κt, so Σ*_κ(D)=Σ*_1(κD). The dimensionless equilibrium score is S_p=(X−p)/[p(1−p)], and is an eigenfunction of the generator with eigenvalue −κ. Its autocorrelation is I(p)e^(−κt), so the integrated equilibrium force autocorrelation, the dimensionless friction for this controlled law, is ζ(p)=I(p)/κ. This is the kinetic autocorrelation construction used in linear-response thermodynamic metrics; it is not an extra component of the static Fisher matrix. Supplying independently identified ζ(p) anywhere in this restricted family also supplies κ.

Here the slow-driving coefficient is sharp in the exact finite-drive model, not an assumption of linear response:

    lim_{D→∞} κD Σ*_κ(D) = (∫[1/4,3/4] sqrt(I(q)) dq)^2 = π²/9.

To see this, use kinetic time s=κt, horizon U=κD, velocity v=dq/ds=p−q. The action is ∫ v² g(q,p) ds with g=∫_0^1 I(q+z(p−q)) dz. All admissible q,p lie in the same compact interior interval, on which I is Lipschitz and positive. For the upper bound choose q to advance at constant Fisher arclength rate, so v=(L/U)/sqrt(I(q)), where L=∫ sqrt(I). Then p=q+v stays in the admitted interval for large U, g/I(q)→1 uniformly, and U times the action tends to L². For the lower bound take approximate minimizers to within U^−2; their kinetic-time ∫v² ds is O(1/U) from the finite upper bound and g≥4. For fixed δ>0 the absolute Fisher arclength spent where |v|>δ is O(1/(δU)), using |v|≤v²/δ there and the uniform bound on sqrt(I). On the good set g≥(1−Cδ)I(q) for a model constant C, and that set carries absolute Fisher arclength at least L−O(1/(δU)) by the endpoint identity for signed arclength. Cauchy–Schwarz on the good set, whose duration is at most U, then bounds U times the action below by (1−Cδ)(L−O(1/(δU)))² for sufficiently small fixed δ. Let U→∞, then δ→0. Evaluation gives L=2[arcsin sqrt(q)] = π/3. Thus the Fisher arclength is indeed shared; the inverse-rate factor in physical time is not.

No assertion is made that a single scalar or even a friction tensor suffices for arbitrary networks, hard deadlines, changing controls, high-speed fault modes, or computer architectures. For interpreting the latency/capacity/energy results in the [reversible scheduling project](https://github.com/20171806011/EM-FloatFormer/tree/0b12a86b7867ed6351863ecad3fa86b0c4929a23), at minimum the model must specify which labelled modes are driven, an admissible kinetic/control law, and a separate live-state and resource accounting rule. In a specified finite Markov control model the generator family plus admissible controls determines the modeled path law and flux cost; a spectrum or static distinguishability does not tell which rates are usable.

## Erasure and scratch are separate missing inputs

At a required hidden checkpoint, let X be fair and a one-bit scratch R be fair. In scheme C, R=X; in scheme I, R is independent of X. Both expose the same exact input-to-output identity channel on X (and the same scratch marginal), and require clean R=0 before handing the result back. Conditional on unchanged retained X, the two prior joint distributions lose respectively 0 and ln2 nats in the prescribed reset. C can clear R by controlled XOR with X, which is a reversible permutation of the four-state space; I cannot clear arbitrary R reversibly while returning unchanged X and holding all outside state fixed. That valid no-hiding assertion is just injectivity at the specified reset: for each X, two allowed states would map to one.

This compares the compulsory reset in these two *different admissible implementation histories*, not the optimal cost of unconstrained identity. It assumes no other surviving side information; retaining it can change the conditional entropy and peak storage. The independent scheme's local entropy decrease can be associated with the ideal degenerate isothermal Landauer reset under its proper assumptions, not with a heat lower bound on the whole preceding create–clear cycle. Without a prescribed checkpoint or compiler/gate library the endpoint identity also admits doing nothing; peak memory and erasure are not properties of the external endpoint channel alone.

## Primary sources and replay

[Network theory of master equations (Schnakenberg, 1976)](https://journals.aps.org/rmp/abstract/10.1103/RevModPhys.48.571) gives the stochastic edge entropy-production framework. [Thermodynamic Metrics and Optimal Paths (Sivak and Crooks, 2012)](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.108.190602) relates time-integrated equilibrium force correlations to linear-response friction. [Speed Limit for Classical Stochastic Processes (Shiraishi, Funo and Saito, 2018)](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.121.070601) includes dynamical activity in finite-time speed limits. [Landauer's original finite logical-irreversibility analysis (1961)](https://doi.org/10.1147/rd.53.0183) motivates the separately scoped reset example; no novelty claim is made for simple rate amplitude or the distinction between Fisher and friction.

Run `bash reproduce.sh` with Python 3.10+, Lean 4.36.0, `leanchecker` and built mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; configure PATH and LEAN_PATH. The 196 paired exact rational CPU instances additionally check eigenbasis independence, stationarity, detailed balance, spectrum, score variance, and equal reference activity. CPU also rechecks the exact time-envelope inequalities on 101 rational inputs and the scratch supports. The 16 named kernel declarations cover the generator/eigenfunctions, Fisher/score-algebra identity, derivative and bounds for logit, exact exponential threshold algebra, admissibility and entropy factors, and controlled-XOR copy removal. Generator eigenbasis over symbolic p, ODE comparison, continuum controls and integral optimization (including the asymptotic theorem), and conditional entropy interpretation are written proofs, not an end-to-end Lean development or physical measurements. All reported performance bands follow from these analytic bounds and the exact rational fixtures; no simulation was used as a certificate.
