# A timestamp-design problem after phase alignment

## Model and observation boundary

Let (u ∈ [-L,L]) be a local **phase coordinate in turns**. Reference alignment has already identified a common phase origin, direction, and whole-cycle lift. In particular (u=0) identifies an event, not its SI timestamp. Different devices may have different visible monotone index maps (u=ψ_i(n)); these maps need not be calibrated to seconds. We condition on correct assignment to the same coherent phase reference, with no unresolved LO phase, time-dependent path phase, wrap, or clock association. If an external phase bridge is used to establish this assignment, it is assumed to say which events share a phase coordinate, not to supply an SI rate or epoch. A stream with unresolved turns is a different problem.

Let (T(u)) be actual time in seconds. We assume (T) is (C^{1,1}) with speed (v=T') and

    0<s_- ≤ v(u) ≤ s_+,     |v(u)-v(w)| ≤ K|u-w|.

Speeds (v) are **seconds per turn**, not Hz. Here (K) has units seconds per turn squared; if the underlying strictly positive physical Hz is known independently to satisfy (|df/dt| ≤ B) and (f ≥ f_{min}>0), the smooth change of coordinates gives (|T''|=|f'|/f^3 ≤ B/f_{min}^3) where the derivatives exist. This is one possible source of a certified (K), not something inferred from the old recording.

Each optional reference action stamps a selectable phase event (u) with (Y(u)) in SI seconds satisfying (|Y(u)-T(u)| ≤ η). Different choices can be made from previous receipts. “Independent reference” means the receipt binds the phase event to another physical SI timebase, rather than being generated from the uncalibrated receiver's index. The allowed errors are deterministic and bounded individually, may be correlated with one another or constant, and have no zero-mean or repetition assumptions. A continuous set of eligible phase events inside ([-L,L]) is assumed. No prior stamp, externally certified absolute epoch, or SI-rate value accompanies the old samples, apart from the stated class parameters. All risks are worst-case absolute errors. A randomized rule with pathwise guarantees has no advantage over fixing a seed for the lower bounds; no average-risk result for randomized rules is asserted.

**Why arbitrarily large old storage does not help.** For any allowed increasing (T), realize the signal by (S_T(t)=e^{2π i T^{-1}(t)}) and let device (i) actually sample it at (T(ψ_i(n))). Then its full indexed complex record is (e^{2π i ψ_i(n)}) for *every* (T), including the same exact unwrapped index phases if those are carried. Every function of those records, including arbitrary computations or caches, is thus the same. A known calibrated sampling rate, shared SI timestamps, known true tone, unknown per-device LO not removed, or a physical propagation model that rules out this common reparameterization would change the problem. The constructed worlds have simple common coherent signals with constant amplitude and do not model multipath, interference or any claim about measured real clocks. The physical frequency at (u) is (f(u)=1/v(u)); both (v(0)) and absolute timestamp (T(0)) can vary while retaining all indexed bytes.

## A. Exact finite-aperture minimax error

Suppose (K, η, L > 0) and put

    h_*=min(L, √(2η/K)),
   r_*=½Kh_*+η/h_*,     w=½(s_+-s_-),
    a=min(w,r_*).

Over arbitrary timestamp strategies, including access to an entire bounded-error function, the exact minimax absolute error of (v(0)) is (a), and of (f(0)) it is

    R_f=a/[s_-(s_-+2a)].

Two fixed receipts at (u = ±h_*) attain both of these bounds.

**Achievability.** The Lipschitz speed and the fundamental theorem of calculus imply

    |T(u)-T(0)-v(0)u| ≤ K u²/2

for either sign of (u). The secant (c=[Y(h)-Y(-h)]/(2h)) therefore obeys (|c-v(0)| ≤ r(h)=Kh/2+η/h). Minimizing (r(h)) over (0<h ≤ L) gives (h_*). Use (A=max(s_-,c-r_*)), (B=min(s_+,c+r_*)). If the clipped interval ([A,B]) is empty the assumptions are incompatible with these two receipts; otherwise report the midpoint for speed, or **the midpoint of the reciprocal endpoints** ([1/B,1/A]) for Hz. The latter is not (1/c) or the reciprocal of the speed midpoint. Since (B-A ≤ 2a) and (A ≥ s_->0), the half-gap is at most a/[s_-(s_-+2a)]. These per-transcript bounds only use the pair; they do not claim every feasible value after extra receipts lies in an exact posterior interval.

**Matching lower bound, with an identical full oracle.** Define (P(u)=∫₀ᵘ (r_*-K|x|)_+ dx). It obeys (|P| ≤ η) throughout the aperture: (r_* ≥ Kh_*), the integral to (h_*) equals (r_*h_*−Kh_*²/2=η), and either (h_*=L) or the triangular derivative is already zero thereafter. Also (P'(0)=r_*), (0 ≤ P' ≤ r_*), and (P') is (K)-Lipschitz. With the **same** report (Y(u)=c_0+(s_-+a)u) at every possible (u), the two clocks

    T_±(u) = Y(u) ± (a/r_*)P(u)

are both certified. Their derivatives stay in ([s_-, s_-+2a] ⊆ [s_-,s_+]) throughout and satisfy the Lipschitz bound. They attain those two speed endpoints at (u=0), so the half-gaps of both speed and Hz match the uppers on one common transcript. The lower bound holds even for an adaptive strategy, since each receipt refers to the same query path with the same bounded-error report in both worlds. It does not secretly spend multiple unrelated calibration error budgets for repeated measurements. If (w ≤ r_*), simply using the midpoint of the appropriate prior interval (speed or reciprocal frequency) already attains the same guarantee. If w > r_*, two receipts are also necessary for the frequency target: for a single queried u, affine clocks with slopes s_- and s_+ can both have exactly the reported timestamp at that u by translating their epochs. They retain the full prior Hz half-gap. This uses the absence of an independent prior epoch.

## B. Why simultaneous optimal Hz and absolute time can cost a third receipt

If no other independent absolute epoch is known, the optimal absolute error of (T(0)) is (η): reporting (Y(0)) attains it, and the clocks (T_± = Y ± η) are indistinguishable even with all possible receipts. Here (Y) can be any affine clock with allowed slope; the unknown shift, not an assumption about independence or time-of-flight, causes this floor.

Assume (w>r_*). Nobody with at most two possibly adaptive legal stamps can attain **both** exact minimax targets ((η,R_f)) uniformly; three fixed stamps (0,±h_*) suffice.

**Fixed two-point comparison if one anchor is 0.** At (0) and (h ≠ 0), one-sided finite difference estimates speed to

    q(|h|)=K|h|/2+2η/|h|.

Using the same interval clipping gives radius (min(w,q)) in speed and its stated reciprocal version in Hz. These are sharp. For (h>0), set (q=q(h)) and

    P_h(u)=-η+∫₀ᵘ [q − K clip_[0,h](x)] dx .

It has (P_h(0)=-η), (P_h(h)=+η), (P_h'(0)=q), (|P'_h| ≤ q) since (Kh ≤ 2q), and its derivative is (K)-Lipschitz. With (d=min(w,q)), the clocks (Y ± (d/q)P_h) where (Y(u)=(s_-+d)u) retain both reports, obey the full speed and drift bounds, and attain (s_-,s_-+2d) at the target. For a negative anchor use (-P_{|h|}(-u)), which has the same derivative at zero. Optimizing over one-sided placements gives (h_1=min(L,2√(η/K))), (q_*=Kh_1/2+2η/h_1). In particular (q_*>r_*) since (q(h) ≥ r_*+η/L) for every legal (h). The unconstrained one-sided value is (2√(Kη)) only if (L ≥ 2√(η/K)). For (√(2η/K) ≤ L<2√(η/K)) the symmetric optimum is attained but (q_*=KL/2+2η/L).

**One common affine history for an adaptive lower bound.** Choose (r_*<d ≤ min(w,q_*)) and fix the inputs and the complete affine history reporter (Y(u)=(s_-+d)u). This fixes the query path, even if the second location is chosen from the first receipt.

- If the path includes 0 and another location (h), the preceding scaled (P_h) with this very (d) respects the two fixed-on-this-path receipts and gives a strictly larger Hz radius than (R_f). If 0 is the only location used, take the affine perturbation (±du) instead.
- If 0 is absent, let (ρ>0) be so small that (2ρ) is below every queried (|u|) (vacuous if there are no reads) and (Kρ/2) is below the smallest speed slack of (s_-+d). Define (P_0(u)=∫₀ᵘ (Kρ/2-(K/2)|x|)_+ dx) and (J_ρ(u)=P_0(u+ρ)-P_0(u-ρ)). Then (J_ρ=0) for (|u| ≥ 2ρ), (J_ρ(0)=Kρ^2/2>0), and (|J'_ρ| ≤ Kρ/2) with (K)-Lipschitz derivative. Both clocks (Y ± (η+J_ρ)) again agree with the observed reports and lawfully remain in the speed and drift class. Their absolute times at zero differ by more than (2η). The unqueried receipts need not be affine in this case: one can extend a valid oracle for each world using that world's true timestamps outside the queried set. Same inputs along the established adaptive path guarantee that this freedom does not affect the policy.

The exclusion of two queries does not rely on using a different initial transcript for different branches. The lower targets are for this **pair of exact worst-case tolerances**. They do not mean two anchors cannot meet a slightly looser application budget, or that every selection of three optimal locations is unique. If (w ≤ r_*), one direct stamp and prior-only Hz estimate attain both targets. If (η>0) and the epoch is truly unknown, zero stamps cannot estimate absolute (T(0)) uniformly.

## Edge regimes and experiment implications

- (K=0,η>0,L>0): the clocks are affine. The two endpoints attain the same clipped radius with (r_*=η/L). The lower witnesses are affine perturbations (±au); the endpoint average also attains the optimal time error (η). The compact perturbation behind the three-anchor conclusion does not apply.
- (η=0,K>0,L>0): the full oracle recovers the derivative exactly; arbitrarily close symmetric measurements approach its zero error infimum. If (s_-<s_+), a fixed finite strategy cannot guarantee exactly zero derivative error: follow an interior affine history, then add an arbitrarily tiny signed (C^{1,1}) perturbation (u(1-(u/ρ)^2)^2) for (|u| ≤ ρ), zero outside, rescaled to respect speed/drift. It vanishes at 0 and all finite nonzero queried points for small enough (ρ), while its derivative at zero changes. Exact (T(0)) itself is available from the center.
- (K=η=0,L>0): two distinct exact timestamps determine the otherwise unknown affine map; center alone need not determine slope. (L=0) has no slope observation, only the prior and a direct timestamp if available. A known singleton speed range makes the frequency trivial in all cases.
- Example (not measured): (K=0.02 ms/turn^2,η=0.01 ms), (L=1) turn, (s_-=1 ms/turn), and (s_+ ≥ 1.04 ms/turn). Stamp one turn on either side. The optimal speed error is (0.02 ms/turn); the exact worst-case Hz error is (250/13 ≈ 19.23) Hz (the common-history extreme frequencies are (1000) and (12500/13) Hz). Center plus one endpoint gives (q_*=0.03 ms/turn) before clipping and cannot attain both original guarantees if the speed prior is strictly wider than (0.04 ms/turn). With (L ≥ √2), the best center-plus-flank spacing is (√2) turns, not one turn.
- **What to collect next:** if the goal is local physical frequency, choose two certified timestamp marks around the phase event, with a declared aperture and independently verified drift and trigger-error envelopes. Verify whether the timestamp interface permits these phase marks, whether events are mapped to the same reference across devices and whether any dropped wraps make the lift wrong. If the user also needs the event's absolute SI epoch at its best available error and the prior does not saturate Hz, collect the center mark too. Phase wrapping, jitter that is stochastic with an independence guarantee, discrete feasible trigger times, systematic reference mis-association, and from-sample wrap recovery are not covered by this theorem.
