# A prospective transport gate for the one-optional-pulse resource theorem

## 1. Pinned result, experiment, and claim

This is a test design tied to §§3–4 of the positive causal realization result, not a new model substituted for its resource frontier. Source pin: EM-FloatFormer commit `2d6c65604adfb237bd515655afb01125621112b6`. The root's readback verified its Git bytes against the local frozen release. The source `PROOF.md` SHA-256 is `5361980e9f987103dd7b06b7b8f52326307a90582637428f3a1b4ad7e0d9b658` and original release manifest SHA-256 is `7cdc0fbc7a1979fae60916e1576e89b21b2d61ef5e6382265390b16e29e7604f`. We do not change that result or claim novelty priority.

Use the **observable** coordinate \(x=d(p)\), the probability of a strictly noisy terminal binary diagnostic given the full causal history. In the pinned nominal plant, \(p_0=1/2\), the hidden pulse update has \(\lambda^\star=1/8,L=1/4,U=3/4\), and \(d(p)=1/4+p/2\). Hence the observable reset value is \(\mu^\star=1/2\) and the endpoints are \(v_0^\star=3/8,v_1^\star=5/8\). The field protocol never observes the hidden bit \(p\) or the true conditional probability \(x\). Absolute forecasting is of **this** terminal diagnostic after whichever allowed action was actually taken.

**Transportable plant class.** The independent reset prepares the same initial hidden-law probability \(\mu\) in observable coordinates. Each old pulse emits a visibly paired fair flag independent of the hidden bit and other flags; given that flag its observable map is
\[
 T_e(x)=\lambda x+(1-\lambda)v_e,\qquad e\in\{0,1\}.
\]
Within a fixed burst the old slots share these unknown parameters, independent of whether earlier slots were pulsed or skipped. A physical skip is an identity; the same terminal diagnostic channel, with conditionally Bernoulli response \(Y\), is used in all calibration arms and deployment. At the one optional slot at a known public clock we additionally allow *unknown flag-dependent affine drift* \(G_e(x)=u_e x+w_e\). Both flags are again fair/independent; \(G_e\) depends on the old actual history only via \(x\). It need **not** equal the homogeneous old \(T_e\). This affine restriction is justified by a single positive binary hidden state, a fixed affine diagnostic channel of positive gain, and time-/action-specific binary state transitions given each independently emitted flag. It is substantive: without it, see §7. The common characterization covers the original plant and the described physical proxy. Require strictly positive diagnostic and pulse-transition probabilities, \(0<\lambda_-\le\lambda\le\lambda_+<1/2\), \(v_0<v_1\), \(\mu\in I=[v_0,v_1]\), \(|u_e|\le1\), and one nonzero separation condition \(A=(1-\lambda)(v_1-v_0)/2\ge a_0>0\). Choose these a priori with room around the nominal plant. One can further fix margins keeping probabilities away from 0 and 1; this does not require hidden-state access. The parameters do not drift unobserved between heldout calibration and deployment.

**Deployment interface.** There are \(t\ge\max(2,m)\) old pulse slots, all pulsed at deployment, one optional pulse/skip slot, one seal, then the forecasting query. The controller sees the shared public clock, at most one late flag, and its live label; the compressed final decoder sees neither old flags, final flag, nor an external action tag. As in the source, phase-charged memory counts possible settled live labels; transient combinational code, clock, and reading the current response into an atomic transition follow the same convention. Final diagnostic realization is invisible until after the forecast, and is only scored or recorded by the auditor. Calibration is performed on **independent new resets**, using intervention assignment, not replay, cloning, or paired counterfactual measurements of one hidden state.

## 2. Exactly eight observable moments, at most two calibration pulses per reset

Preregister four independent arms, each with \(n\) complete reset groups reaching the **same** final clock. Calibration may force the old slots to skip without changing state, so all extra slots still cost elapsed latency. There is no mid-trajectory diagnostic. Each reset gets just one terminal outcome \(Y\in\{0,1\}\). All but the declared old pulses below are skips, and no switch is made using outcomes. An observed old flag gets sign \(S=2e-1\).

| arm | old operations | operation in actual optional slot | recorded moments |
|---|---|---|---|
| zero | all skip | force skip | \(\mu=E[Y]\) |
| one | pulse only final old slot | force skip | \(M=E[Y]\), \(A=E[SY]\) |
| two | pulse final two old slots | force skip | \(B=E[S_{\text{penultimate}}Y]\) |
| optional | pulse only final old slot | force pulse | \(P_e=E[2{\bf1}_{E=e}Y]\), \(Z_e=E[2{\bf1}_{E=e}SY]\) for each optional flag \(e\) |

Eight means, one diagnostic per reset, at most two total pulses even in the optional arm. In the deterministic schedule above a complete four-arm block costs four resets, five pulses, four terminal diagnostics, and four passages through the fixed \(t+1\)-slot window (plus the diagnostic and reset latencies). A forced skip is an intervention record, not a fictitious flag. The group data contract binds reset ID, arm and fixed clock, actual old flag(s), optional flag/null, and the terminal bit from **that same reset**. In the optional cohort the instrumentation serving the decoder never has future access to the auditor's stored rows. Missing, repeated or misaligned raw rows trigger the predeclared refusal rather than selective deletion or replacement. Ensure that all arm and group budgets count failed attempts according to the physical protocol; the theorem assumes the reported \(n\) are independently obtained under the declared law.

The formulas are exact:
\[
 \lambda=B/A;\quad
 v_e=\frac{M+(2e-1)A-\lambda\mu}{1-\lambda};\quad
 u_e=Z_e/A;\quad w_e=P_e-u_e M .
\]
To see this, with one old pulse the conditional \(Y\) means are \(M\pm A\). A second independent old flag leaves the signed dependence on the **first** flag multiplied by \(\lambda\), even after marginalizing the second. The same signed old moment given the actual optional flag \(e\) becomes \(u_e A\); conditional mean becomes \(u_e M+w_e\). The factor two in the unconditioned optional recordings is the known fair-flag design, not division by a potentially tiny or empirically cherry-picked cell. Conditioning on an observed flag is not forcing its outcome. In particular a single post-pulse arm without the paired earlier sign can see \(u_e M+w_e\) but not its decomposition. Two distinct earlier diagnostic anchors \(M-A,M+A\), linked to the same final optional flag and endpoint outcome, give full affine identification. No \(p\), counterfactual future bit, or full \(2^m\) list of conditional means is a measurement.

## 3. Uniform audit transports the exact cut, not merely the candidate's average score

Let \(D=v_1-v_0\), \(c=(v_0+v_1)/2\), and \(D^\star,c^\star\) the nominal values. For each suffix \(s\) of length \(m\), the pre-frozen terminal report is \(z_s=T_s^\star(c^\star)\), with the same composition order and de Bruijn cut code as in the pinned result. These are immutable targets; no heldout cases are used to change numerical reports, codebook, \(\epsilon\), query or choice of cut. An explicit table is not needed for the certificate: a label can be assigned its binary suffix code and a fixed arithmetic decoder. The report can be computed without a running Bayesian variable and does not reduce the counted number of labels.

Set
\[
 R_{\rm cyl}=\tfrac12D\lambda^m,\qquad
 G_{\rm cyl}=D(1-2\lambda)\lambda^{m-1},\qquad
 \eta_o=\max_{e\in\{0,1\},\,x\in\{v_0,v_1\}}|G_e(x)-T_e(x)| ,
\]
\[
 H=\max_e|v_e-v_e^\star| +
        \frac{D^\star|\lambda-\lambda^\star|}{1-\lambda}.
\]
The first is the radius of a true suffix cylinder, the second the minimum separation of any two distinct ideal suffix cylinders, the third the largest optional-message drift over the **whole** old invariant interval (an affine difference maximizes its absolute value at endpoints), and the fourth bounds all true-to-frozen suffix centers. Indeed, along the nominal and true recurrences,
\[
 |T_e(x)-T_e^\star(y)|
 \le \lambda |x-y|+(1-\lambda)\max_e|v_e-v_e^\star|
          +|\lambda-\lambda^\star|D^\star\quad (y\in I^\star).
\]
Induction/finite geometric summation yields \(|T_s(c)-z_s|\le H\) without enumerating words. This formula exactly charges a uniform translation once, not once per step.

**Deployment gate:**
\[
 \boxed{R_{\rm cyl}+H+\eta_o\le\epsilon,\qquad
                  G_{\rm cyl}-2\eta_o>2\epsilon.}
\]
The center of every pre-frozen skip report covers its cylinder; for a pulse report first simulate \(T_e\) and the conceptual new suffix, then charge the real offset at most \(\eta_o\). Thus the first inequality ensures hard, all-history feasibility for the **same** prescribed cut controller. The second inequality implies two different final suffixes cannot use the same label, even if one arrived via skip and one via pulse. Strictly overlapping flag support lets one graft the same response onto two old histories that shared a pulse label; different tails then require different final suffixes. A skip label holds at most one old suffix. Therefore the directed cut argument in the pinned proof holds unchanged: pulse-label tails can be saturated without increasing either label count, and if \(C\) is the unpulsed tail set, the requirements are \(K_0\ge2^{m-1}+|C|\), \(K_1\ge2^m-|\partial^+(C,V\setminus C)|\). With shared cap the exact minimum is still \(\lceil 2^{m+1}/3\rceil\); both fixed arms still need \(2^m\) final labels. The upper side uses the prescribed state-update and decoder; the lower rules out **all** smaller-cap choices, not just a failed baseline, even if a competitor knows the true parameters. Strict positivity is used for support, not treated as a sample event. This proof concerns one optional opportunity only.

At the pinned \(m=4\) nominal point taking \(\epsilon=1/8192\) gives \(R_{\rm cyl}=1/32768\), \(G_{\rm cyl}=3/8192\), \(H=\eta_o=0\). The pinned publication chose the minimum guaranteed midpoint tolerance \(1/32768\); we deliberately choose a **different predeclared tolerance** within its strictly separated range to have a measurable positive margin. The combinatorial proof applies at both. This prospective check targets the same \(11\) vs \(16\) observable resource separation at the wider tolerance, not a claim of certifying the original boundary without slack.

## 4. Confidence set and group cost

Lock \(\alpha\), the model box, \(n\), tolerance, margins and the report table before heldout collection. Give each estimated observable mean an absolute radius \(\delta\). The longest per-reset range of any of the eight statistics is four (the signed optional quantity is in \([-2,2]\)); all are independent **across resets**, not necessarily within a group. Hoeffding and a simultaneous bound give a coverage event of probability at least \(1-\alpha\) whenever
\[
        n\ge 8\delta^{-2}\log(16/\alpha).
\]
Intersect the inverse image of these eight intervals with the predeclared plant class. Reject empty or undefined boxes; in particular never divide by an interval containing zero. Check the gate for every parameter in the box, e.g. by sound outward interval arithmetic. One can directly propagate the moment boxes through the displayed rational inverses, subject to the allowed \(\lambda,A\) bounds. A nonempty physical confidence set contains the true parameters on the coverage event. Approval then certifies both hard claims simultaneously at confidence \(1-\alpha\); it is not a claim of observationally proving the plant class itself.

For completeness with positive slack, candidates in the set differ by at most \(2\delta\) in each moment. From the quotients,
\[
 |\lambda-\lambda'|\le2(1+\lambda_+)\delta/a_0,\qquad
 |u_e-u_e'|\le4\delta/a_0.
\]
Subtracting the two one-pulse equations bounds \(|v_e-v_e'|\) by \([4\delta+2\lambda_+\delta+|\lambda-\lambda'|]/(1-\lambda_+)\). Subtracting the optional mean equations yields \(|w_e-w_e'|\le4\delta+|u_e-u_e'|\). The two gate functionals then change by at most \(C\delta\) under the fixed box with \(a_0>0,\lambda_+<1/2\), independently of \(m\); the only derivative factors involving \(m\) are bounded by a finite geometric derivative (e.g. \(m\lambda_+^{m-1}\le(1-\lambda_+)^{-2}\)). Compact compatible parameter sets can use these analytic envelopes rather than gridding all suffixes. Thus if the true gate has positive slack \(\gamma\) on both sides, choosing \(\delta\) a sufficiently small constant multiple of \(\gamma\) ensures acceptance with probability at least \(1-\alpha\) for exact checking or the corresponding interval enclosure. This is \(O(\gamma^{-2}\log(1/\alpha))\) **resets**, \(O(1)\) paid observations per reset, and \(O(t)\) elapsed slots per reset. The sample count is not constant as \(m\) increases; if absolute slack is proportional to \(\lambda^m\), it grows on the order of \(\lambda^{-2m}\log(1/\alpha)\) even under this economical protocol. Fixed cadence and total elapsed time must be budgeted separately. No real count or rate has been measured.

### Qualitative width versus an installed numerical decoder

A much coarser experiment can certify **existence of a suitable decoder** if \(G_e=T_e\) is guaranteed by the actuator design, rather than measured just approximately. Then \(\eta_o=0\), the geometry is translation-invariant, and one only needs \(F=D\lambda^m/2<\epsilon<Q=D(1-2\lambda)\lambda^{m-1}/2\). The one-/two-old signed moments \(A,B\), using the same legal records, identify \(\lambda=B/A\) and \(D=2A/(1-\lambda)\) without calibrating the absolute center. For \(\lambda\in[l,u]\subset(0,1/2)\) and \(D\ge d_0>0\) the differences in \(\log F,\log Q\) are bounded by
\[
 |\Delta D|/d_0+\left(m/l+2/(1-2u)\right)|\Delta\lambda|.
\]
Accordingly if the true predeclared **absolute** tolerance is separated from both edges by a fixed **relative** log margin \(\tau>0\), precision \(O(\tau/(m+1))\) in the well-conditioned moment pair suffices for this qualitative result. The same bounded-mean estimation gives an upper cost \(O((m+1)^2\tau^{-2}\log(1/\alpha))\) groups for fixed parameter bounds, not \(O(\lambda^{-2m})\). The existence certificate uses true centers in its mathematical construction and does not license releasing a correct numerical table. If tolerance itself were measured relative to the plant's width, which would change the task, even coarser endpoint checks could suffice. Unknown absolute optional drift is not gratis either: if a closeness premise cannot be guaranteed physically, \(\eta_o\) for the actual optional window must still be verified on the relevant absolute scale. We assert no matching qualitative-width lower bound.

## 5. Why that precision cost is necessary for this frozen decoder

There is a hard positive binary subfamily obtained by translating the diagnostic emission \(d_\theta(p)=d^\star(p)+\theta\) while leaving the hidden pulse, reset, fair flags and skip laws otherwise unchanged. This remains an allowed physical proxy for all sufficiently small translations, and maps \(x\) to \(x+\theta\) in both calibration and deployment. All observable cylinder separations and the cut lower bound are unchanged. The report table is **not** translated after seeing heldout data. At most one strictly positive Bernoulli diagnostic is allowed per independent reset.

Fix \(m\ge2\), let the nominal \(W=R_{\rm cyl}^\star\), and choose \(\epsilon>W\) strictly inside the gap. For \(0<\gamma<\epsilon-W\) also small enough that the lower-gate slack and positivity are ample, define
\[
       \theta_{\rm good}=\epsilon-W-\gamma,\qquad
       \theta_{\rm bad}=\epsilon-W+2\gamma .
\]
On the good side, the upper tube is at most \(\epsilon-\gamma\) and the lower gate is unchanged. On the bad side pick a physically reachable skip suffix of the selected cut, and prefix it with all-1 flags in the earlier \(t-m\) old slots. (For \(m\ge2\) the chosen cut includes at least one skip tail.) The true nominal skip residual is within \(D^\star(\lambda^\star)^t\) of the top of that cylinder; choose \(t\) with \(D^\star(\lambda^\star)^t\le\gamma\). It therefore misses the same frozen report by at least \(\epsilon+\gamma\) in the bad law. This creates a literal positive-margin contrast on the hosted controller. It is not a counterexample to the existence of a recalibrated decoder using the same memory.

All raw flags/actions before the one terminal outcome have identical laws in these two worlds. For any reset/arm selected using previous groups (or its own pre-outcome flags), the one diagnostic means differ by \(3\gamma\); if both are bounded in \([b,1-b]\), the group relative entropy is at most \(9\gamma^2/[b(1-b)]\), since the Bernoulli relative entropy is bounded by its chi-square divergence. Via the sequential chain rule this also bounds the per-reset information of any protocol within this physical visibility/diagnostic budget, including early stopping subject to a hard maximum \(N\). A test certifying good with probability \(\ge1-\alpha\) and refusing bad with probability \(\ge1-\alpha\) must have
\[
 N\ge \frac{b(1-b)}{9\gamma^2}
        (1-2\alpha)\log\frac{1-\alpha}{\alpha}\quad (0<\alpha\le1/4)
\]
by contracting to the binary acceptance event. This matches the upper order in the inverse absolute slack and confidence, for a fixed well-conditioned proxy class and a **pre-frozen numeric** controller. It is not a matching lower for purely qualitative “some controller exists” testing, and does not assume noisy calibration averages can certify a hard deterministic guarantee outside the model.

**Concrete pricing rather than a runway claim.** Take the fixture \(m=4,t=6,\epsilon=1/8192,\gamma=1/65536\) and \(\alpha=0.05\). Both translated plants stay inside diagnostic interval \([1/4,3/4]\). The lower bound above is strictly larger than \(201{,}326{,}592\) resets, even with optimal adaptive arm choices for this hard pair. To see the safe round number, use \(\log 19>5/2\) (for example \(e^{5/2}\le(32/27)^{16}<19\)) in the displayed information bound. The interval fixture passes about the *exact population* moment vector at radius \(2^{-21}\), not at measured sample estimates. A simple conservative Hoeffding plan with that radius is \(48\cdot2^{42}\) resets **per arm**, using \(\log(320)<6\); this is a sufficient arithmetic envelope, far from a numerical optimum. Therefore the short number of pulse operations per reset is real, but this specific absolute-error threshold is not presented as a practical present-day field experiment.

## 6. Minimal data link within the affine class, and exact coarsenings

At the symmetric reset anchor \(\mu=c\), the old mean is \(c\) for any preassigned old pulse count. The good physical pulse is \(G_e=T_e\). Replace just the optional transition by \(G_e^{\rm reset}(x)=T_e(c)\) for both flags. This is still a strictly positive controlled **binary** physical plant: the pulse redraws the new hidden bit given its visible flag, independently of the old bit. The optional flag and terminal bit \((e,Y)\) have **identical** laws in all arms if the old sign-to-outcome link is missing; even with unlimited repetition the affine slope disappears in that view. Yet always pulsing now needs just one pre-label, two final labels, so the advertised \(11\)-label lower bound is false. The missing contrast is exactly \(Z_e=E[2{\bf1}_{E=e}SY]\): it equals \(\lambda A>0\) in the good plant and zero after reset. With one known nonzero-sized anchor difference per e, the affine slope is identified; with only one anchor (or two equal ones) infinitely many physically positive affine maps agree. This determinant condition is the exact minimal affine link, not a demand for one particular raw file format.

In fact two physical pulses per *informative* reset are necessary for the joint certificate in this actuator class. With at most one, either it is an old pulse followed by a skip, or an optional pulse at the lone reset anchor. Good and memory-reset laws give exactly the same controlled records under both possibilities, even with linked flags and endpoints. An old pulse to generate the distinct anchors plus an optional pulse realizes the minimum. At most one old pulse also cannot separate the old slope from its endpoint parameters when both are unknown: the conditional means only specify \(a_e=\lambda\mu+(1-\lambda)v_e\), and can be matched by nearby \(\lambda,v_e\) pairs. These are probe-count obstructions at fixed reset semantics, not limits for apparatuses that can set the hidden reset state externally.

Likewise \(G_e^{\rm swap}=T_{1-e}\) has the same \((\text{old flags},Y)\) law if the **optional** flag is not linked to the terminal outcome, because the two flags remain independent fair. With the actual visible flag, the frozen decoder now applies the wrong cylinder center, producing an order-\((1-\lambda)D\) error at a reachable pulsed suffix. A test sees no difference in this coarsening no matter how many resets. Thus both old-anchor and optional-flag identities share a same-reset link with the endpoint measurement. Coarsening away either fails a different obligation. We do not claim that all arbitrary permutations of complete tables from the *same* finite collection erase every correlation; the exact statements are about the stated erased views, or unmatched disjoint group records.

## 7. Why two local anchors cannot verify unrestricted flag/history drift

The preceding inference from two anchors to all histories is conditional on the controlled affine plant. Here are two independent failure modes if optional dynamics may look at past flags beyond \(x\).

**Invisible at fixed summaries.** Leave all short calibration arms exactly unchanged. When every one of the last \(m\ge3\) old slots was pulsed, add a small diagnostic shift \(\sigma\prod_{i\in J}S_i\) to the optional map, where \(J\) includes an old flag omitted by the view. A hidden controlled plant can implement this using a past-dependent transition of the binary physical bit; probabilities stay strictly positive for small \(\sigma\). Old flags and optional flags remain fair. For any viewed tuple of retained flags that omits one sign in \(J\) under these forced arms, with no choice/log side channel for that sign, the parity correction averages to zero exactly; since \(Y\) is binary, the complete view has identical conditional laws. In particular the short-arm moments and the same-clock single-old-flag conditional outcome moments cannot discover this defect, even from infinitely many resets. A product sign positive at a reachable pulsed path shifts that path's forecast; \(\sigma>\epsilon+R_{\rm cyl}^\star\) gives a strict failure while staying well inside the nominal strictly-positive physical bounds for the case at issue. If using full m-flag rows, the missing observable is the signed, flag-conditional residual on that support; an erased view cannot support any certificate for both laws.

**Rare single-context defect, even with full logging.** Alternatively perturb the terminal probability by \(\sigma\) only when one particular \(m\)-suffix of the last designated old slots occurs and one optional flag is returned. Choose that suffix to have a reachable pulse-action label under the fixed proposed controller. This world agrees with all calibration programs having at most two pulses, and can invalidate feasibility as above. If external measurement can run full same-clock trajectories, the event still has probability at most \(2^{-m-1}\) per independently reset group, even if an experimenter knows the designated word and forces pulse adaptively: all the designated slots/flags are physically fair, cannot be forced, and the fixed optional clock cannot be delayed until a lucky word occurs. There is at most one endpoint diagnostic per reset. For a fully recorded experiment away from deterministic output probabilities, per-reset KL is at most \(2^{-m-1}\sigma^2/[b(1-b)]\). The same binary testing bound requires \(\Omega(2^m\sigma^{-2}\log(1/\alpha))\) independent groups to rule out even this one defect with both stipulated error probabilities. Counting only favorable recorded groups and ignoring the paid failed attempts would change the budget. This lower is not an assertion for causal apparatuses that can deterministically set flags, snapshot the hidden state, repeat a same-reset forecast, or reschedule the optional deadline.

Consequently there is no unconditional parametric experimental certificate for the hard all-controller/all-history theorem. A uniform controlled-invariance assumption (or direct verified bounds on each relevant flag/history residual) and the same-reset contrast are necessary additions; finite rank of a nominal linear fit is not evidence against arbitrary hidden higher-order drift. Our hard resource bound transports under stated structural closure, not merely good aggregated calibration.

## 8. Relation to controlled-sensing literature and verification boundary

[Nitinawarat and Veeravalli, Controlled Sensing for Sequential Multihypothesis Testing with Controlled Markovian Observations and Non-Uniform Control Cost](https://arxiv.org/abs/1310.1844) study sequential hypothesis identification with controlled Markov observations and accumulated control cost, including asymptotic optimality and a non-asymptotic risk-constrained test. [Naghshvar and Javidi, Sequentiality and Adaptivity Gains in Active Hypothesis Testing](https://arxiv.org/abs/1211.2291) compare sensing regimes by sequential versus fixed sample count and adaptive versus prearranged actions. Our calibration is a fixed-arm hypothesis/certification problem with controlled experiments, but the *object certified* is a live-label occupancy optimum for a subsequent forecasting controller, with hard same-history errors and exact clock conventions. The probe-count and label-cut claims do not follow just from a sensing advantage in asymptotic model discrimination. This is a scoped distinction, not a novelty-priority claim.

Written bridges include physical-state-to-observable affine reduction, invariance and plant assumptions, confidence and KL calculations, cylinder inductive geometry and import of the pinned combinatorial argument. Lean verifies the key signed-identification arithmetic, tube/interval risk inequalities, and hidden parity/rare-count numerators. A tiny exact CPU fixture verifies actual paired probabilities, nominal cut counts and strictly-positive indistinguishable variations, not full field conditions. No device, participant, model project data, or heldout result was accessed.
