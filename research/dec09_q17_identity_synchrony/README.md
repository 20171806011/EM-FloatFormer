# Q17: synchronize the gauges, not just the anonymous components

**Decision.** In a controlled coherent three-source crossing, two receivers can recover every unordered component exactly and still be unable to reattach the old identities, even when each receiver's gain magnitude is known perfectly. A single **relative** phase binding between the receivers is enough; it need not measure an absolute phase or a named source. The distinction comes from opposite cyclic phase symmetries of the two view templates, not finer component separation.

This is an exact synthetic/analytical result, with no data capture, tracking model, or measured array claim.

## 1. Lock what crosses and what the views know

There are $n$ physically named emitters whose previous identities were independently bound to calibrated **stable tags** $t_{v,i}\in\mathbb C$ at each view $v$. A tag is a complex amplitude response under the stated carrier, geometry and emitted waveform normalization, not an ID appended to the digital record. In a narrow controlled civilian setup it could be a deliberately chosen complex coupling to each of two orthogonal polarization or guided-mode ports, through a separately calibrated linear path. The relative phase convention of the two tags must be stable in that calibration. The new target recordings may have unknown complex receiver multipliers; each such multiplier is common to all the resolved slots of its view/clock group in a burst. Instrument drift that is slot-specific, polarity-dependent distortion or unbounded per-frequency phase slope is not that model. [NIST's phase-drift study](https://www.nist.gov/publications/blind-calibration-phase-drift-millimeter-wave-channel-sounders) gives context for needing this qualification, not evidence for the synthetic fixture.

At a separated target epoch a common calibrated frequency/time coordinate or a matched anonymous locator gives slots $1,\ldots,n$. Each slot is paired **across views at the same epoch**, but no slot has an inherited emitter name. Each view may already recover the exact unordered component multiset; the remaining question is which permutation $\pi$ attaches names to slots after the overlap. Assume exact demixing/slot matching as a control, then separately impose noise on the coefficient vector within this interface. This margin is not a raw-sample separation threshold, and it says nothing about labels inside an actual unresolved contact. Distinct retarded/live observations or views that only report unpaired multisets are not interchangeable: the latter have identical per-view multisets under *any* permutation.

A concrete controlled crossing uses stationary, physically labeled sources emitting coherent mode/frequency trajectories. Anonymous branches approach a common frequency and common phase/envelope on a finite contact interval, then split into distinct frequencies. They can be glued with flat smooth ramps at the contact, so any prescribed continuation of those coincident branches is a legitimate smooth history of the fixed radios; no impulsive motion or collisions of actual devices are needed. An identical tag-free auxiliary reference port or a prequalified anonymous component locator can supply the unlabeled list (with known multiplicity at the contact) in both arms. Charge this same input to both. It supplies no persistent hardware tag. One can also analyze only the resolved endpoints if no method can demix the contact itself. Narrowband/steady post-contact slots keep the port tag coefficients calibrated; a real instrument would have to test that approximation, never infer it from good separation accuracy.

The initial bound identity history is outside the unknown-gauge target burst, or all available pre-split tag measurements in that burst are a **coherent null**. Otherwise a visible **nonzero independently known same-gauge prefix already calibrates** the relevant receiver and can remove the ambiguity; don't count a recalibration as a gain from a bare view. In the crossed fixture below each left-to-right continuation uses the same target multipliers throughout the contact and the subsequent recorded interval, not a fresh phase per sample.

## 2. General calibration-component criterion

A calibration group $b$ may comprise views tied by known relative complex gains (normalize them to a single unknown multiplier), several measured times where the same gauge persists, or both. Stack the exact complete slot coefficients predicted under candidate history $h$ into $T_b^{(h)}$, recording any independent reference values as additional coordinates. All candidate histories belong to the same physically declared menu (e.g. the assignment remains fixed along a separated branch; permits changes at a declared gap/contact only). For the calculations below suppose their stacked norms within each group are equal, as they are when each epoch is a permutation of the same calibrated tags. Zero-only blocks give no discrimination. The permitted report is $g_bT_b^{(h)}+e_b$ with $|g_b|\ge L_b>0$ and $\|e_b\|_2\le\eta_b$, independently parameterized across groups. An upper gain bound may also be imposed if it is at least $L_b$.

**Noiseless.** Two histories are equivalent iff for every independently calibrated group their predicted stacks differ by a single scalar of unit magnitude (or both are zero). This is an **intersection across groups**. A scalar must work for *all* slots and times in one tied group. An earlier nonzero independently known slot/reference in that same group is equal in both stacks and therefore forces that scalar to be 1. A null known coordinate imposes no such constraint.

For a single target with full slots, each separately calibrated view has a scalar symmetry subgroup
$$
 S_v=\{\sigma:\ T_v^\sigma=\lambda_v T_v,\ |\lambda_v|=1\}.
$$
The ambiguous permutations with separate gauges are $\bigcap_v S_v$; tying some gauges imposes in addition **equality of their multipliers**. Time and frequency pairing resolves what instantaneous slot the two views are talking about. Tying gauges resolves whether their phases can coherently be compared. Neither certificate implies the other.

**Bounded-error sharpness.** Put $A_b=\|T_b^{(h)}\|_2^2=\|T_b^{(h')}\|_2^2$ and $B_b=|\langle T_b^{(h)},T_b^{(h')}\rangle|$. The minimum distance of their possible noiseless reports in group $b$ is
$$
 d_b(h,h')=L_b\sqrt{2(A_b-B_b)} .
$$
For gain magnitudes $r,s\ge L_b$, align the unknown overall phases to minimize squared distance: $A_b(r-s)^2+2rs(A_b-B_b)$, minimized at $r=s=L_b$. Two closed report tubes intersect exactly if $d_b\le2\eta_b$ in **every** block; the midpoint of minimizing reports yields the common observation in each block. Thus exact guaranteed identification of all requested history classes (not distinguishing nuisance-only duplicates) is possible iff each cross-class pair has some block with $d_b>2\eta_b$. Decoding can test membership in each history's product of tubes and emit its class only if all compatible histories agree. This guarantees classification on every admissible report under the strict inequality; ambiguity at equality can justify abstaining but not certifying. The result assumes the stated joint complex Euclidean bounds or per-block bounds, not IID noise and not an arbitrary per-sample RF budget.

## 3. Three opposite chiral tags: one relative reference changes the answer

Let $\omega=e^{2\pi i/3}$ and choose the two received tag templates
$$
 T_+=(1,\omega,\omega^2),\qquad T_-=(1,\omega^2,\omega).
$$
For instance use the two components of the three fixed source Jones vectors $(\omega^j,\omega^{-j})$, or the corresponding two independently calibrated couplings of a controlled two-port modal experiment. These vectors have identical norms but different phases. They are labeled in the old calibration; learning tags from unordered target views alone does not reveal names. At contact the coherent mixture in each port is zero when all branches carry the same waveform, since the three tags sum to zero. In the target burst let $u_i(t)$ be the three anonymous branch waveforms. Under a cyclic reassignment $\sigma$ their coefficients in each port all multiply by a constant $\lambda_\pm(\sigma)$, so replacing its gain by $g_\pm/\lambda_\pm(\sigma)$ leaves
$$
           \sum_i g_\pm t_{\pm,i}u_i(t)
$$
identical at **all times** in that burst. This alias includes a simultaneous null before separation; no tag gain can be recovered from the null. All three emitters remain active, their distinct resolved frequency traces are the same anonymous traces, and positivity of each gain magnitude is preserved.

Each port allows exactly the same three cyclic permutations, but their factors are inverse: on one nontrivial cycle they are $(\omega,\omega^2)$, on the other $(\omega^2,\omega)$. The remaining permutations are genuinely detectable even in just one port. Exact **separate** magnitude calibration does not break the cycles. Supply only the ratio $g_-/g_+$, after actual same-burst relative calibration, and the two port gauges become a common multiplier up to known normalization. No absolute reference to an emitter or its phase is needed. The core obstruction is now absent: the two distinct factors of either nontrivial cycle cannot both be the same. Equivalently, for paired slots the complex ratio between the corrected port coefficients is one of three known distinct roots, so it identifies which source is in that slot. Without relative binding the product of the three port ratios reveals only the **cube** of the physical receiver ratio, leaving exactly the cyclic choice.

A “new calibrated view” is not a solution if it just verifies its own magnitude and its internal template up to another free phase. For distinct nonzero scalar tags, any finite nontrivial scalar symmetry is a root-of-unity action free on the tag set, and its order divides the number of tags. With two sources, if both views individually suffer the swap ambiguity then their factors must both be $-1$, so tying the gauges does not help. With three, an individually ambiguous view has the full cyclic group on three objects, the unique order-three subgroup of the permutation group, so *any number* of independently phased ambiguous views still fail (while each view remains exactly separable). Unlike two, the direction of the factor can differ as above. With four, separate phases can suffice without any relative binding: choose $(1,-1,2,-2)$ and $(1,2,-1,-2)$. The first swaps the two pairs $(1\,2)(3\,4)$ under factor $-1$, the second $(1\,3)(2\,4)$; these are their only nonidentity symmetries, so their intersection is trivial. Full slot pairing is still required for this result. These minimality comparisons use distinct nonzero scalar tags, not hidden waveform alphabets that themselves identify the tracks.

## 4. Exact tolerance for the relative reference

Assume magnitude calibration has made both view gains equal in modulus (the common modulus remains $\ge L$), and the certified relative phase error is known to lie in $[-\delta,\delta]$ after removing its nominal value. The two views then report
$$
 y=g\left(T_+^\pi,\ e^{i\psi}T_-^\pi\right)+e,\qquad
       |g|\ge L,\quad |\psi|\le\delta,\quad \|e\|_2\le\eta .
$$
This is one **joint Euclidean cap across all six complex coefficients**. Phase bounds may come from an externally verified reference receipt; the theorem only assumes the stated interval/ball is the admissible set, not that a particular sync implementation realizes it. An independently exposed absolute phase, a usable known nonzero prefix, unequal amplitudes or a separately priced third data channel change that feasible set. Unbounded per-slot phase errors are not represented by $\psi$.

The squared norm of each stacked template is 6. For a transposition, each port's pair correlation is $1+\omega+\omega^2=0$; for a cycle the pair is $(3\omega,3\omega^2)$ or the reverse. Comparing two candidate reports lets the relative phase difference range over $[-2\delta,2\delta]$. The angular distance between the two nonzero cycle correlation summands before this allowed shift is $2\pi/3$. Hence the maximum possible absolute stacked correlation for a cycle is
$$
     6\cos((\pi/3-\delta)_+)
$$
(the maximum occurs at the closest attainable phase alignment); zero for a transposition. Every phase difference used is attainable by taking half its value and the opposite sign in the two worlds. Align the free overall gain phase and use the minimizing moduli $L$. It follows that target identity is guaranteed for all admissible reports **iff**
$$
      2\eta < L\sqrt{12\,[1-\cos((\pi/3-\delta)_+)]}.
$$
This is necessary as well as sufficient by midpoint ambiguity at the first pair of touching tubes. At exact relative calibration it gives $\eta<L\sqrt6/2$; at $\delta=\pi/6$ it gives $\eta<L\sqrt{12-6\sqrt3}/2$. At $\delta\ge\pi/3$ there are two admissible relative phase choices with a $120^\circ$ difference; entire target trajectories of a nontrivial cycle can already coincide in the ideal noiseless case. The inequality does not promise a unique name **in** the unsplit contact nor prove the physical history of an unresolved trajectory was otherwise determinate. It certifies the old identity attached to a separated observed slot under the temporary target gauge.

For the practical receipt, feed one nonzero common pilot through both target paths with independently known input ratio $r_-/r_+$ and record both complex reports. A common unknown phase of the pilot cancels; measured receiver ratio after dividing the two input coefficients is exactly $g_-/g_+$ in the ideal model. Count one pilot emission and its **two** receiver measurements, plus the setup/stability verification; don't call two unsynchronized pilots equivalent. If the normalized complex reference observations are $\hat g_v$ with disk error radii $e_v<|\hat g_v|$, their individual possible direction errors are at most $\arcsin(e_v/|\hat g_v|)$ by tangency to each disk, so their sum is a sufficient relative-phase bound (not an assertion that the magnitude-normalization premise has also been qualified). A checked phase-linked hardware path can replace acquisition of a new pilot; name its independent confidence/receipt. Repeating the unknown-gauge raw samples, observing the null again, or calibrating the phase of only a different epoch does not supply the ratio.

## 5. What to add to a test

- Freeze old source-template identity receipt, reattachable anonymous slot correspondence in each view, allowed crossings, relative gain/phase groups and the timing/energy budget. A correct sorted component multiset is a separate success metric, not an identity proof.
- Test both chiral views first in independent phase groups and then with a genuine relative reference, keeping the number of underlying separated components and the decoded anonymous slots fixed. Report ambiguous cyclic continuation, false name attachment and abstention separately. Add the null at contact and the matched split trial as controls; no earlier non-null shared-gauge reference may leak into the independent arm.
- For multiple views, verify what calibration or subset of views actually kills the common symmetry, rather than merely adding a high-SNR but equally symmetric view. A lawful, independently tagged direct source measurement would be another protocol with a separate budget, not a substitute for defining the gauge assumptions.

**Prior limits.** [Two-rail analytic/finite sampling alias](https://github.com/20171806011/EM-FloatFormer/commit/ef271982412194e875afa4fd0e6783b1396fd27d) asks whether an off-axis view can distinguish pass versus return under geometric trajectory ambiguity. [Two-source coherent identity](https://github.com/20171806011/EM-FloatFormer/commit/6c062cffa62e8073bdeb475de4959e8f0f00f6a2) separates aggregate-equivalent swap and dropout at one view, depending on magnitude/orbit separation. Here **every source remains active and separately visible after the crossing**. What changes is the synchronization of otherwise ambiguous gauge groups, or the group intersection, with a sharp physical relative-reference margin.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true IdentitySynchrony.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 verifies 12 finite/algebraic declarations, including coherent contact null, all signed correlations over six matchings, exact cyclic factors, impossibility of a common cycle factor, phase-grid boundary values, both four-tag symmetry groups and their intersection, and the minimizing-distance completed-square identity. Group/order minimality, continuous angular optimization, tube separation and controlled-path implementation are written proofs, not an end-to-end Lean formalization. The independent exact replay uses rational Eisenstein coordinates and tests 4,374 coherent target-waveform identities, 48 four-tag permutation checks, 972 gain/distance identities and exact midpoint/phase-boundary collisions. No real recordings, field data or extra hardware.
