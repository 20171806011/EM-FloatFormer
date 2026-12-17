# MCPD crossed-phase replay: stop before signal access

**Decision: not eligible.** The public paired MCPD CFR archive has a valid same-exchange two-way phase *measurement*. It does not certify separate, physically referenced one-way phases or independent truth for crossed exchanges. This is an archive/identifiability check following the [sealed-bank crossing theorem](https://github.com/20171806011/EM-FloatFormer/commit/19fbcb7a2472115256b3d24c27ed193bcacba1e7), not an RF replay or a new model result. Only MCPD was considered. No waveform, private signal, or held signal was opened, no scores were computed, and no code was fitted.

## Locked candidate and observed provenance

- Publisher: Morano, Simončič and Hrovat, [MCPD two-way CFR v1](https://zenodo.org/records/18153931). In “Random Initial Phase Offsets” the publisher explicitly says the individual I/R records retain an unknown phase at each frequency step; the initial offset is removed by matched multiplication, with hardware conjugation of the reflector first. “Calibration” concerns minimizing CFO and applying a fixed 1.8 m distance-bias correction, not logging per-exchange absolute phase. The authors' [measurement equations (1)–(3)](https://dirros.openscience.si/Dokument.php?id=37974&lang=eng#page=4) separately identify the opposite clock/PLL terms and how same-exchange multiplication removes them.
- Only the schema-development group of the [existing pinned repository source manifest](https://github.com/20171806011/EM-FloatFormer/blob/1538f6bb517119bf61fbadb92052edac3a074b5b/research/dec09_mcpd_power_phase_audit/source-manifest.json) is used. Its [published parser](https://github.com/20171806011/EM-FloatFormer/blob/1538f6bb517119bf61fbadb92052edac3a074b5b/research/dec09_mcpd_power_phase_audit/audit.py#L34-L97) checks the original `measurement_index`, `init`, `ref`, `twcfr` arrays and tone-ordinal grid. Setup 1 has 106 accepted indexed sweeps; for 106/106, the released two-way array is *exactly* `init * conj(ref)`. That receipt binds directions to the same exchange but supplies no new phase truth. The pinned manifest lists no timestamps or unit serials. Setup 2/3 are the previous project's held recording groups and were not opened.
- A one-bit separated lane can be computed syntactically from the raw I/R observations, \(f(I)\oplus g(R)\), with the same lane width in both task arms. But it would output information about unreferenced CFR, and using \(\arg(I\,\overline R)\) calculated from the same inputs as the sole “truth” would merely test reproduction of measured arithmetic. Tone index, publisher range, a magnitude match, or a two-way square-root reconstruction from those same inputs cannot independently label the missing crossed target. No choice of later computational budget cures the identification failure.

## Exact non-identification at the acquisition boundary

At a fixed tone \(k\), after correcting the documented reflector sign convention, suppress \(k\) and write the noiseless submodel in wrapped radians:
\[
 (u_j,v_j)=(x_j+\theta_j,\ y_j-\theta_j),\qquad
 S_j=x_j+y_j,\quad B_j=x_j-y_j.
\]
Here \(x,y\) are direction phases in the desired shared frame and \(\theta_j\) absorbs the opposite time/PLL offset in exchange \(j\). Magnitudes and frequency coordinates are fixed. Matched acquisition observes \(u_j+v_j=S_j\) in this noiseless submodel. The proposed different-exchange matched-role cross observes
\[
 u_i+v_j = S_{ij}+(\theta_i-\theta_j),\qquad S_{ij}:=x_i+y_j.
\]
A raw byte re-pairing always produces a numerical value, not necessarily the same physical observable and not a new acquisition. The conjugated difference is worse: \(u_j-v_j=B_j+2\theta_j\).

For arbitrary \(a_j\), replace
\[
 (x_j,y_j,\theta_j)\longmapsto (x_j+a_j,\ y_j-a_j,\ \theta_j-a_j).
\]
All recorded complex values and two-way phase measurements are identical; the physical late difference changes by \(2a_j\), and the physical crossed sum changes by \(a_i-a_j\). This is a deterministic alias before quantization; communication/decoding changes cannot separate it. For antipodal alternatives and a tolerance below \(\pi/2\), success balls are disjoint, so the same output law has worst-world error at least \(1/2\). This holds also with exact observed magnitudes; noise is unnecessary for the obstruction.

If one imposes exact reciprocity in a single physical frame, same-exchange \(B_j\) is known to be zero, making it a constant target rather than transferable information. Even in that restricted model the independent sign branch \(a_i=\pi,a_j=0\) preserves reciprocity modulo \(2\pi\), all raw fields and the two-way product, while the cross truth moves by \(\pi\). Negating the entire complex one-way response in one exchange does not change magnitudes, frequency slope, or physical setup distance. A known stable shared phase reference linking those exchanges (or another independently validated constraint tying the sign branch) would forbid that transformation; the cited receipts do not provide one. This is ambiguity under published phase measurement/coherence information, not an assertion that either hidden alternative was measured.

Statistical independence cannot be inferred from the two receiver names or the sweep count. A particular countermodel compatible with the measurement equations has fixed \(x,y\) and uniform unknown \(\theta\): each received phase marginal is uniform, but the two phases have a fixed sum. The endpoint law then is not their product. This does **not** estimate the actual PLL distribution. Likewise, repeated sweeps and 160 tones in a common capture cannot be counted as independently randomized parent acquisitions from the available metadata.

## Minimal evidence needed to reconsider

1. **Crossed known-task phase truth only:** for each desired tone and eligible distinct exchange pair, an independent signed relative calibration \(\theta_{i,k}-\theta_{j,k}\pmod{2\pi}\) with uncertainty, or separately calibrated local phase labels in one traceable frame. Estimating that phase from the same unknown direction samples does not provide independent truth. Equivalently supply a stable, independently monitored common reference with the same correction guaranteed for both exchanges.
2. **Actual complementary-phase accuracy:** in addition to reference validity, an independently calibrated signed doubled offset \(2\theta_{j,k}\) (or separate ground truth of that target) and the noise bounds needed to score the labels. The first condition alone can certify a relative crossed sum but not the individual late target. A single run-level CFO scalar, distance correction or magnitude is not that field.
3. **Valid trials:** a common-reference/epoch receipt linked to exchange and tone, and independent session or randomized parent receipts for the intended sampling unit. Like-for-like frequency, directions, clock units and lineage must be declared first. Even if phase becomes identifiable, a shared setup does not establish a product law; use controlled crossing draws with recorded support and group uncertainty, not a product-law shortcut. For a separately scored two-target trial, freeze bit count, endpoint factors and the readout before opening validation stacks, using the same full bit word and same parent trials in both arms.

| Requested arm/status | Result for the candidate |
|---|---|
| Ordinary deployed physical \(S\) loss | **Not scored.** Previous matched two-way CFR was reproduced (106/106 development rows), a consistency receipt, not independent phase truth. |
| Controlled different-exchange \(Q\) loss | **Not scored.** No eligible independently labeled cross was established. |
| Unsupported mass | No empirical estimate of physical support. For a nonempty audit composed of distinct exchange IDs from this release, unvalidated mass under the stated proof gate is **1**; the gate would count all such trials as unsupported, not as signal errors. Same-ID swaps reproduce the original parent and cannot serve as independent witness pairs. |
| Acquisition and partitions | No replay, no held data access, no new measurements, no second archive considered. |

`decision.json` records the source versions and stop conditions. `MCPDGauge.lean` has 12 actual Lean 4.19.0 kernel checkpoints on gauge invariance, corrections, reciprocal sign ambiguity and the deterministic exact-output collision. The identifiability model's correspondence to the publisher and the circular metric/randomized inference are written arguments; Lean does not establish archive facts. Recheck with `lean --trust=0 -DwarningAsError=true MCPDGauge.lean | cmp - lean-axioms.txt` and `sha256sum -c SHA256SUMS`.
