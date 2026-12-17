# Executable civil-lab control: copy × change with an outside witness

**Scope:** no hardware measured in this deliverable. This is a way to
collect a falsifiable test of the declared detector family using a shielded
or cabled low-voltage two-state signal, not an over-the-air deployment,
attestation of any file, or a claim that ordinary field receiver errors are
independent. No purchases or new accounts are needed to run the synthetic
receipt test. Do not use a signal generator or scope beyond its specified
voltage/input limits.

## With already authorized test equipment

1. **Define actual state and timing.** Generate a two-level signed
   low-voltage analog plateau (or a repeated calibrated signed baseband
   pilot) from a controller whose sign command can be logged. Use stable
   intervals, a common trigger and agreed settled apertures for old and
   later acquisition. Split the signal at a common point. The trial
   state is the sign **at that point during the aperture**. A high-margin
   extra monitor or traceable independent scope verifies this sign and
   aperture, not just that the command was sent. The old sign is an
   independent fair orientation inside every randomized treatment block.
   Fix trigger/cable timing error limits from the instrument on separate
   training blocks; reject after mask-independently documented timing
   faults. Reject unintended cross wiring. Do not silently realign using
   outcomes or dynamically switch the question to a different epoch.
2. **Separate actual measurement from delivery.** Digitize the old
   sign X with the primary chain, keep only its reported bit for the
   copy arm, and commit the old receipt. At the later trigger the
   primary read comparator sees an actual current acquisition (Y-live)
   and a separate matched comparator sees the same late plateau (Z).
   Z must be sampled at that time in **every** arm, not decoded from Y,
   not reconstructed from a copied record, not read from the controller's
   sign labels, and not a second serialization of the primary input.
   Its acquisition chain, acquisition ID, sample aperture and parent are
   recorded independently; two wires from the same adjudicated digital
   bit are not two comparators. Either intentionally deliver the old
   primary sign unmodified (literal copy arm, not sample) or deliver
   Y-live. Use a controller-owned internal route record to prove which
   calls happened and which actually contributed. In a controlled
   verification run one may collect Y-live even in copy treatment for
   calibration but it is **not** supplied to or used by the tested
   candidate in that arm; account for it as an audit acquisition.
3. **Separate private errors, then test the premise.** Use isolated
   decision lanes with independent documented random sources if
   introducing any controlled error; never “inject a new error” on the
   replay path after the copied bit has been written. In a staged
   instrumentation control, a private random polarity flip applied
   inside each genuine detector's output stage **before** any routing
   can set a known additional error probability. This is an artificial
   perturbation, not proof of intrinsic analog independence; verify the
   undecorated raw physical acquisitions separately. Clock/phase reference,
   sign deadband, and threshold drift can couple analog errors despite
   separate lanes. On held calibration blocks use only genuine
   acquisitions; condition on the external old and late physical signs.
   Estimate each of a,b,z, the full eight residual sign cell counts, all
   three residual products, and the third residual moment; check whether
   each cell tracks the product noise model, whether residual rates drift
   across physical sign/mode/time settings, and errors across independent
   blocks. The analyzer emits these discrepancies, not a proof of model
   equivalence from nonsignificance. Predeclare a tolerable dependency
   budget or withhold the inference; the clean inversion covers exact
   conditional independence. Keep the calibrated finite uncertainty in
   the analysis, abstain if a or z could be zero or b could be one.
4. **Randomize the physical and delivery factors independently of the
   old sign, but not necessarily independently of each other.** Pre-lock a
   schedule for copy and live crossed with physical same and physical
   flip; vary mixture weights across at least two blinded test blocks.
   The controller stores class assignment, actual acquired source IDs,
   scope-confirmed physical state and any failures in an independent audit
   file. Run exact-repeat control as a copy of the stored primary bit only.
   Run a deliberate **carried-error** sham (copy the error source, not
   the measurement), and a deliberate **copied witness** failure control
   separately; these should invalidate clean interpretation, not be added
   as ordinary fresh rows. Expose no real old or later physical sign,
   routing flag, source selection or acquisition status from the
   primary candidate to the blind moment scorer. Witness always-live
   and co-timing are independent qualification facts. File digests help
   immutable pairing, not physical acquisition or statistical independence.
5. **Commit the analysis and unseal separate truth.** Use a calibration
   parent and held physical evaluation parents, with at most one
   matched episode per independently qualified trigger block and explicit
   sensitivity to common drift. Candidate and witness must use the same
   late aperture. The scores estimated on each blind group are the
   exactly joined averages of XY, XZ and YZ. Hash the calibration-receipt
   subset, blind rows, recovered population point and uncertainty report
   before joining the independent state/lineage file. Check that
   individual late signs which happen to equal the prefix are not
   all marked copy by construction. Compare all four reported mixture
   frequencies to the escrowed actual four cells. This benchmark only
   addresses the stated binary state and one-bit read path; it does not
   establish freshness of arbitrary exported waveforms.

## Three file schemas and order

The CLI uses JSON objects with keys `stage`, `source_mode`,
and `trials`. The mode must be explicitly either `SYNTHETIC` or
`PHYSICAL_CONTROLLER_EXPORT`; a label is not verification. Layouts and
synthetic dry-run specimens can be inspected by running
`python3 -B bench.py fixture <empty-dir>`. All input files and outputs
in this package are synthetic, not field data. Physically qualified
controller exports must meet steps 1–5 independently of parser checks.

- Calibration rows contain `x,y,z` for genuine signed measurements plus
  independently verified `s0,s1` (signs −1 or +1) and a distinct
  `physical_reference` receipt. No labels from uncalibrated evaluation
  files are used. These rows need not disclose detailed hardware raw data
  into the project repository.
- Blind rows contain only `x,y,z` and neutral identity/co-timing
  evidence: `id,parent,old_tick,later_tick,witness_tick,old_iftag,later_iftag,witness_lane,primary_lane,witness_capture,admitted_controlled_timing`.
  Here “iftag” is a controller-issued *requested slot ID*, not
  proof that Y was genuinely captured in the later slot; “tick equal”
  means the independently qualified **same** late aperture, not matching
  mutable wall-clock labels. The witness acquisition ID must be unique
  over audited episodes. The blind CLI rejects additional truth fields.
- Independent post-commit rows export `id,parent,old_tick,later_tick,s0,s1,copy,physical_reference`.
  Scope traces, actual primary acquisition lineage and private
  calibration records stay with the controller; this numeric schema
  cannot enforce their integrity. Use independent verification before
  labeling a physical run. The exact repository run keeps no raw
  inputs or traces.

```sh
python3 -B bench.py fixture /tmp/q7-demo
C=$(python3 -B bench.py commit /tmp/q7-demo/cal.json /tmp/q7-demo/blind.json /tmp/q7-demo/commit.json)
python3 -B bench.py audit /tmp/q7-demo/blind.json /tmp/q7-demo/audit.json /tmp/q7-demo/commit.json "$C"
```

For real measured data replace the synthetic files with qualified
exports (without first running the fixture); do not mix modes, calibrate
on test, choose private-path thresholds after unblinding, or use
a live physical action without lab authorization. The fixture simulates
a controller that knows both signs and makes the sealed file in advance;
the commit process opens **only** calibration and blind files, and audit
runs after checking that commit.

## Uncertainty and release rule

The analytic laws are exact expectations. In an independent fixed-panel
calibration and evaluation, each retained sign product is bounded in
[−1,1]. Hoeffding's bounded-sample inequality and a six-coordinate union
bound give simultaneous intervals for a,b,z,u,v,t with radius
sqrt(2 log(12/alpha) / n) for the respective episode count n. This does
not require independence of the six computations within each episode.
Independence of noise draws across valid episodes and the stated noisy
measurement contract are essential; correlated temporal blocks require
a different effective design and justification. With a fixed latent
class list, center the eval bounds at the mean needed for that list
conditional on the schedule, not at a fictional count of independent
tones. Individual numerical boxes are computed by conservative interval
propagation through the displayed inverse (binary floating arithmetic;
the probability guarantee is the real-arithmetic bound). For this
fixture, finite sizes and conservative propagation leave wide intervals;
do not use the point estimates as accuracy proof.

Report all four intervals and abstain from a decisive field conclusion
if a or z could be zero, b could be one, timing/key receipts fail,
model checks disagree, the uncertainty spans the competing effects, or
old/late state truth cannot be matched. Do not conflate empty/infeasible
interval intersections with actual physical negative rates. The blind
point estimator can lie outside the simplex from statistical error or
model failure; it is not clipped to make it explain the study. A good
control can compare a noisier live-candidate setting against a highly
reliable candidate with the *same* state/route randomization. Perfect
candidate+witness at b=z=1 is a design negative control for identification
of the joint mixture, not an argument to make deployed sensors noisier.
