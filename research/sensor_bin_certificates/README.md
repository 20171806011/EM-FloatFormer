# Actual-mass sensor-bin research

Read [PROOF.md](PROOF.md) for the new C0-diffuse theorem and the universal
non-grid risk certificate. [VERIFICATION.md](VERIFICATION.md) separates
actual Lean coverage, written assembly, and continuous-source diagnostics.
[SOURCES.md](SOURCES.md) fixes the inherited claims and source locations.

This stage removes translations, few-hole assumptions and lower mass
balance from the previous actual-cell obstruction. It DOES NOT improve
the unrestricted continuum coefficient interval [7/8,1].

Reproduce from repository root with Lean 4.24.0 and the pinned Mathlib
checkout:

```bash
bash research/sensor_bin_certificates/check.sh /absolute/path/to/mathlib4
python3 research/sensor_bin_certificates/check_certificates.py
python3 research/continuum_risk/check_codec.py
```

The checker rejects errors and `sorryAx`; complete build commands,
versions, dependency manifest, axiom output and positive-volume fixture
receipts are archived under `evidence/`. Old research files are unchanged.

[POSTERIOR_AND_LIMITS.md](POSTERIOR_AND_LIMITS.md) adds an actual-source
counterexample to a false sufficiency inference, an explicit Gaussian
posterior pair kernel, and a three-term information/mechanism/readout
risk decomposition. Its actual-probability-measure identities are checked
in `PosteriorRisk.lean`. Reproduce the extra diagnostic with:

```bash
python3 research/sensor_bin_certificates/check_boundary.py
```

[NEXT_TASK.md](NEXT_TASK.md) specifies the next bounded-polynomial-reader
question, its unverified candidate proof route and stop conditions. The
successful final build contains 52 axiom outputs (39 new, 13 inherited).

[AVERAGE_QUERIES.md](AVERAGE_QUERIES.md) incorporates the latest non-grid
near-neighbour proposal. It retains every action through a finite analysis
net, integrates queries before summing messages, and proves a structural
risk bound. Its attempted full-source conversion is explicitly too weak
to improve 7/8. Additional actual-source reproduction:

```bash
python3 research/sensor_bin_certificates/check_average.py
```
