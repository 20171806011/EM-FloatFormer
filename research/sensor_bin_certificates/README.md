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
