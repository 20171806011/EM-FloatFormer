# Evidence addresses: a completed, frozen round

Baseline: `4cb53b06884b4f37e94c91902df390a8c65ffbca`.
Independent branch: `research/phase2-evidence-address`.

**In the exact-miss model, the requested exchange has matching order:** at unit
Gaussian noise, error at most 1/4 and cache budget b<=M/32,

    K_min = Theta(max(1, N/2^b)).

Here N is the number of physical windows, M the number of independent past
symbols, b the entire persistent sample-dependent cache, and K the maximum
number of raw fresh observations. The query is revealed only after caching.
The environment explicitly retains the old symbols at one unknown window.
Every sensor call is a charged noisy linear measurement; there is no free
answer lookup, old waveform access or uncharged sample-dependent weight patch.

This is a complete **written theorem with kernel-checked components**, not a
claim that the whole randomized operational model is one Lean theorem. See
[PROOF.md](PROOF.md) and [FORMAL_COVERAGE.md](FORMAL_COVERAGE.md).

The lower bound allows arbitrary joint C(A,X), arbitrary adaptive legal linear
masks and unrestricted measurable readout:

    error + min(1,2^b K/N) + sqrt(b ln(2)/(2M)) >= 1/2.

Its all-miss coupling avoids the false assumption that content remains uniform
conditional on missing. The explicit XOR counterexample falsifies that shortcut.
At zero reads, error<=1/4 needs b>=M/(8 ln 2). An exact address needs only
ceil(log2 N) cache bits and eight reads for error<=1/16. A coarse address plus
fresh-batch successive halving achieves the matching order without silently
omitting false positives or final confirmation.

The statement “lose the address and no computation can recover the answer”
needs qualifications. Directly storing M content bits removes the need for an
address. Detectable off-window signal leakage permits recovery without finding
the address. If old physical content has been replaced independently, an address
alone fails regardless of further computation or reads. These countermodels
are proved separately and never passed off as protocols for the exact-miss model.

## Reproduce

```bash
# In the repository; MATHLIB is the pinned Mathlib checkout named in COMMANDS.md.
bash research/evidence_address/check.sh "$MATHLIB" > research/evidence_address/evidence/lean-final.log 2>&1
python research/evidence_address/experiment.py --trials 4096 > research/evidence_address/evidence/experiment.json
python research/evidence_address/verify.py
```

[COMMANDS.md](COMMANDS.md) records actual environment paths and versions.
[REGRESSIONS.md](REGRESSIONS.md) separates finite checks and synthetic controls
from proofs. [evidence/lean-final.log](evidence/lean-final.log) contains complete
build output and all axiom lists; rejected attempts are preserved and excluded.
[SHA256SUMS](SHA256SUMS) fixes the delivered source and evidence bytes.

The one authorized round is complete and frozen after publication. No subsequent
research task, schedule or automatic continuation is created.
