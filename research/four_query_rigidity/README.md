# Four-query rigidity: first milestone

Baseline: [5396999567076eea25ea9a7e5d99c20fbb5f5cf9](https://github.com/20171806011/EM-FloatFormer/commit/5396999567076eea25ea9a7e5d99c20fbb5f5cf9).
New isolated branch: `research/phase2-four-query-rigidity`.
The prior A2 audit, 7/8 lower bound and finite-query constructions are inherited.

[Paired-state proof](PAIRED_STATE_PROOF.md): the actual old three-query
cache has fourth-query risk at least c sigma^2 for every one-read measurable
reader and every message-dependent action. At sigma=sqrt(r), its risk/r^2
therefore diverges. The proof keeps the compact source, preserves the full
cache exactly, and pairs a uniformly positive amount of source mass.

This rules out fixing that cache solely by a new action, nonlinear reader,
or shared operator. It does not prove that every four-query encoder needs
coefficient 1. The all-code conjecture remains open.

[Verification](VERIFICATION.md) separates the 13 compiled Lean kernels
from the written change-of-variables and probability assembly. The first
milestone is committed before changing the cache or read budget.

```bash
bash research/four_query_rigidity/check.sh /path/to/pinned/mathlib4
python3 -B research/four_query_rigidity/check_pairs.py
(cd research/four_query_rigidity && sha256sum -c SHA256SUMS)
```
