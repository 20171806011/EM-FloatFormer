# Reproduction commands and versions

Working tree used:
`/workspace/scratch/942faac06ec6/em-floatformer-evidence-address`.
The fixed fetched baseline was `4cb53b06884b4f37e94c91902df390a8c65ffbca`,
tree `1df11c1d8035002d943136319c9eb55b6cf72621`.
`evidence/remote-before.txt` records all 56 existing branch heads before this round.
Only the new independent research branch is published.

Actual shell setup and accepted entry commands:

```bash
cd /workspace/scratch/942faac06ec6/em-floatformer-evidence-address
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/evidence_address/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/evidence_address/evidence/lean-final.log 2>&1
python research/evidence_address/experiment.py --trials 4096 > research/evidence_address/evidence/experiment.json
python research/evidence_address/verify.py
```

Lean: 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
Mathlib: `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
Python: 3.12.14. NumPy: 2.3.5. The experiment has no SciPy dependency.
The entire pinned Lake package manifest is in the accepted build log.

For a new Lean environment, install the toolchain from that Mathlib checkout's
`lean-toolchain`, then run this same entry with its absolute path. `check.sh`
checks the Mathlib commit, obtains the exact imported cache, copies only the
listed research sources into a fresh temporary stage and invokes:

```bash
lake env lean --root="$stage" -o "$stage/$name.olean" "$stage/$name.lean"
```

for GaussianProbe, Core, RandomAccess and Search. No stale local research olean
is used. It prints all exit codes, axiom outputs and olean SHA-256 values.
The 3 development attempts used the same entry with `KEEP_STAGE=1` and logs
`lean-attempt1.log`, `lean-attempt2.log`, `lean-attempt3.log`. They failed and
are retained as REJECTED, with source snapshots. They are not proof evidence.
The accepted run uses the cleaned temporary stage behavior shown above.

The finite experiment seed is 2026113001. It instantiates the full independent
content block and cache before revealing J in the main controls, generates and
charges every raw Gaussian sample, and uses fresh final confirmation batches.
Auxiliary leakage and one-shot controls use the exact single-coordinate marginal.
The JSON records every deterministic call budget and total actual raw calls.

`verify.py` audits accepted logs, theorem/axiom coverage, source fingerprints,
synthetic status, actual call counts, and the exhaustive finite checks. To verify
the delivered bytes after publication, from the repository root run:

```bash
sha256sum -c research/evidence_address/SHA256SUMS
```

GitHub publication uses an isolated new ref based on the fixed commit, an exact
Git tree matched against the locally tested tree, and an expected-head lease.
The publication record names its tested commit/tree. A second evidence-only
commit may archive that remote check. Independent git fetch verifies the final
head; all 56 pre-existing refs are compared to the initial snapshot. Concurrent
changes to other research heads are recorded rather than reverted; see PUBLICATION.md.

No command edits main or any prior research branch. No automatic follow-up is
created. The completed round is frozen after the final remote verification.
