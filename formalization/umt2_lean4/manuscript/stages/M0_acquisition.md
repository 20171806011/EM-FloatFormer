## Appendix A. Acquisition and replay record

This audit is pinned to ten immutable Git blobs of `20171806011/EM-FloatFormer`. No live checkout is a premise. Only the following branches supplied artifacts:

* `research/dec27-completed-math-results` at `6d16c16ed44dd0d370e15e6b01f50013b9d626d7`, the six U/E/M/J and repro files under `research/dec27-completed-math-results/theory-a/`.
* `research/theory-a-minimum-memory` at `55aa37bb23cc89b21564b813efc8e8e6d6e1a251`, four files under `research/theory-a-minimum-memory/`.

`repro/acquire_sources.py` uses `gh api` Git commit, recursive tree and blob GETs. It verifies a complete tree response, path, blob type, size and Git object ID, uses binary writes and refuses to replace different content. The full repository coordinates, tree and object IDs are in `source_archive/MANIFEST.json`. Its SHA-256 is `afa1fab37ef65ca1567f5373a8d40047ce98f45d7b857049474fc90a214821b9`. The offline checker pins that digest and reconstructs all ten Git blob hashes and SHA-256 values. This is reproducibility at a named revision, not an assertion of authorship, signature validation or identity with future branch tips.

| File | Bytes | SHA-256 |
|---|---:|---|
| `EMFA_A.typ` | 73230 | `00856cb028a4f536ce9d6d160394892f01f550bb25febda7ea92aff3ca375f7f` |
| `EMFA_E.typ` | 62533 | `d6dba9970d9073d4806468d44ccb13ae662ad5575f8df312a9f3be694ea31d6b` |
| `EMFA_J.typ` | 137795 | `e1256be800dec6ccce416c007b954556a1f1f8e225bbe65c4ab4a5d00634be57` |
| `EMFA_J_repro.zip` | 1041215 | `f6b067648939982cb1dbbcff98afc77c5d5576df5bf0218ad63f13c966463a83` |
| `EMFA_M.typ` | 179389 | `e4a69cd3fd9d54d653053a9267736650d4cd27d53daaf85224093af99e9c84df` |
| `EMFA_M_repro.zip` | 2477982 | `983710ecc871865442ee471a90b6f211ae6646d3e93f3e75fc3473d31f114cf1` |
| `EMFA_U.typ` | 80883 | `6ec057c65c1bc88f9ffcd9aabb812155fdbd1abf2db7d0f4d38b9a0dd4bad318` |
| `EMFA_exact.py` | 9128 | `135dbd7c2fde734c8dbd28c8fcfc876395cafba2a2a13d62685a0f5b8fb6d7a9` |
| `EMFA_verify.py` | 16248 | `efadf762923b29a17f4b55d557eccfaa1811e2e5722f6d154481447cab44a154` |
| `README_zh.md` | 4699 | `81c26b8a867dc394d319a83b9ebd95edab4de64ec224bad2fc5589a2b9fcfad6` |

**Windows replay.** Local execution used Windows CPython 3.12.7 with assertions, isolated imports, UTF-8 and bytecode writing disabled. The two zip files are flat and have no duplicate paths. CRC and all internal SHA-256 entries (41 in M and 24 in J) match. The three M-bundle Typst sources and the J-bundle J source are byte-identical to the separately fetched ones. The verifier extracts only the required files in a new temporary directory under the workspace for each mathematical program. It obtains the test plan by reading the immutable original wrappers and verifies coverage of all `verify_*.py` programs. The old A scripts are also run on their built-in cases, checking successful exit and nonempty output, **not** asserting equality to a nonexistent external receipt.

The original `check_bundle.py` wrappers do **not** pass unmodified on this Windows installation: the first regenerated M and J JSON files differ in LF/CRLF transport (`bounds_checks.json` and `verification.json`); `verify_structure.py` also uses the POSIX-only `resource` module. This is not a pass of the native wrappers. Run `python -IB -X utf8 repro/check_sources.py --native-diagnostic` to inspect this separately. The official offline replay here uses `repro/platform_io.py` in the isolated child: LF for text writes and stdout, including the matrix-certificate child, and an `os.times` adapter only for child timing. It does not edit the original code, expected JSON, predicates, thresholds or assertions. The timing/host receipts are not expected to be byte-reproducible.

All **15 mathematical results** (9 M and 6 J) were regenerated with this transport and matched the archived bytes, not merely the text “PASS”. `stages/M0_replay.json` gives the program names, output files, counts and hashes. The total **3,938,338** counts the supplier's check calls; these are neither independent samples nor a proof of an infinite reduction. The new audit and adversarial tests are separate.

**Graph and review coverage.** `stages/M0_dependency_graph.md` and `.json` cover 41 U, 32 E, 87 M and 58 J numbered sections, four front matters, all 4,138 nonblank physical lines and 123 printed statement and proof anchors. The DAG separates definitions, local proof units and completing sections. It is curated at proof-unit resolution; a line address inherits its scope, not a claim of automated inference of formula-level dependencies. Independent line-range referee notes and the correction register below supply the semantics. The graph checker tests coverage, acyclicity, numbering, source line digests and selected inclusions and exclusions of hard premises. It does not certify mathematical truth.
