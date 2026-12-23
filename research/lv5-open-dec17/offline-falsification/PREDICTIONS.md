# Locked synthetic outcomes
- Good native: PANEL_PASS; all 12 held-out calls per reader correct, all four reference swaps, four source swaps and four no-match decisions correct. Exact claim only on this panel.
- Native ignores source evidence: NATIVE_USE_FAILURE_ON_PANEL; raw/selected/native 12/12/8 correct; native no-match and observable reference-switch behavior intact, source never switches.
- Sealed-state erasure: RETENTION_COLLISION; raw/selected/native 12/8/8. Conflicting truth witnesses must share actual canonical E, allowed context, and late reference. Distinct ledger IDs are unavailable to reader.
- Information present but chosen reader weak: UNRESOLVED_READOUT, same scores as erasure but no verified collision. Re-run same snapshots with a strong independently specified reader: NATIVE_USE_FAILURE_ON_PANEL.
- Reused origin under different visible IDs: LEDGER_REJECT. Also reject extra raw access, mutable snapshot, missing case and order imbalance prior to verdict.
- No eligible confirm root: NO_COVERAGE, no native calls for that split. One eligible confirm root: INSUFFICIENT_SUPPORT under this predeclared design.
- Two eligible confirm roots at one nuisance level only: INSUFFICIENT_NUISANCE_COVERAGE.
