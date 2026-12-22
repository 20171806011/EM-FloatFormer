# R304 Gate 1 Audit & Cloud CI Report (FAIL)

- **Timestamp (UTC)**: 2026-12-22T06:16:25Z
- **Authoring Root**: `C:\Users\李则徐\.gemini\antigravity\scratch\r304_formalization_and_papers`
- **Worktree Root**: `C:\Users\李则徐\.gemini\antigravity\scratch\EM-FloatFormer-r304-formalization`

## Static Pre-Flight, LaTeX & Cross-Deliverable Audit Summary

### [PASS] Lean Static Pre-Flight
- Checked 6 .lean files for UTF-8 no-BOM, forbidden tokens, and minimal imports.
- All 47 §4.5 Lean symbols verified verbatim in their modules.
- R304S79/AxiomAudit.lean covers all 26 §4.5 theorems.
- Byte-for-byte mirror parity confirmed across 10 files in lean4/.
- CI workflow present and valid: .github/workflows/r304-lean-and-audit.yml

### [PASS] LaTeX Build & Parity
- paper1_cap_core: 2-pass pdflatex OK (PDF 636968 bytes, sha256=db22cc337ab1ec8a..., overfull>10pt=0)
- Parity OK: paper1_cap_core/main.tex (110373 bytes, sha256=2de3cf1b2370...)
- Parity OK: paper1_cap_core/main.pdf (636968 bytes, sha256=3f4f2c786a63...)
- paper2_analytical: 2-pass pdflatex OK (PDF 587148 bytes, sha256=a40587a99603ead0..., overfull>10pt=0)
- Parity OK: paper2_analytical/main.tex (85334 bytes, sha256=420c26adbd0b...)
- Parity OK: paper2_analytical/main.pdf (587148 bytes, sha256=5a8cc5afda5b...)

### [PASS] Cross-Deliverable Consistency
- All 4 `R304S79.*` citations in Paper 1 exist verbatim in `.lean` sources.
- All 13 archive constants & SHA-256 digests verified against archive and Papers 1 & 2.

## Cloud CI Run Details

- **CI Exit Code**: `1`

## Static Pre-Flight, LaTeX & Cross-Deliverable Audit Summary

### [FAIL] Cloud CI Axiom Audit Log
- Forbidden axiom `sorryAx` detected in CI log!
- Forbidden axiom `Lean.ofReduceBool` detected in CI log!
- Forbidden axiom `Lean.trustCompiler` detected in CI log!
