"""Stage 22 V2 reproducibility master dossier and evidence ledger generator.

Self-contained zero-GPU, zero-network, zero-Lean package exclusively owned under
``research/stage22_repro_manifest/``. Never modifies frozen Stage 22 Phase-1
artifacts, historical stages, or sealed ``blind64`` inputs.
"""

from __future__ import annotations

SPEC_ID = "EMFF-S22-REPRO-MANIFEST-V2-DRAFT"
SCHEMA_VERSION = "stage22_evidence_v2_draft_schema_v1"
PACKAGE_RELPATH = "research/stage22_repro_manifest"

BLIND64_STATUS_LOCK = "SEALED_UNTOUCHED"
E1_STATUS_LOCK = "HOLD_E1"
CONFIRM32_STATUS_LOCK = "SPENT"
DOT58_ANCHOR_VERDICT = (
    "GO_WAVE0_CODE_AND_CLOUD_LEAN_CI / HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND"
)
BASELINE_VERIFIED_LEAN_PUBLIC_COUNT = 177

ALLOWED_STATUSES = (
    "OBSERVED",
    "DERIVED",
    "FORMALLY_PROVED",
    "CI_RUN_RECORDED_NO_INREPO_CERT",
    "CODE_VERIFIED",
    "PENDING_WAVE_B",
    "PENDING_CLOUD_CI",
)

PENDING_STATUSES = (
    "PENDING_WAVE_B",
    "PENDING_CLOUD_CI",
)

PHASE1_RECEIPT_DIRS = (
    "research/stage22_host_1a/results",
    "research/stage22_host_1a_compact/results",
    "research/stage22_phys_1b/results",
    "research/stage22_bcont_1c/results",
)

C63_ARCHIVE_FILES = (
    "research/stage22_r2_audit/c63_negative_control_receipts/c63_negative_control_summary.json",
    "research/stage22_r2_audit/c63_negative_control_receipts/c63_a_s1_sanitized.json",
    "research/stage22_r2_audit/c63_negative_control_receipts/c63_a_d0r_sanitized.json",
    "research/stage22_c63_forensics/c63_forensics_report.json",
    "research/stage22_c63_forensics/c63_matched_root_fixture.json",
)

FROZEN_HISTORICAL_DIRS = (
    "research/stage22_evidence",
    "research/stage22_host_1a",
    "research/stage22_host_1a_compact",
    "research/stage22_phys_1b",
    "research/stage22_bcont_1c",
    "research/stage22_r2",
    "publication/stage22_paper_a_theory",
    "publication/stage22_paper_b_hardware",
    "publication/stage22_omnibus",
    "publication/stage22_review",
)

WAVE0_AND_Q_MODULE_SPECS = (
    ("W01", "research/stage22_host_1a_v2", "Track 1A Stack v2 pure-TF harness"),
    ("W02", "research/stage22_codecs_v2", "Signed-decimal codecs v2 & SUFFIX-CANON-v1"),
    ("W03", "research/stage22_phys_1b_v2", "Hardened 1B-T v2 frontend, GLRT & HOL"),
    ("W04", "research/stage22_phys_1b/formal", "Additive Stage22_CFO_Unwrap Lean module (pending Cloud CI)"),
    ("W05", "research/stage22_bcont_1c_v2", "Track 1C-Conjugation v2 (BD-Orth-ConstNorm, I1-I6, confirm128)"),
    ("W06", "research/stage21_realrf_v2", "Real-RF PB-v2 replay & LV5-ANG-v1 coax protocol spec"),
    ("W07a", "research/stage22_crossarch", "S5 pure-attention Qwen2.5-3B cross-arch control"),
    ("W07b", "research/stage22_track1d", "Track 1D open-spec NL+RF pilot & RuleHost Row-0 baseline"),
    ("W08", "research/stage22_l4_engine", "M14 parity-gated L4 engine & Wave-B Q0-Q7 planner"),
    ("W09", "publication/stage22_review_v31", "Fail-closed cross-paper verifier v3.1 & baseline audit"),
    ("W10", "research/stage22_r2_audit", "SPLIT_REGISTRY_V2, 8-fixture poison pills & c63 archive"),
    ("Q12", "research/stage22_stats_v2", "Non-zero-margin inference, Beta-Binomial & confirm128 power sim"),
    ("Q14", "research/stage22_parity_strict", "Strict batch-grad, clip-order, EMA & SwiGLU dtype-exit suite"),
    ("Q15", "research/stage22_c63_forensics", "c63 frequency/prompt-prior forensics & matched-root fixture"),
    ("Q16", "publication/stage22_paper_a_v2", "Paper A v2 formal manuscript (Cloud-CI-only Lean)"),
    ("Q17", "publication/stage22_paper_b_v2", "Paper B v2 real-RF audit manuscript & LV5-ANG-v1 spec"),
    ("Q18", "publication/stage22_companion_note", "Decoupled Stage12Math.C1..C5 companion theory note"),
    ("Q19", "publication/stage22_main_ml_v2", "Main ML Paper v2 skeleton & provenance ledger"),
    ("Q20", "research/stage23_nextgen_proto", "Stage 23 BiPrefix-GDN-v1 & Track 1C-Raw Karatsuba prototype"),
    ("Q21", "research/stage22_waveb_runner", "Fail-closed Wave-B L4 orchestrator & E1 six-package bundler"),
    ("Q25", "research/stage22_dot59_packet", "Dot #59 Wave-B GPU pre-flight packet generator"),
    ("Q27", "publication/stage22_portfolio_build", "Zero-overlap 4-manuscript LaTeX compile & audit harness"),
    ("Q29", "research/stage22_formal_sync", "Static Lean 4.36.0 theorem map synchronizer & CI gate"),
    ("Q30", "research/stage22_cu_governor", "L4 VRAM/Roofline/CU governor & Colab watchdog"),
)

MISSING_OR_EXTERNAL_SLOTS = (
    ("Q11", "glrt_calibration_table.json", "GLRT tail & overlapping-bin calibration table"),
    ("Q13", "ticket_v2", "Machine Ticket v2 & downstream launch-ticket non-issuance assertions"),
    ("Q22", "cross_slot_audit", "Cross-slot integration test log"),
)
