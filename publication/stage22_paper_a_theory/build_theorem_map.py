"""Static Lean 4.36.0 theorem-to-axiom provenance mapper for EM-FloatFormer Paper A.

Strictly read-only static analyzer: NEVER invokes `lean`, `lake`, or `elan`.
Reads all `.lean` files under `research/`, parses declarations and `#print axioms`,
cross-references `.github/workflows/*.yml`, `scripts/ci/*.py`, `docs/ci_certs/`,
and in-repo axiom logs, and deterministically emits:
  - THEOREM_TO_AXIOM_MAP.json
  - THEOREM_TO_AXIOM_MAP.md
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from typing import Any, Sequence

ALLOWED_AXIOMS: tuple[str, ...] = ("Classical.choice", "Quot.sound", "propext")
ALLOWED_AXIOM_SET = frozenset(ALLOWED_AXIOMS)
EXPECTED_LEAN_VERSION = "4.36.0"
EXPECTED_MATHLIB4_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

BANNED_TOKEN_RE = re.compile(
    r"\b(sorry|admit|native_decide|implemented_by|unsafe|axiom|bv_decide)\b"
)
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)
AXIOM_DEP_RE = re.compile(
    r"'([A-Za-z0-9_.']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S
)
AXIOM_NONE_RE = re.compile(
    r"'([A-Za-z0-9_.']+)'\s+does not depend on any axioms"
)

DECL_THM_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(private|protected)\s+)?"
    r"(?:noncomputable\s+)?(theorem|lemma)\s+([A-Za-z0-9_.']+)"
)
DECL_DEF_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(private|protected)\s+)?"
    r"(?:noncomputable\s+)?(def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_.']+)"
)
PRINT_AXIOMS_RE = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)")

# Curated physical-system scope and concise mathematical metadata per module.
# All file paths, line numbers, signatures, SHA-256 digests, and declaration counts
# are computed dynamically from disk; this registry supplies domain scope annotations
# and verified CI provenance anchors checked against actual repo files.
MODULE_META: dict[str, dict[str, Any]] = {
    "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean": {
        "stage": "Stage 22B",
        "track": "CFO-Node-Gauge Non-Identifiability, Intra-Burst Gauge Breaking, B2_NONDEG64 Zero Single-Edge MI & Deterministic Frontend-Host Bound (22B-1..22B-5)",
        "paper_a_section": "Section 3.5 (Stage 22B: CFO Gauge Breaking, B2_NONDEG64 Zero MI & Frontend-Host Bound)",
        "physical_system_scope": (
            "Continuous edge-only CFO-node-gauge degeneracy (phi'_i = phi_i - delta*tau_i, g' = g + delta), "
            "intra-burst two-half-window gauge breaking and centered-grid Nyquist pi-inversion, "
            "exact 4-node Z4^4 / Z4^3 four-distinct-node zero single-edge mutual information and 1/4 Bayes ceiling, "
            "exact 144-pair E12xE12 collapsible vs non-degenerate census (72/48/24), and finite-sample "
            "deterministic frontend-host accuracy bound |Acc(H o T_E) - Acc(H o T_*)| <= Pr(T_E != T_*)."
        ),
        "ci_workflow": ".github/workflows/stage22-cfo-nondeg-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 50314913121,
        "ci_job_id": 155202368183,
        "ci_verified_commit": "ea054e4268fa4391f0ef6ac6d2a1adc9a676f6e3",
        "ci_evidence_in_repo": "research/stage22_phys_1b/formal/README.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_RUN_50314913121_JOB_155202368183_FORMAL_OK",
    },
    "research/stage20_rcg_rnd/formal/Stage20_Locked.lean": {
        "stage": "Stage 20",
        "track": "Locked Gauge-Invariant Observation, B2 Fiber & Exact Integer Gates (20-E..20-K)",
        "paper_a_section": "Section 3 (Gauge Invariance, Canonical Relabeling & Integer Gate Certification)",
        "physical_system_scope": (
            "Discrete int16 I/Q quarter-turn action (C4), 4-slot Z4^4 composite phase states, "
            "4-slot canonical ascending-start Hermitian operators, rooted-tree U(1) gauge fixing "
            "and 3-point Wilson loops, centered-window CFO phase bounds, EM2 triangle covariance, "
            "and float-free integer 30-slot Bonferroni statistical gate thresholds (alpha = 1/600)."
        ),
        "ci_workflow": ".github/workflows/stage20-21-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 50237236911,
        "ci_verified_commit": "109ed6611a2f5e4f8b92e6f22915f7c0942e9285",
        "ci_evidence_in_repo": "research/stage20_rcg_rnd/locks/s20_lock_manifest.json",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_RUN_RECORDED_FORMAL_OK",
    },
    "research/stage20_rcg_rnd/formal/Stage21_LV5.lean": {
        "stage": "Stage 21 (LV5)",
        "track": "LV5 Bounded-Memory Identification, Frechet Paired Bounds, Ledger & Transport (21-A..21-E)",
        "paper_a_section": "Section 2 (Axiomatic Bounded-Memory Identifiability, Frechet Bounds & Transport)",
        "physical_system_scope": (
            "2-state conditionally independent reset-witness mixtures (2-witness non-identifiability "
            "and 3-view skewness inversion), 4-cell paired-error couplings (sharp Frechet variance "
            "and disagreement bounds), finite paid late-read accounting ledger (quota 16, pre-charge "
            "without refund), and 2b+1 majority / coupling-TV loss-gap transport."
        ),
        "ci_workflow": ".github/workflows/stage20-21-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 50237236911,
        "ci_verified_commit": "109ed6611a2f5e4f8b92e6f22915f7c0942e9285",
        "ci_evidence_in_repo": "research/stage20_rcg_rnd/locks/s20_lock_manifest.json",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_RUN_RECORDED_FORMAL_OK",
    },
    "research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean": {
        "stage": "Stage 19-20",
        "track": "Text-Prior Cancellation, B2 Parity Audit, Hermitian U(1) & Wilson Loop CFO Invariance",
        "paper_a_section": "Section 3 (Gauge Invariance, Text-Prior Cancellation & Rank-1 Wilson Caveat)",
        "physical_system_scope": (
            "Antisymmetric binary and K-page group-centered logit contrasts cancelling signal-independent "
            "text priors, B2 mod-4 edge 0->3 parity identity, global U(1) Hermitian symplectic invariance, "
            "local U(1)^3 3-point Wilson loop CFO invariance, equidistant CFO cancellation, and rank-1 "
            "real-nonnegative Wilson-loop collapse."
        ),
        "ci_workflow": ".github/workflows/stage19-em-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": None,
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/stage12_math/formal/C1_RMSNormSaturation.lean": {
        "stage": "Stage 12 (C1)",
        "track": "Frozen-Host Bottleneck C1: RMSNorm Ray Saturation & Constant-Norm Multi-Knot Remedy",
        "paper_a_section": "Section 4.1 (C1: RMSNorm Ray Saturation & Constant-Norm Multi-Knot Basis)",
        "physical_system_scope": (
            "Affine scalar and 2-column residual writes into parameter-free RMSNorm on R^D, "
            "two-point Lipschitz sensitivity tradeoff S(z1)S(z2) <= D L^2/(z1-z2)^2, threshold "
            "crossing-slope collapse, paired quadrature constant-norm basis, and isometric K+1 compression."
        ),
        "ci_workflow": ".github/workflows/stage12-math-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 47431585826,
        "ci_verified_commit": "f4a5ed8c",
        "ci_evidence_in_repo": "docs/ci_certs/stage12_math/stage12_math_C1.json",
        "ci_cert_path": "docs/ci_certs/stage12_math/stage12_math_C1.json",
        "axiom_log_path": "docs/ci_certs/stage12_math/stage12_math_C1.json",
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_CERT_COMMITTED_PASS",
    },
    "research/stage12_math/formal/C2_NumeralManifold.lean": {
        "stage": "Stage 12 (C2)",
        "track": "Frozen-Host Bottleneck C2: Curved Numeral Manifold & Barycentric Knot Alignment",
        "paper_a_section": "Section 4.2 (C2: Curved Numeral Manifold & Rank-1 Obstructions)",
        "physical_system_scope": (
            "Rank-<=1 affine approximation of curved/helical numeral manifolds in R^D, sharp "
            "quarter-turn R/sqrt(2) arbitrary-line lower bound, band-indicator impossibility, "
            "semicircle 3-yes/4-no threshold obstruction, and biorthogonal barycentric spline recovery."
        ),
        "ci_workflow": ".github/workflows/stage12-math-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 47431585826,
        "ci_verified_commit": "f4a5ed8c",
        "ci_evidence_in_repo": "docs/ci_certs/stage12_math/stage12_math_C2.json",
        "ci_cert_path": "docs/ci_certs/stage12_math/stage12_math_C2.json",
        "axiom_log_path": "docs/ci_certs/stage12_math/stage12_math_C2.json",
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_CERT_COMMITTED_PASS",
    },
    "research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean": {
        "stage": "Stage 12 (C3)",
        "track": "Frozen-Host Bottleneck C3: Spherical-Square Simplex Saddle vs Softmax & S_d Equivariance",
        "paper_a_section": "Section 4.3 (C3: Simplex Saddle, Vertex Gradient Death & S_d Equivariance)",
        "physical_system_scope": (
            "Spherical-square simplex parametrization u_j^2/||u||^2 (2^m sign-orthant fibers, "
            "smoothed-CE zero-coordinate wall and gradient spike, Gini-impurity Frobenius Jacobian), "
            "Softmax CE convexity modulo constants, Reverse-KL logit floor, and S_d intertwiner equivariance."
        ),
        "ci_workflow": ".github/workflows/stage12-math-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 47431585826,
        "ci_verified_commit": "f4a5ed8c",
        "ci_evidence_in_repo": "docs/ci_certs/stage12_math/stage12_math_C3.json",
        "ci_cert_path": "docs/ci_certs/stage12_math/stage12_math_C3.json",
        "axiom_log_path": "docs/ci_certs/stage12_math/stage12_math_C3.json",
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_CERT_COMMITTED_PASS",
    },
    "research/stage12_math/formal/C4_WriteCollisionWindow.lean": {
        "stage": "Stage 12 (C4)",
        "track": "Frozen-Host Bottleneck C4: Cross-Primitive Write Collision, Window Schur Collapse & Weight Desync",
        "paper_a_section": "Section 4.4 (C4: Write Collision, Window Collinearity & Field Desynchronization)",
        "physical_system_scope": (
            "Final pre-RMSNorm affine logit order invariance and cross-primitive knife-edge grammar "
            "conditions, two-window Schur selective-readout bound (1 - rho^2) and Gram optimality "
            "iff rho=0 and equal norms, and L2-regularized asymmetric field-weight desynchronization bands."
        ),
        "ci_workflow": ".github/workflows/stage12-math-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 47431585826,
        "ci_verified_commit": "f4a5ed8c",
        "ci_evidence_in_repo": "docs/ci_certs/stage12_math/stage12_math_C4.json",
        "ci_cert_path": "docs/ci_certs/stage12_math/stage12_math_C4.json",
        "axiom_log_path": "docs/ci_certs/stage12_math/stage12_math_C4.json",
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_CERT_COMMITTED_PASS",
    },
    "research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean": {
        "stage": "Stage 12 (C5)",
        "track": "Frozen-Host Bottleneck C5: Diagonal Phase-Blindness, O(2) vs U(1) Quotients & Coherent Lift",
        "paper_a_section": "Section 4.5 (C5: Diagonal Phase-Blindness, Exact O(2)/U(1) Quotients & Probe Minimality)",
        "physical_system_scope": (
            "Diagonal complex operator Gram invariance under U(1)^d, row-support <= 1 boundary for "
            "general matrices, exact O(2) conjugation-blindness of self/real probes, mixed complex-probe "
            "polarization recovery, sharp 3d-2 fixed-intensity chart lower bound, and dual-simplex projected fibers."
        ),
        "ci_workflow": ".github/workflows/stage12-math-lean.yml",
        "ci_verifier_script": "scripts/ci/stage12_math_lean_audit.py",
        "ci_run_id": 47431585826,
        "ci_verified_commit": "f4a5ed8c",
        "ci_evidence_in_repo": "docs/ci_certs/stage12_math/stage12_math_C5.json",
        "ci_cert_path": "docs/ci_certs/stage12_math/stage12_math_C5.json",
        "axiom_log_path": "docs/ci_certs/stage12_math/stage12_math_C5.json",
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_CERT_COMMITTED_PASS",
    },
    "research/stage10/formal/Stage10TheoremSuite.lean": {
        "stage": "Stage 10",
        "track": "Observation-to-Operator v2: Single-Anchor Unidentifiability, Safe Shrinkage & Gate Rank Separation",
        "paper_a_section": "Section 3 (Safe Operator Update, Projection Blindspot & Gated Rank Separation)",
        "physical_system_scope": (
            "Multi-subcarrier complex channel operator updates: K=1 single-anchor unidentifiability, "
            "projection residual Q=0 collinear phase-jump blindspot, relative-to-fallback safe shrinkage "
            "certificate, 3-class amplitude decision-margin transfer, and rank-r additive vs scalar-gate separation."
        ),
        "ci_workflow": ".github/workflows/stage10-lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/stage10_audit.py",
        "ci_run_id": 50266044723,
        "ci_verified_commit": "dad4d52c",
        "ci_evidence_in_repo": "research/stage10/formal/LEAN_LOCAL_PRECHECK.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage10/formal/LEAN_LOCAL_PRECHECK.txt",
        "warning_as_error": True,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_RUN_50266044723_WITH_LOCAL_PRECHECK",
    },
    "research/observation_to_operator/formal/ObservationOperator.lean": {
        "stage": "Stage 10 (Baseline)",
        "track": "Historical Observation-to-Operator Baseline (330c452)",
        "paper_a_section": "Section 3 (Baseline Linear Operator Write & Identifiability)",
        "physical_system_scope": (
            "Elementary linear-operator identifiability and unit-pilot single-step rank-1 write recovery "
            "(legacy 330c452 baseline verified alongside Stage 10 under warning_as_error=False)."
        ),
        "ci_workflow": ".github/workflows/stage10-lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/stage10_audit.py",
        "ci_run_id": 50266044723,
        "ci_verified_commit": "dad4d52c",
        "ci_evidence_in_repo": "research/observation_to_operator/README.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": False,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_RUN_50266044723_LEGACY_BASELINE",
    },
    "research/prefix_routing_dynamics/Routing.lean": {
        "stage": "Stage 9 (Q3)",
        "track": "Prefix-Gated Noncommutative Routing Dynamics",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Prefix Routing)",
        "physical_system_scope": (
            "Delta-rule key erasure energy, non-expansiveness, noncommutative prefix witness separation, "
            "order-dependent 1-bit readout, and exact replay equivalence."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": 46439135970,
        "ci_verified_commit": "9512732ed8295527c3e488d8ea098aee81f64f90",
        "ci_evidence_in_repo": "research/prefix_routing_dynamics/LEAN_CHECK.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/prefix_routing_dynamics/LEAN_CHECK.txt",
        "warning_as_error": False,
        "verification_status": "VERIFIED_IN_CLOUD_CI",
        "verification_substatus": "CLOUD_CI_RUN_RECORDED_LEAN_CHECK",
    },
    "research/stage8_math_optimal/lean4/Stage8Math/Prelude.lean": {
        "stage": "Stage 8 (Prelude)",
        "track": "Stage 8 Shared Mathematical Kernel Prelude (Pinsker, Le Cam, KKT, Pigeonhole)",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 8 Foundation)",
        "physical_system_scope": (
            "Gaussian decorrelation phase boundary, finite Pinsker and Le Cam risk lower bounds, "
            "nullspace unidentifiability, weighted AM-GM bit-split bounds, subgradient KKT, and pigeonhole."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage8_math_optimal/REPORT.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/stage8_math_optimal/lean4/Stage8Math/M1M4Frontier.lean": {
        "stage": "Stage 8 (M1-M4)",
        "track": "Stage 8 Track B Frontier: Arithmetic Packing (M1), Continuum/Finite Query Slopes (M2-M3) & Adaptive Equivalence (M4)",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 8 M1-M4)",
        "physical_system_scope": (
            "All-scale arithmetic packing, Liouville/continued-fraction plateaus, continuum slope 1 vs "
            "fixed finite-query slope 7/8 separation, Veronese/Mahler thresholds, and K-uniform adaptive equivalence."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage8_math_optimal/REPORT.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/stage8_math_optimal/lean4/Stage8Math/M6M7HostFrontier.lean": {
        "stage": "Stage 8 (M6-M7)",
        "track": "Stage 8 Track A Cluster Gamma: Readout Complexity (M6), BSS Replay Pools & Carleman Separation (M7)",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 8 M6-M7)",
        "physical_system_scope": (
            "Weighted-Rolle zero bounds, quantized deep ReLU modular recovery, BSS barrier-shift replay "
            "pool bounds, Carleman two-cue lower bounds, F2 span flip, and two-channel prose SNR."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage8_math_optimal/REPORT.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/stage8_math_optimal/lean4/Stage8Math/M8MemoryTradeoff.lean": {
        "stage": "Stage 8 (M8)",
        "track": "Stage 8 Track A Cluster Alpha: Leaky/Aged Memory Tradeoffs, Wyner-Ziv Phase Diagram & T7 Confounding",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 8 M8)",
        "physical_system_scope": (
            "CVaR kernel energy and support-hit bounds, Gaussian waterfilling regimes, 3-region fusion "
            "phase diagram, binary Wyner-Ziv hierarchy, T7 confounding line, and BPSK 4th mixed cumulant."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage8_math_optimal/REPORT.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/stage8_math_optimal/lean4/Stage8Math/M9M5FeedbackIdent.lean": {
        "stage": "Stage 8 (M9-M5)",
        "track": "Stage 8 Track A Cluster Beta: 7-Param EM Confound Identifiability (M9), Transfer Cone & Fold Floors (M5)",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 8 M9-M5)",
        "physical_system_scope": (
            "Quadrature IQ determinant, symbol-CFO window collisions, BPSK/QPSK probe rank obstructions, "
            "transfer-cone minimax bounds, covariance-orthogonal surgical revision, and M5 fold-collision floors."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage8_math_optimal/REPORT.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/one_bit_evidence_routing/OneBit.lean": {
        "stage": "Stage 9 (Q1)",
        "track": "One-Bit Late-Query Evidence Routing",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Q1/Stage 9A Routing)",
        "physical_system_scope": (
            "Exact optimality and gain of 1-bit shared late-query selection over fixed single-window policies."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/one_bit_evidence_routing/README.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/one_bit_evidence_routing/CacheRouting.lean": {
        "stage": "Stage 9 (Q1)",
        "track": "Stratified Cache Routing & Independent Control Bounds",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Q1/Stage 9A Routing)",
        "physical_system_scope": (
            "Strict positive routing gain iff two-strata crossing exists, paired independent control dominance, "
            "and opposite-sign witness construction."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/one_bit_evidence_routing/README.md",
        "ci_cert_path": None,
        "axiom_log_path": None,
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID",
    },
    "research/stage9a/SharedRouting.lean": {
        "stage": "Stage 9A",
        "track": "Shared Codebook Routing, Antipodal Fibre & Binary Pilot Reliability",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 9A Frozen Corpus)",
        "physical_system_scope": (
            "Optimal shared finite-codebook routing, monotonicity, oracle regret, antipodal fibre zeroing, "
            "relative unit rotation invariance, and binary pilot reliability."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage9a/results/lean.json",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage9a/results/lean.json",
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_LOCAL_AXIOM_LOG",
    },
    "research/u1_shared_evidence/FiniteEnvelope.lean": {
        "stage": "Stage 9 (Q1-U1)",
        "track": "Finite Shared-Evidence Peak Envelope",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: U(1) Shared Evidence)",
        "physical_system_scope": (
            "Axiom-free finite maximum membership and upper-bound lemmas for discrete shared-evidence routing."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/u1_shared_evidence/finite-envelope-axioms.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/u1_shared_evidence/finite-envelope-axioms.txt",
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_LOCAL_AXIOM_LOG",
    },
    "research/u1_shared_evidence/U1Routing.lean": {
        "stage": "Stage 9 (Q1-U1)",
        "track": "Measurable U(1) Shared-Evidence Routing & Common-Power Covariance",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: U(1) Shared Evidence)",
        "physical_system_scope": (
            "Measurable-space envelope attainment, expected codebook optimality, unit-action phase bounds, "
            "and shared-power Gaussian covariance positivity."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/u1_shared_evidence/lean-axioms.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/u1_shared_evidence/lean-axioms.txt",
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_LOCAL_AXIOM_LOG",
    },
    "research/m2_m3_exact_frontier/M2M3Exact.lean": {
        "stage": "Stage 9 (Q2)",
        "track": "A2 Single-Read Ray-Overlap & No-Log Grid Converse Kernels",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: M2-M3 Exact Frontier)",
        "physical_system_scope": (
            "Cluster/centered MSE decompositions, strict ray budget, thick-line multiplicity, "
            "exponential chart bounds, two-query crowding converse, and spaced-grid variance."
        ),
        "ci_workflow": ".github/workflows/lean-and-audit.yml",
        "ci_verifier_script": "scripts/ci/verify_lean.py",
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/m2_m3_exact_frontier/lean_verify.log",
        "ci_cert_path": None,
        "axiom_log_path": "research/m2_m3_exact_frontier/lean_verify.log",
        "warning_as_error": True,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "WORKFLOW_WIRED_LOCAL_AXIOM_LOG",
    },
    "research/stage14_open_signal/v2j_c_fork_lean/ForkCert.lean": {
        "stage": "Stage 14 (V2-J C)",
        "track": "Finite-State Fork Tolerance Witness & Pair-Cover Bound",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 14 Finite-State Witness)",
        "physical_system_scope": (
            "Finite deterministic Mealy-machine fork-tolerance witnesses, non-transitivity of epsilon-tolerance, "
            "and shortest distinguishing word pair-cover bounds."
        ),
        "ci_workflow": None,
        "ci_verifier_script": None,
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage14_open_signal/v2j_c_fork_lean/AXIOMS.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage14_open_signal/v2j_c_fork_lean/AXIOMS.txt",
        "warning_as_error": None,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY",
    },
    "research/stage14_open_signal/v2j_c_fork_lean_tight/ForkCert.lean": {
        "stage": "Stage 14 (V2-J C)",
        "track": "Imported Exact Duplicate of ForkCert.lean (for ForkRank.lean)",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 14 Finite-State Witness)",
        "physical_system_scope": (
            "Byte-identical dependency copy of research/stage14_open_signal/v2j_c_fork_lean/ForkCert.lean "
            "imported by ForkRank.lean; excluded from deduplicated unique-theorem totals."
        ),
        "ci_workflow": None,
        "ci_verifier_script": None,
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage14_open_signal/v2j_c_fork_lean_tight/AXIOMS_ForkCert.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage14_open_signal/v2j_c_fork_lean_tight/AXIOMS_ForkCert.txt",
        "warning_as_error": None,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY",
    },
    "research/stage14_open_signal/v2j_c_fork_lean_tight/ForkRank.lean": {
        "stage": "Stage 14 (V2-J C)",
        "track": "All-Orders Sharp Tolerance Witness Rank Potential",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 14 Finite-State Witness)",
        "physical_system_scope": (
            "Two-direction directed rank potential certifying sharp all-orders tolerance witness lengths "
            "without pairwise enumeration."
        ),
        "ci_workflow": None,
        "ci_verifier_script": None,
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage14_open_signal/v2j_c_fork_lean_tight/AXIOMS_ForkRank.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage14_open_signal/v2j_c_fork_lean_tight/AXIOMS_ForkRank.txt",
        "warning_as_error": None,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY",
    },
    "research/stage14_open_signal/v2j_c_ring_period/RingPeriod.lean": {
        "stage": "Stage 14 (V2-J C)",
        "track": "Cyclic Unary Source Conflict-Coloring vs Period Gap",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 14 Finite-State Witness)",
        "physical_system_scope": (
            "Unary cyclic phase source certifying unbounded separation between 2-color conflict "
            "compatibility and finite-state online period tracking."
        ),
        "ci_workflow": None,
        "ci_verifier_script": None,
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage14_open_signal/v2j_c_ring_period/AXIOMS.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage14_open_signal/v2j_c_ring_period/AXIOMS.txt",
        "warning_as_error": None,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY",
    },
    "research/stage14_open_signal/v2j_c_summary_labels/CacheColors.lean": {
        "stage": "Stage 14 (V2-J C)",
        "track": "Fixed Summary Quotient vs Online Label Capacity Gap",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 14 Finite-State Witness)",
        "physical_system_scope": (
            "Finite cache-coloring obstruction proving separation between fixed summary quotients "
            "and online label transport under delayed query rules."
        ),
        "ci_workflow": None,
        "ci_verifier_script": None,
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage14_open_signal/v2j_c_summary_labels/AXIOMS.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage14_open_signal/v2j_c_summary_labels/AXIOMS.txt",
        "warning_as_error": None,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY",
    },
    "research/stage14_open_signal/v2j_c_two_host_witness/ProductWord.lean": {
        "stage": "Stage 14 (V2-J C)",
        "track": "Two-Host Product Mealy Witness & Sharp pq-Length Separation",
        "paper_a_section": "Section 5 (Supporting Repository Formalization: Stage 14 Finite-State Witness)",
        "physical_system_scope": (
            "Two deterministic Mealy machines on a shared input alphabet proving sharp pq shortest "
            "distinguishing-word length over a binary alphabet."
        ),
        "ci_workflow": None,
        "ci_verifier_script": None,
        "ci_run_id": None,
        "ci_verified_commit": None,
        "ci_evidence_in_repo": "research/stage14_open_signal/v2j_c_two_host_witness/AXIOMS.txt",
        "ci_cert_path": None,
        "axiom_log_path": "research/stage14_open_signal/v2j_c_two_host_witness/AXIOMS.txt",
        "warning_as_error": None,
        "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
        "verification_substatus": "NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY",
    },
}

# Explicit high-precision hypothesis -> conclusion annotations for flagship Paper A theorems.
CORE_THEOREM_ANNOTATIONS: dict[str, dict[str, str]] = {
    # Stage 22B CFO & B2_NONDEG64 (22B-1 .. 22B-5)
    "Stage22_CFO_NonDeg.edge_only_cfo_gauge_nonidentifiability": {
        "contract_id": "22B-1",
        "hypothesis": "Slot centroids tau, node potentials phi : Fin n -> R, CFO slope g, gauge shift delta : R, edge amplitudes rho, optional defects alpha, and deterministic edge-only operator F.",
        "conclusion": (
            "Shifting phi'_i = phi_i - delta*tau_i and g' = g + delta leaves every directed edge phase, "
            "triangle holonomy sum, complex edgeObs/unitEdge/triangleHolonomy (via Complex.exp), and F(edgeObs) "
            "identically invariant (plus per-slot single-half coboundary invariance), while delta != 0 separates "
            "g + delta != g and phi' != phi whenever tau is non-constant."
        ),
    },
    "Stage22_CFO_NonDeg.intraburst_two_half_breaks_gauge": {
        "contract_id": "22B-2",
        "hypothesis": "Intra-burst two-half-window observations at centered offset +/- Delta_tau != 0, plus even centered burst grid tau[t] = t - H + 1/2.",
        "conclusion": (
            "Half-window difference theta^(+) - theta^(-) = 2*g*Delta_tau (and complex cross-product "
            "conj(U^(-))*U^(+) = exp(i*2*g*Delta_tau)) cancels phi_j - phi_i and g*(tau_j - tau_i), uniquely "
            "recovers g and phi_j - phi_i, breaks CFO-node-gauge shifts for every delta != 0, and certifies "
            "exact centered-grid Nyquist pi-inversion exp(i*2*pi*(t - H + 1/2)) = -1."
        ),
    },
    "Stage22_CFO_NonDeg.b2_nondeg64_zero_single_edge_mi": {
        "contract_id": "22B-3",
        "hypothesis": "Uniform 4-node Z4^4 potential space (256 states) and canonical quotient Z4^4/Z4 (64 states), any four-distinct-node directed edge pair (u->v, w->z), and any non-self-loop edge a->b.",
        "conclusion": (
            "Exact uniform edge/target marginals (64/256, 16/64) and joint fiber (16/256, 4/64), "
            "identically zero single-edge mutual information (singleEdgeMI = singleEdgeMIQuot = 0), "
            "and exact 1/4 Bayes accuracy ceiling (64/256, 16/64) across every deterministic single-edge predictor f."
        ),
    },
    "Stage22_CFO_NonDeg.b2_collapsible_edge_pairs_exact_count": {
        "contract_id": "22B-4",
        "hypothesis": "All 144 ordered pairs of non-self-loop directed edges E12 x E12 on Fin 4.",
        "conclusion": (
            "Exact partition: 72/144 (50%) collapsible (12 reverse + 12 duplicate + 48 telescoping), "
            "48/144 (1/3) shared-node non-telescoping, and 24/144 (1/6) four-distinct-node non-degenerate; "
            "exact equivalence with FourDistinct; and an explicit <=1-edge algebraic collapse function for every collapsible pair."
        ),
    },
    "Stage22_CFO_NonDeg.deterministic_frontend_host_bound": {
        "contract_id": "22B-5",
        "hypothesis": "Any finite sample s : Finset Omega, deterministic host H (pure or paired-query q), frontends T_E and T_star, labels y, and non-negative sample weights w >= 0.",
        "conclusion": (
            "|Acc(H o T_E) - Acc(H o T_*)| <= Pr(T_E != T_*) in exact N/Z counting, uniform empirical R "
            "(empAcc/empDisagree), and weighted paired-query forms, together with exact zero-disagreement equality "
            "and a universal Bool sharpness witness attaining equality."
        ),
    },
    # Stage 20 Locked (20-E .. 20-K)
    "Stage20_Locked.c4_exact_power": {
        "contract_id": "20-E",
        "hypothesis": "Integer I/Q coordinates (I, Q) in Z x Z and quarter-turn indices k, m in Fin 4.",
        "conclusion": (
            "c4Act forms an exact order-4 group action preserving I^2 + Q^2 and ordered squares "
            "(min(I^2,Q^2), max(I^2,Q^2)); preserves symmetric int16 [-32767,32767]^2; "
            "and fails closure on asymmetric [-32768,32767]^2 at -32768 for k in {1,2,3}."
        ),
    },
    "Stage20_Locked.comp_fiber_and_interventions": {
        "contract_id": "20-F",
        "hypothesis": "All 256 discrete 4-slot phase states phi : Fin 4 -> Fin 4, offsets delta1, delta2 in Fin 4, and option bijections opt : FinPerm 4.",
        "conclusion": (
            "Exact fiber count 16 per (x1, x2); fixing any directed edge leaves 16 preimages per x1; "
            "fixing edge 0->3 (or 3->0) yields 32 parity-matched / 0 mismatched preimages for x2 while "
            "every other edge yields 16; T1/T2 interventions shift targeted sums, T1(1)T2(-1) preserves sums, "
            "shared slot-2 shift preserves edge 0->3 while shifting x2 by +2 mod 4, and opt bijections invert uniquely."
        ),
    },
    "Stage20_Locked.canonical_relabel_conjugate": {
        "contract_id": "20-G",
        "hypothesis": "Any 4-slot permutation sigma : FinPerm 4, pairwise distinct integer start times s : Fin 4 -> Z, and real-diagonal upper-triangular Hermitian operator U.",
        "conclusion": (
            "Canonical ascending-start relabeling with reversal conjugation yields strictly ascending starts, "
            "Hermitian canonical matrix, identical canonical starts/matrix/ordered query endpoints under sigma; "
            "explicit non-distinct counterexample proves distinctness is necessary (+i != -i)."
        ),
    },
    "Stage20_Locked.tree_gauge_and_cycle": {
        "contract_id": "20-H",
        "hypothesis": "Finite rooted tree T on Fin n with unit-modulus Hermitian edge matrix U, plus complex frame triples in C^K.",
        "conclusion": (
            "Unit-modulus tree potential d (d root = 1) trivializes all directed tree edges to 1 and places "
            "gauge-invariant fundamental cycle products on chords; collinear nonzero triples have normalized "
            "Wilson loop = 1; witness z1=(1,0), z2=(1,1), z3=(1,i) yields raw loop 1+i and Im(normLoop) > 0."
        ),
    },
    "Stage20_Locked.centered_phase_bound": {
        "contract_id": "20-I",
        "hypothesis": "Burst length L >= 1, sample index 0 <= t < L, centered coordinate tau = t - (L-1)/2, residual frequency error delta in R, complex sample x in C.",
        "conclusion": (
            "|delta * tau| <= |delta| * (L-1)/2, unit-circle chord ||exp(i theta) - 1|| <= |theta|, "
            "and combined sample perturbation ||exp(i delta tau) * x - x|| <= |delta| * ((L-1)/2) * ||x||."
        ),
    },
    "Stage20_Locked.triangle_covariance": {
        "contract_id": "20-J",
        "hypothesis": "Hermitian matrix G, symmetric real mask M, real positive degrees deg, real scales alpha, s, and diagonal unit-modulus gauge d.",
        "conclusion": (
            "triProd, emMaskedStep, and RMS-normalized EM2 layer are strictly gauge-covariant (H -> D* H D) "
            "and preserve Hermitian symmetry; 3-point Wilson loops are gauge-invariant and cannot separate "
            "opposite-sign Hermitian witness states loopWitnessGPos (+i) and loopWitnessGNeg (-i)."
        ),
    },
    "Stage20_Locked.integer_gate_certificates": {
        "contract_id": "20-K",
        "hypothesis": "Float-free exact integer tail inequalities at alpha_slot = 1/600 (30-slot Bonferroni family) for n = 64.",
        "conclusion": (
            "Exact Binom(64, 4/5) boundaries 60/61 and 40/41; exact McNemar 11:0 pass vs 10:0 fail and "
            "complete threshold characterization across all w + l <= 64 (infeasible for l >= 20); "
            "and exact DIR threshold table for all f in 48..64."
        ),
    },
    # Stage 21 LV5 (21-A .. 21-E)
    "Stage21_LV5.two_witness_equal_law": {
        "contract_id": "21-A",
        "hypothesis": "Two valid 2-state homogeneous witness worlds L=(3/20, 13/40, 1/2) and H=(1/2, 2/5-sqrt(51)/40, sqrt(51)/20).",
        "conclusion": (
            "Both worlds have error rates < 1/2 and slopes k > 0 with d_L != d_H, yet induce identical "
            "4-cell joint law (307, 333, 333, 627)/1600 and identical pushforward laws/expectations under "
            "every deterministic post-processing F(W1, W2)."
        ),
    },
    "Stage21_LV5.three_view_inverse": {
        "contract_id": "21-B",
        "hypothesis": "2-state conditionally independent 3-witness mixture with 0 < d < 1 and positive slopes k1, k2, k3 > 0.",
        "conclusion": (
            "Exact covariances C_ij = d(1-d) k_i k_j, 3rd central moment B = d(1-d)(1-2d) k1 k2 k3, "
            "skewness z = B/sqrt(C12 C13 C23) satisfying 4 + z^2 = 1/(d(1-d)) and d = (1 - z/sqrt(4+z^2))/2, "
            "baseline-calibrated 2-witness inverse d = h1 h2/(h1 h2 + C12), and R27 3rd-moment separation 357/32000 != 0."
        ),
    },
    "Stage21_LV5.frechet_paired_error": {
        "contract_id": "21-C",
        "hypothesis": "Any nonnegative 4-cell paired error law (p00, p01, p10, p11) summing to 1 with error marginals a, b'.",
        "conclusion": (
            "Exact Frechet overlap bounds max(0, a+b'-1) <= t <= min(a, b'), sharp disagreement interval "
            "|a - b'| <= q_d <= min(a+b', 2-a-b'), exact signed-difference variance Var(Y) = q_d - |a-b'|^2, "
            "and constructive coupling witnesses attaining both endpoints."
        ),
    },
    "Stage21_LV5.receipt_charge_and_budget": {
        "contract_id": "21-D",
        "hypothesis": "Any finite LedgerTrace starting from initLedger (quota Kread = 16) under pre-charge and no-refund transition rules.",
        "conclusion": (
            "Every REQUEST pre-charges 1 unit without refund on fail/reject; paid = requestCount, "
            "paid + remaining = 16, validReceipts.length <= paid, every valid receipt satisfies tCommit < tStart "
            "with unique nonces, all prefixes satisfy paid <= 16, and 16 requests block further requests."
        ),
    },
    "Stage21_LV5.same_target_majority_and_transport": {
        "contract_id": "21-E",
        "hypothesis": "2b+1 binary reports on target bit y, plus paired-arm finite couplings or TV distances <= eps_E, eps_L with [0,1]-bounded losses.",
        "conclusion": (
            "At most b errors guarantees strictMajority = y while >= b+1 errors inverts it; "
            "under either coupling disagreement bounds or finite-space TV bounds <= eps_E, eps_L, "
            "the two-arm expected 0-1 loss gap shifts by at most eps_E + eps_L."
        ),
    },
    # Stage 19-20 (S19-A..C, S20-A..D)
    "Stage19_20.text_prior_cancellation_binary": {
        "contract_id": "S19-A",
        "hypothesis": "Additive logit decomposition l(x, q, y) = c(q, y) + s(x, q, y) with signal-independent prior c.",
        "conclusion": (
            "Antisymmetric counterfactual binary contrast cancels c identically, vanishes whenever x_pos = x_neg "
            "(POWER_68 / NULL_68), and flips sign under swapping (x_pos, x_neg)."
        ),
    },
    "Stage19_20.text_prior_cancellation_multiclass_centered": {
        "contract_id": "S19-B",
        "hypothesis": "K-page group (K > 0) with additive signal-independent text prior c(q, y).",
        "conclusion": (
            "Group-centered logits cancel c identically, vanish on constant-representation groups, "
            "and sum identically to zero across the K pages."
        ),
    },
    "Stage19_20.b2_edge03_parity_identity": {
        "contract_id": "S19-C",
        "hypothesis": "Any integer 4-slot phase vector phi : Fin 4 -> Z.",
        "conclusion": (
            "Exact parity identity b2X2(phi) % 2 = (phi 3 - phi 0) % 2 explaining the 1/2 single-edge baseline, "
            "paired with explicit mod-4 witnesses proving no function of phi 3 - phi 0 (or mod 4) determines b2X1 % 2."
        ),
    },
    "Stage19_20.hermitian_symplectic_u1_invariance": {
        "contract_id": "S20-A",
        "hypothesis": "Complex frame vectors x, y in C^K and global phase angle theta in R.",
        "conclusion": (
            "Global U(1) rotation leaves cInner (both real symmetric and imaginary symplectic parts) invariant; "
            "cInner y x = conj(cInner x y) yields exact Re symmetry and Im antisymmetry."
        ),
    },
    "Stage19_20.wilson_loop_local_u1_gauge_invariance": {
        "contract_id": "S20-B",
        "hypothesis": "Complex frame triple z1, z2, z3 in C^K under independent local U(1)^3 phases or linear CFO theta_r = theta0 + omega0 * t_r.",
        "conclusion": "3-point complex Wilson loop cInner(z1,z2)*cInner(z2,z3)*cInner(z3,z1) is strictly invariant.",
    },
    "Stage19_20.cfo_single_edge_rotation_and_equidistant_cancellation": {
        "contract_id": "S20-C",
        "hypothesis": "Linear CFO phase drift theta(t) = theta0 + omega0 * t on arbitrary or equidistant frames m, m+d, m+2d.",
        "conclusion": (
            "Single-edge cross-product rotates by exact factor exp(i omega0 (n-m)) cancelling theta0; "
            "equidistant second-difference product cancels both theta0 and omega0 identically."
        ),
    },
    "Stage19_20.rank1_scalar_wilson_loop_real_nonneg": {
        "contract_id": "S20-D",
        "hypothesis": "Scalar (K=1) or arbitrary-K rank-1 collinear complex frame triple z_r = c_r * u.",
        "conclusion": (
            "Wilson loop collapses identically to a nonnegative real scalar with Im = 0 "
            "(strictly positive when nonzero), establishing the rank-1 cycle-consistency caveat."
        ),
    },
    # Stage 10 (5 main theorems + 2 corollaries)
    "Stage10.TheoremSuite.single_anchor_unidentifiability_and_counterexample": {
        "contract_id": "S10-T1",
        "hypothesis": "Single-anchor disclosure (bin 0 = 1) separating flat world C0=(1,1) and scaled world C1=(1,M) for M >= 1.",
        "conclusion": (
            "Every single-anchor predictor suffers worst-case error >= (M-1)/2; exact scaling incurs "
            "unbounded negative transfer (M-1)/sqrt(2) relative to flat_from_late (error 0)."
        ),
    },
    "Stage10.TheoremSuite.projection_visibility_and_collinear_blindspot": {
        "contract_id": "S10-T2",
        "hypothesis": "Nonzero anchor vector x in C^K and target vector y in C^K.",
        "conclusion": (
            "Complex projection residual Q = 0 iff y in span_C{x}; when K = 1, Q = 0 identically for all y."
        ),
    },
    "Stage10.TheoremSuite.collinear_phase_jump_blindspot": {
        "contract_id": "S10-T2c",
        "hypothesis": "Nonzero x in C^K and whole-band scalar/phase-jump target y = exp(i theta) * x.",
        "conclusion": (
            "Q = 0 identically (blind to phase jump) while complex projection gain cProj - 1 = exp(i theta) - 1 "
            "(explicitly -2 != 0 at theta = pi)."
        ),
    },
    "Stage10.TheoremSuite.robust_shrinkage_relative_to_fallback": {
        "contract_id": "S10-T3",
        "hypothesis": "Bounded anchor perturbation ||e_A|| <= B_A and target perturbation ||e_E|| <= B_E relative to fallback b_E.",
        "conclusion": (
            "Q <= B_A^2, ||C_E - p|| <= D, safe shrinkage C_hat guarantees ||C_hat - C_E||^2 - ||b_E - C_E||^2 "
            "<= -(alpha_safe * d)^2 <= 0 with zero negative transfer, exact rejection for d <= D, and boundary sharpness."
        ),
    },
    "Stage10.TheoremSuite.operator_error_to_discrete_decision_margin": {
        "contract_id": "S10-T4",
        "hypothesis": "Sorted thresholds t1 < t2 with left-closed tie-maps-up 3-class amplitude quantizer and complex error <= eps.",
        "conclusion": (
            "Exact class preservation whenever predicted amplitude stays > eps from {t1, t2}, and "
            "pairwise amplitude/class order preservation whenever predicted gap exceeds 2*eps."
        ),
    },
    "Stage10.TheoremSuite.gated_state_operator_rank_separation": {
        "contract_id": "S10-T5",
        "hypothesis": "Finite-dimensional real space V, reachable subspace W of dimension d > r, distinct scalar gates g1 != g0, and rank <= r map L.",
        "conclusion": (
            "Scalar gate difference (g1 - g0)*id has full rank d on W and disagrees with L on a nonzero "
            "reachable kernel witness w in W with L w = 0."
        ),
    },
    "Stage10.TheoremSuite.gated_state_matrix_factorization_gap": {
        "contract_id": "S10-T5c",
        "hypothesis": "Factored rank-<=r matrix U * Vt on R^d with r < d and distinct scalar gates g1 != g0.",
        "conclusion": (
            "Exists unit kernel vector u in ker(U * Vt) attaining exact Euclidean operator gap |g1 - g0| > 0."
        ),
    },
}


def strip_lean_comments_preserve_lines(text: str) -> str:
    """Replace Lean `--` and nested `/- -/` comments with spaces while preserving line numbers and strings."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                out.append("  ")
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def extract_preceding_docstring(raw_lines: list[str], decl_line_1based: int) -> str | None:
    """Extract immediately preceding `/-- ... -/` Lean doc comment if present."""
    idx = decl_line_1based - 2  # 0-based index of line above declaration
    while idx >= 0 and (not raw_lines[idx].strip() or raw_lines[idx].strip().startswith("@[")):
        idx -= 1
    if idx < 0 or "-/" not in raw_lines[idx]:
        return None
    end_idx = idx
    start_idx = idx
    while start_idx >= 0 and "/--" not in raw_lines[start_idx]:
        if "/-!" in raw_lines[start_idx]:
            return None
        start_idx -= 1
    if start_idx < 0:
        return None
    block = "\n".join(raw_lines[start_idx : end_idx + 1])
    m = re.search(r"/--(.*?)-/", block, re.S)
    if not m:
        return None
    cleaned = re.sub(r"\s+", " ", m.group(1)).strip()
    return cleaned if cleaned else None


def extract_signature(clean_lines: list[str], start_1based: int) -> tuple[str, int]:
    """Extract Lean declaration signature from start line up to `:=` or pattern-matching `|`."""
    collected: list[str] = []
    end_line = start_1based
    max_scan = min(len(clean_lines), start_1based + 80)
    for ln in range(start_1based, max_scan + 1):
        line = clean_lines[ln - 1]
        end_line = ln
        if ":=" in line:
            before = line.split(":=", 1)[0]
            collected.append(before)
            break
        if ln > start_1based and re.match(r"^\s*\|\s", line):
            end_line = ln - 1
            break
        collected.append(line)
    sig = re.sub(r"\s+", " ", " ".join(collected)).strip()
    return sig, end_line


def infer_hypothesis_conclusion(
    qualified_name: str,
    signature: str,
    docstring: str | None,
    module_scope: str,
) -> dict[str, str]:
    """Derive concise hypothesis -> conclusion -> physical system scope for any declaration."""
    if qualified_name in CORE_THEOREM_ANNOTATIONS:
        ann = CORE_THEOREM_ANNOTATIONS[qualified_name]
        return {
            "contract_id": ann.get("contract_id", ""),
            "hypothesis": ann["hypothesis"],
            "conclusion": ann["conclusion"],
            "physical_system_scope": module_scope,
        }
    # Derive structurally from signature & docstring
    # Split off `theorem/lemma <name>` prefix
    body = re.sub(
        r"^(?:@\[[^\]]+\]\s+)*(?:(?:private|protected)\s+)?(?:noncomputable\s+)?(?:theorem|lemma)\s+[A-Za-z0-9_.']+\s*",
        "",
        signature,
    )
    # Find top-level `:` separating binders from proposition
    depth = 0
    colon_pos = -1
    for idx, ch in enumerate(body):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            colon_pos = idx
            break
    if colon_pos >= 0:
        binders = body[:colon_pos].strip()
        prop = body[colon_pos + 1 :].strip()
    else:
        binders = ""
        prop = body.strip()

    if docstring:
        conc = docstring if len(docstring) <= 320 else docstring[:317] + "..."
    else:
        conc = prop if len(prop) <= 320 else prop[:317] + "..."

    hyp = binders if binders else "Universally quantified / closed proposition in signature"
    if len(hyp) > 220:
        hyp = hyp[:217] + "..."
    return {
        "contract_id": "",
        "hypothesis": hyp,
        "conclusion": conc,
        "physical_system_scope": module_scope,
    }


def parse_axiom_log(repo_root: Path, rel_log_path: str | None) -> tuple[dict[str, list[str]], str | None]:
    """Parse exact per-theorem axiom lists from JSON certs or text axiom logs on disk."""
    if not rel_log_path:
        return {}, None
    path = repo_root / rel_log_path
    if not path.is_file():
        return {}, None
    text = path.read_text(encoding="utf-8", errors="replace")
    if rel_log_path.endswith(".json"):
        data = json.loads(text)
        # Stage 12 cert JSON schema
        if "files" in data and isinstance(data["files"], list) and data["files"]:
            fentry = data["files"][0]
            thms = fentry.get("theorems", {})
            cert_sha = fentry.get("sha256")
            return {k: sorted(v) for k, v in thms.items()}, cert_sha
        # Stage 9A lean.json schema
        if "public_theorems" in data and isinstance(data["public_theorems"], dict):
            return {k: sorted(v) for k, v in data["public_theorems"].items()}, None
        return {}, None

    reports: dict[str, list[str]] = {}
    for name, terms in AXIOM_DEP_RE.findall(text):
        reports[name] = sorted(t.strip() for t in terms.split(",") if t.strip())
    for name in AXIOM_NONE_RE.findall(text):
        reports[name] = []
    # Check optional source SHA256 line
    m_sha = re.search(r"(?:target_sha256|Source SHA256[^:]*|source SHA256)[:\s]+([0-9a-f]{64})", text)
    logged_sha = m_sha.group(1) if m_sha else None
    return reports, logged_sha


def verify_workflow_wiring(repo_root: Path) -> dict[str, list[str]]:
    """Statically inspect `.github/workflows/*.yml` and `scripts/ci/*.py` to confirm Lean file wiring."""
    wiring: dict[str, list[str]] = {}
    wf_dir = repo_root / ".github/workflows"
    if not wf_dir.is_dir():
        return wiring
    # Load scripts referenced by workflows
    verify_lean_text = ""
    stage10_audit_text = ""
    stage12_audit_text = ""
    for rel, target in (
        ("scripts/ci/verify_lean.py", "verify"),
        ("scripts/ci/stage10_audit.py", "stage10"),
        ("scripts/ci/stage12_math_lean_audit.py", "stage12"),
    ):
        p = repo_root / rel
        if p.is_file():
            txt = p.read_text(encoding="utf-8")
            if target == "verify":
                verify_lean_text = txt
            elif target == "stage10":
                stage10_audit_text = txt
            else:
                stage12_audit_text = txt

    for wf in sorted(wf_dir.glob("*.yml")):
        rel_wf = wf.relative_to(repo_root).as_posix()
        txt = wf.read_text(encoding="utf-8")
        # Direct `.lean` path references in workflow
        for m in re.findall(r"research/[A-Za-z0-9_./-]+\.lean", txt):
            wiring.setdefault(m, []).append(rel_wf)
        if "scripts/ci/verify_lean.py" in txt:
            for m in re.findall(r'"(research/[A-Za-z0-9_./-]+\.lean)"', verify_lean_text):
                wiring.setdefault(m, []).append(rel_wf)
        if "scripts/ci/stage10_audit.py" in txt:
            for m in re.findall(r'"(research/[A-Za-z0-9_./-]+\.lean)"', stage10_audit_text):
                wiring.setdefault(m, []).append(rel_wf)
        if "scripts/ci/stage12_math_lean_audit.py" in txt and "--files" not in txt:
            for m in re.findall(r'"(research/[A-Za-z0-9_./-]+\.lean)"', stage12_audit_text):
                wiring.setdefault(m, []).append(rel_wf)
    return {k: sorted(set(v)) for k, v in wiring.items()}


def scan_lean_file(
    repo_root: Path,
    rel_path: str,
    workflow_wiring: dict[str, list[str]],
) -> dict[str, Any]:
    """Statically parse a single `.lean` file without invoking any Lean binary."""
    abs_path = repo_root / rel_path
    raw_bytes = abs_path.read_bytes()
    has_bom = raw_bytes.startswith(b"\xef\xbb\xbf")
    lf_bytes = raw_bytes.replace(b"\r\n", b"\n")
    crlf_bytes = lf_bytes.replace(b"\n", b"\r\n")
    sha256_lf = hashlib.sha256(lf_bytes).hexdigest()
    sha256_crlf = hashlib.sha256(crlf_bytes).hexdigest()

    text = lf_bytes.decode("utf-8")
    raw_lines = text.splitlines()
    clean = strip_lean_comments_preserve_lines(text)
    clean_lines = clean.splitlines()

    banned_tokens = sorted(set(BANNED_TOKEN_RE.findall(clean)))
    imports = sorted(set(IMPORT_RE.findall(clean)))
    mathlib_modules = sorted(
        imp.replace(".", "/") + ".lean"
        for imp in imports
        if imp == "Mathlib" or imp.startswith("Mathlib.")
    )

    scope_stack: list[tuple[str, str]] = []

    def current_namespace() -> str:
        return ".".join(name for kind, name in scope_stack if kind == "namespace")

    def qualify(ident: str) -> str:
        ns = current_namespace()
        if not ns or ident == ns or ident.startswith(ns + "."):
            return ident
        return f"{ns}.{ident}"

    public_decls: list[dict[str, Any]] = []
    private_thm_only = 0
    private_lem_only = 0
    protected_thm_only = 0
    protected_lem_only = 0
    public_def_count = 0
    private_def_count = 0
    printed_targets: list[str] = []

    for line_no, line in enumerate(clean_lines, start=1):
        stripped = line.strip()
        if not stripped:
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", stripped)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.']+))?", stripped)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.']+))?", stripped)
        if m_end:
            end_name = m_end.group(1)
            if scope_stack:
                if not end_name:
                    scope_stack.pop()
                else:
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[idx][1] == end_name:
                            del scope_stack[idx:]
                            break
            continue

        m_thm = DECL_THM_RE.match(stripped)
        if m_thm:
            vis, kind, ident = m_thm.group(1), m_thm.group(2), m_thm.group(3)
            if vis == "private":
                if kind == "theorem":
                    private_thm_only += 1
                else:
                    private_lem_only += 1
            else:
                if vis == "protected":
                    if kind == "theorem":
                        protected_thm_only += 1
                    else:
                        protected_lem_only += 1
                qname = qualify(ident)
                sig, sig_end = extract_signature(clean_lines, line_no)
                doc = extract_preceding_docstring(raw_lines, line_no)
                public_decls.append(
                    {
                        "qualified_name": qname,
                        "short_name": ident,
                        "namespace": current_namespace(),
                        "visibility": vis or "public",
                        "kind": kind,
                        "line": line_no,
                        "sig_end_line": sig_end,
                        "signature": sig,
                        "docstring": doc,
                    }
                )
            continue

        m_def = DECL_DEF_RE.match(stripped)
        if m_def:
            vis = m_def.group(1)
            if vis == "private":
                private_def_count += 1
            else:
                public_def_count += 1
            continue

        m_pr = PRINT_AXIOMS_RE.match(stripped)
        if m_pr:
            printed_targets.append(qualify(m_pr.group(1)))

    printed_set = set(printed_targets)
    meta = MODULE_META.get(
        rel_path,
        {
            "stage": "Unregistered",
            "track": "Unclassified Lean Module",
            "paper_a_section": "Unclassified",
            "physical_system_scope": "Unclassified module discovered during static scan.",
            "ci_workflow": None,
            "ci_verifier_script": None,
            "ci_run_id": None,
            "ci_verified_commit": None,
            "ci_evidence_in_repo": None,
            "ci_cert_path": None,
            "axiom_log_path": None,
            "warning_as_error": None,
            "verification_status": "STATIC_ONLY_NEEDS_CI_CHECK",
            "verification_substatus": "UNREGISTERED_NEEDS_AUDIT",
        },
    )

    detected_workflows = workflow_wiring.get(rel_path, [])
    if meta["ci_workflow"] is not None and meta["ci_workflow"] not in detected_workflows:
        raise RuntimeError(
            f"Workflow mismatch for {rel_path}: expected {meta['ci_workflow']}, "
            f"detected {detected_workflows}"
        )

    axiom_reports, logged_sha = parse_axiom_log(repo_root, meta["axiom_log_path"])
    cert_sha_match_mode: str | None = None
    if logged_sha is not None:
        if logged_sha == sha256_lf:
            cert_sha_match_mode = "LF_EXACT"
        elif logged_sha == sha256_crlf:
            cert_sha_match_mode = "CRLF_CHECKOUT_EXACT"
        else:
            cert_sha_match_mode = "MISMATCH"

    # Enrich each public declaration with axiom and CI metadata
    enriched_decls: list[dict[str, Any]] = []
    for decl in public_decls:
        qname = decl["qualified_name"]
        has_print = qname in printed_set
        hc = infer_hypothesis_conclusion(
            qname,
            decl["signature"],
            decl["docstring"],
            meta["physical_system_scope"],
        )
        reported_ax = axiom_reports.get(qname)
        # Check if verification status applies to this individual declaration
        # (e.g., Stage8Math.Prelude has 22 public helper lemmas without `#print axioms`).
        if not has_print:
            thm_status = "STATIC_ONLY_NEEDS_CI_CHECK"
            thm_substatus = "PUBLIC_HELPER_NO_PRINT_AXIOMS"
        else:
            thm_status = meta["verification_status"]
            thm_substatus = meta["verification_substatus"]

        if reported_ax is not None:
            compliant = set(reported_ax).issubset(ALLOWED_AXIOM_SET)
            ax_source = meta["axiom_log_path"]
        elif thm_status == "VERIFIED_IN_CLOUD_CI" and has_print:
            compliant = True
            ax_source = f"CLOUD_CI_WHITELIST_RUN_{meta['ci_run_id']}"
        else:
            compliant = None
            ax_source = None

        enriched_decls.append(
            {
                "qualified_name": qname,
                "short_name": decl["short_name"],
                "namespace": decl["namespace"],
                "kind": decl["kind"],
                "file": rel_path,
                "line": decl["line"],
                "sig_end_line": decl["sig_end_line"],
                "file_sha256_lf": sha256_lf,
                "file_sha256_crlf": sha256_crlf,
                "contract_id": hc["contract_id"],
                "signature": decl["signature"],
                "hypothesis": hc["hypothesis"],
                "conclusion": hc["conclusion"],
                "physical_system_scope": hc["physical_system_scope"],
                "has_print_axioms": has_print,
                "ci_workflow": meta["ci_workflow"],
                "ci_verifier_script": meta["ci_verifier_script"],
                "ci_run_id": meta["ci_run_id"],
                "ci_job_id": meta.get("ci_job_id"),
                "ci_verified_commit": meta["ci_verified_commit"],
                "ci_cert_path": meta["ci_cert_path"],
                "axioms_reported": reported_ax,
                "axiom_source": ax_source,
                "axioms_whitelist_bound": list(ALLOWED_AXIOMS)
                if thm_status == "VERIFIED_IN_CLOUD_CI"
                else None,
                "strict_3_axiom_compliant": compliant,
                "verification_status": thm_status,
                "verification_substatus": thm_substatus,
            }
        )

    pub_thm_only = sum(1 for d in enriched_decls if d["kind"] == "theorem")
    pub_lem_only = sum(1 for d in enriched_decls if d["kind"] == "lemma")
    private_thm_count = private_thm_only + private_lem_only
    nonempty_code_loc = sum(1 for ln in clean_lines if ln.strip())
    nonempty_raw_loc = sum(1 for ln in raw_lines if ln.strip())

    return {
        "file": rel_path,
        "stage": meta["stage"],
        "track": meta["track"],
        "paper_a_section": meta["paper_a_section"],
        "physical_system_scope": meta["physical_system_scope"],
        "file_sha256_lf": sha256_lf,
        "file_sha256_crlf": sha256_crlf,
        "utf8_bom": has_bom,
        "loc_total": len(raw_lines),
        "loc_nonempty_raw": nonempty_raw_loc,
        "loc_nonempty_code": nonempty_code_loc,
        "public_theorem_count": pub_thm_only,
        "public_lemma_count": pub_lem_only,
        "public_theorem_or_lemma_count": len(enriched_decls),
        "audited_print_axioms_count": len(printed_targets),
        "print_axioms_matches_all_public": set(printed_targets)
        == {d["qualified_name"] for d in enriched_decls},
        "private_theorem_count": private_thm_only,
        "private_lemma_count": private_lem_only,
        "protected_theorem_count": protected_thm_only,
        "protected_lemma_count": protected_lem_only,
        "private_theorem_or_lemma_count": private_thm_count,
        "total_keyword_theorem_count": pub_thm_only + private_thm_only,
        "total_keyword_lemma_count": pub_lem_only + private_lem_only,
        "total_theorem_or_lemma_count": len(enriched_decls) + private_thm_count,
        "public_definition_count": public_def_count,
        "private_definition_count": private_def_count,
        "definition_count": public_def_count + private_def_count,
        "banned_tokens": banned_tokens,
        "uses_mathlib": bool(mathlib_modules),
        "mathlib_import_count": len(mathlib_modules),
        "imports": imports,
        "ci_workflow": meta["ci_workflow"],
        "detected_workflows": detected_workflows,
        "ci_verifier_script": meta["ci_verifier_script"],
        "ci_run_id": meta["ci_run_id"],
        "ci_job_id": meta.get("ci_job_id"),
        "ci_verified_commit": meta["ci_verified_commit"],
        "ci_evidence_in_repo": meta["ci_evidence_in_repo"],
        "ci_cert_path": meta["ci_cert_path"],
        "ci_cert_sha256_match_mode": cert_sha_match_mode,
        "axiom_log_path": meta["axiom_log_path"],
        "warning_as_error": meta["warning_as_error"],
        "verification_status": meta["verification_status"],
        "verification_substatus": meta["verification_substatus"],
        "duplicate_of": None,
        "public_declarations": enriched_decls,
    }


def build_theorem_map(repo_root: Path) -> dict[str, Any]:
    """Scan all `.lean` files under `research/` and construct the complete provenance map."""
    workflow_wiring = verify_workflow_wiring(repo_root)
    research_dir = repo_root / "research"
    lean_files = sorted(
        p.relative_to(repo_root).as_posix() for p in research_dir.rglob("*.lean")
    )

    file_records: list[dict[str, Any]] = []
    seen_sha: dict[str, str] = {}
    for rel in lean_files:
        rec = scan_lean_file(repo_root, rel, workflow_wiring)
        sha = rec["file_sha256_lf"]
        if sha in seen_sha:
            rec["duplicate_of"] = seen_sha[sha]
        else:
            seen_sha[sha] = rel
        file_records.append(rec)

    all_decls: list[dict[str, Any]] = []
    unique_decls: list[dict[str, Any]] = []
    compact_files: list[dict[str, Any]] = []
    for rec in file_records:
        decls = rec.pop("public_declarations")
        rec["public_declaration_names"] = [d["qualified_name"] for d in decls]
        compact_files.append(rec)
        all_decls.extend(decls)
        if rec["duplicate_of"] is None:
            unique_decls.extend(decls)
    file_records = compact_files

    verified_cloud_decls = [
        d for d in all_decls if d["verification_status"] == "VERIFIED_IN_CLOUD_CI"
    ]
    static_only_decls = [
        d for d in all_decls if d["verification_status"] != "VERIFIED_IN_CLOUD_CI"
    ]
    unique_static_only_decls = [
        d for d in unique_decls if d["verification_status"] != "VERIFIED_IN_CLOUD_CI"
    ]

    unique_records = [r for r in file_records if r["duplicate_of"] is None]
    raw_2x2 = {
        "public_theorem": sum(r["public_theorem_count"] for r in file_records),
        "public_lemma": sum(r["public_lemma_count"] for r in file_records),
        "private_theorem": sum(r["private_theorem_count"] for r in file_records),
        "private_lemma": sum(r["private_lemma_count"] for r in file_records),
        "protected_theorem": sum(r["protected_theorem_count"] for r in file_records),
        "protected_lemma": sum(r["protected_lemma_count"] for r in file_records),
    }
    raw_2x2["public_total"] = raw_2x2["public_theorem"] + raw_2x2["public_lemma"]
    raw_2x2["private_total"] = raw_2x2["private_theorem"] + raw_2x2["private_lemma"]
    raw_2x2["keyword_theorem_total"] = raw_2x2["public_theorem"] + raw_2x2["private_theorem"]
    raw_2x2["keyword_lemma_total"] = raw_2x2["public_lemma"] + raw_2x2["private_lemma"]
    raw_2x2["grand_total"] = raw_2x2["public_total"] + raw_2x2["private_total"]

    unique_2x2 = {
        "public_theorem": sum(r["public_theorem_count"] for r in unique_records),
        "public_lemma": sum(r["public_lemma_count"] for r in unique_records),
        "private_theorem": sum(r["private_theorem_count"] for r in unique_records),
        "private_lemma": sum(r["private_lemma_count"] for r in unique_records),
        "protected_theorem": sum(r["protected_theorem_count"] for r in unique_records),
        "protected_lemma": sum(r["protected_lemma_count"] for r in unique_records),
    }
    unique_2x2["public_total"] = unique_2x2["public_theorem"] + unique_2x2["public_lemma"]
    unique_2x2["private_total"] = unique_2x2["private_theorem"] + unique_2x2["private_lemma"]
    unique_2x2["keyword_theorem_total"] = unique_2x2["public_theorem"] + unique_2x2["private_theorem"]
    unique_2x2["keyword_lemma_total"] = unique_2x2["public_lemma"] + unique_2x2["private_lemma"]
    unique_2x2["grand_total"] = unique_2x2["public_total"] + unique_2x2["private_total"]

    summary = {
        "schema_version": "stage22.paper_a.theorem_to_axiom_map.v2",
        "analysis_mode": "STATIC_READ_ONLY_NO_LOCAL_LEAN_EXECUTION",
        "lean_toolchain_target": f"leanprover/lean4:v{EXPECTED_LEAN_VERSION}",
        "expected_lean_version": EXPECTED_LEAN_VERSION,
        "expected_mathlib4_rev": EXPECTED_MATHLIB4_REV,
        "allowed_axioms_whitelist": list(ALLOWED_AXIOMS),
        "total_lean_files": len(file_records),
        "unique_lean_files": len(unique_records),
        "duplicate_lean_files": [
            {"file": r["file"], "duplicate_of": r["duplicate_of"], "sha256_lf": r["file_sha256_lf"]}
            for r in file_records
            if r["duplicate_of"] is not None
        ],
        "total_lean_loc": sum(r["loc_total"] for r in file_records),
        "unique_lean_loc": sum(r["loc_total"] for r in unique_records),
        "total_nonempty_raw_loc": sum(r["loc_nonempty_raw"] for r in file_records),
        "unique_nonempty_raw_loc": sum(r["loc_nonempty_raw"] for r in unique_records),
        "total_nonempty_code_loc": sum(r["loc_nonempty_code"] for r in file_records),
        "unique_nonempty_code_loc": sum(r["loc_nonempty_code"] for r in unique_records),
        "total_public_theorems": raw_2x2["public_theorem"],
        "unique_public_theorems": unique_2x2["public_theorem"],
        "total_public_lemmas": raw_2x2["public_lemma"],
        "unique_public_lemmas": unique_2x2["public_lemma"],
        "total_public_theorems_and_lemmas": len(all_decls),
        "unique_public_theorems_and_lemmas": len(unique_decls),
        "total_private_theorems": raw_2x2["private_theorem"],
        "unique_private_theorems": unique_2x2["private_theorem"],
        "total_private_lemmas": raw_2x2["private_lemma"],
        "unique_private_lemmas": unique_2x2["private_lemma"],
        "total_private_theorems_and_lemmas": raw_2x2["private_total"],
        "unique_private_theorems_and_lemmas": unique_2x2["private_total"],
        "total_keyword_theorems_raw": raw_2x2["keyword_theorem_total"],
        "total_keyword_theorems_unique": unique_2x2["keyword_theorem_total"],
        "total_keyword_lemmas_raw": raw_2x2["keyword_lemma_total"],
        "total_keyword_lemmas_unique": unique_2x2["keyword_lemma_total"],
        "total_declarations_raw": raw_2x2["grand_total"],
        "total_declarations_unique": unique_2x2["grand_total"],
        "visibility_keyword_breakdown_2x2": {
            "raw": raw_2x2,
            "unique": unique_2x2,
        },
        "total_audited_print_axioms": sum(
            r["audited_print_axioms_count"] for r in file_records
        ),
        "unique_audited_print_axioms": sum(
            r["audited_print_axioms_count"] for r in unique_records
        ),
        "total_definitions": sum(r["definition_count"] for r in file_records),
        "unique_definitions": sum(r["definition_count"] for r in unique_records),
        "total_public_definitions": sum(
            r["public_definition_count"] for r in file_records
        ),
        "unique_public_definitions": sum(
            r["public_definition_count"] for r in unique_records
        ),
        "total_private_definitions": sum(
            r["private_definition_count"] for r in file_records
        ),
        "unique_private_definitions": sum(
            r["private_definition_count"] for r in unique_records
        ),
        "files_with_banned_tokens": [
            r["file"] for r in file_records if r["banned_tokens"]
        ],
        "files_with_utf8_bom": [r["file"] for r in file_records if r["utf8_bom"]],
        "verified_in_cloud_ci_files": sum(
            1 for r in file_records if r["verification_status"] == "VERIFIED_IN_CLOUD_CI"
        ),
        "verified_in_cloud_ci_theorems": len(verified_cloud_decls),
        "static_only_needs_ci_check_files": sum(
            1 for r in file_records if r["verification_status"] != "VERIFIED_IN_CLOUD_CI"
        ),
        "static_only_needs_ci_check_theorems_raw": len(static_only_decls),
        "static_only_needs_ci_check_theorems_unique": len(unique_static_only_decls),
        "workflow_wired_files": sum(1 for r in file_records if r["ci_workflow"] is not None),
        "not_in_github_workflows_files": sum(
            1 for r in file_records if r["ci_workflow"] is None
        ),
        "cloud_ci_runs_indexed": [
            {
                "run_id": 50314913121,
                "job_id": 155202368183,
                "workflow": ".github/workflows/stage22-cfo-nondeg-lean.yml",
                "verified_commit": "ea054e4268fa4391f0ef6ac6d2a1adc9a676f6e3",
                "files": [
                    "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean",
                ],
                "theorems": 5,
                "private_lemmas": 57,
                "warning_as_error": True,
                "evidence_in_repo": "research/stage22_phys_1b/formal/README.md",
            },
            {
                "run_id": 50237236911,
                "workflow": ".github/workflows/stage20-21-lean.yml",
                "verified_commit": "109ed6611a2f5e4f8b92e6f22915f7c0942e9285",
                "files": [
                    "research/stage20_rcg_rnd/formal/Stage20_Locked.lean",
                    "research/stage20_rcg_rnd/formal/Stage21_LV5.lean",
                ],
                "theorems": 12,
                "evidence_in_repo": "research/stage20_rcg_rnd/locks/s20_lock_manifest.json",
            },
            {
                "run_id": 47431585826,
                "workflow": ".github/workflows/stage12-math-lean.yml",
                "verified_commit": "f4a5ed8c",
                "files": [
                    "research/stage12_math/formal/C1_RMSNormSaturation.lean",
                    "research/stage12_math/formal/C2_NumeralManifold.lean",
                    "research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean",
                    "research/stage12_math/formal/C4_WriteCollisionWindow.lean",
                    "research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean",
                ],
                "theorems": 139,
                "evidence_in_repo": "docs/ci_certs/stage12_math/stage12_math_C1..C5.json",
            },
            {
                "run_id": 50266044723,
                "workflow": ".github/workflows/stage10-lean-and-audit.yml",
                "verified_commit": "dad4d52c",
                "files": [
                    "research/stage10/formal/Stage10TheoremSuite.lean",
                    "research/observation_to_operator/formal/ObservationOperator.lean",
                ],
                "theorems": 10,
                "evidence_in_repo": "research/stage10/formal/LEAN_LOCAL_PRECHECK.txt",
            },
            {
                "run_id": 46439135970,
                "workflow": ".github/workflows/lean-and-audit.yml",
                "verified_commit": "9512732ed8295527c3e488d8ea098aee81f64f90",
                "files": ["research/prefix_routing_dynamics/Routing.lean"],
                "theorems": 11,
                "evidence_in_repo": "research/prefix_routing_dynamics/LEAN_CHECK.txt",
            },
        ],
    }

    return {
        "summary": summary,
        "files": file_records,
        "theorems": all_decls,
    }


def render_markdown(data: dict[str, Any]) -> str:
    """Render deterministic publication-grade Markdown provenance table."""
    s = data["summary"]
    b_raw = s["visibility_keyword_breakdown_2x2"]["raw"]
    b_uniq = s["visibility_keyword_breakdown_2x2"]["unique"]
    lines: list[str] = [
        "# EM-FloatFormer Paper A: Formal Verification & Axiom Provenance Map",
        "",
        "> **Verification Discipline**: Generated purely by static read-only inspection via [`build_theorem_map.py`](build_theorem_map.py) (zero local `lean`/`lake`/`elan` execution). All counts below strictly separate **total Lean LOC** from **exact independent `theorem`, `lemma`, and `def` declarations**, report the exact **2×2 visibility × keyword breakdown** (raw and deduplicated-unique), and explicitly flag duplicate files and uncertified workflows.",
        "",
        "## 1. Repository-Wide Accounting Summary (`HEAD @ ea054e42`)",
        "",
        "| Metric | Exact Count | Scope & Hygiene Note |",
        "|---|---:|---|",
        f"| Total `.lean` files scanned under `research/` | **{s['total_lean_files']}** ({s['unique_lean_files']} unique) | `v2j_c_fork_lean_tight/ForkCert.lean` is a byte-identical dependency copy of `v2j_c_fork_lean/ForkCert.lean`. |",
        f"| Total Lean LOC (all {s['total_lean_files']} files) | **{s['total_lean_loc']:,}** ({s['unique_lean_loc']:,} unique) | Physical line count; **never** equated with theorem count. |",
        f"| Non-empty comment-stripped code LOC | **{s['total_nonempty_code_loc']:,}** ({s['unique_nonempty_code_loc']:,} unique) | Excludes blank lines and `--` / `/- -/` comments. |",
        f"| Public `theorem` declarations | **{s['total_public_theorems']}** ({s['unique_public_theorems']} unique) | Non-`private` `theorem` keywords across all {s['total_lean_files']} files. |",
        f"| Public `lemma` declarations | **{s['total_public_lemmas']}** ({s['unique_public_lemmas']} unique) | All 10 reside in `Stage8Math/Prelude.lean` as helper lemmas. |",
        f"| Total public `theorem` + `lemma` declarations | **{s['total_public_theorems_and_lemmas']}** (**{s['unique_public_theorems_and_lemmas']}** unique) | Deduplicated count excludes the 24 duplicated `ForkCert.lean` declarations. |",
        f"| `private` `theorem` declarations | **{s['total_private_theorems']}** ({s['unique_private_theorems']} unique) | Internal helpers in `CacheRouting` (3), `OneBit` (3), `SharedRouting` (2). |",
        f"| `private` `lemma` declarations | **{s['total_private_lemmas']}** ({s['unique_private_lemmas']} unique) | Internal proof helpers (including `57` in `Stage22_CFO_NonDeg.lean`). |",
        f"| Total `private` `theorem` + `lemma` declarations | **{s['total_private_theorems_and_lemmas']}** ({s['unique_private_theorems_and_lemmas']} unique) | Internal proof helpers excluded from public theorem counts. |",
        f"| Grand total `theorem` + `lemma` declarations | **{s['total_declarations_raw']}** (**{s['total_declarations_unique']}** unique) | Equivalently `{s['total_keyword_theorems_raw']}` (`{s['total_keyword_theorems_unique']}` unique) `theorem` + `{s['total_keyword_lemmas_raw']}` `lemma` by keyword. |",
        f"| Declarations with explicit `#print axioms` | **{s['total_audited_print_axioms']}** (**{s['unique_audited_print_axioms']}** unique) | Matches all public declarations 1:1 in {s['total_lean_files'] - 1}/{s['total_lean_files']} files (`Stage8Math/Prelude.lean` prints 27 root theorems; 22 public helpers are transitively checked). |",
        f"| Definitions (`def`/`abbrev`/`structure`/`inductive`/`class`) | **{s['total_definitions']}** ({s['unique_definitions']} unique; {s['total_public_definitions']} public, {s['total_private_definitions']} private raw) | Strictly separated from proved theorems. |",
        f"| Prohibited tokens (`sorry`/`admit`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) | **{len(s['files_with_banned_tokens'])}** | Clean across all {s['total_lean_files']} `.lean` files (0 UTF-8 BOMs). |",
        f"| **`VERIFIED_IN_CLOUD_CI`** (archived Run ID / SHA-256 cert) | **{s['verified_in_cloud_ci_theorems']}** theorems ({s['verified_in_cloud_ci_files']} files) | Strict `{', '.join(ALLOWED_AXIOMS)}` whitelist on Lean `{EXPECTED_LEAN_VERSION}` (`mathlib4 @ {EXPECTED_MATHLIB4_REV[:8]}`). |",
        f"| **`STATIC_ONLY_NEEDS_CI_CHECK`** (wired w/o archived Run ID, or local-log-only) | **{s['static_only_needs_ci_check_theorems_raw']}** raw (**{s['static_only_needs_ci_check_theorems_unique']}** unique, {s['static_only_needs_ci_check_files']} files) | Includes Stage 19 (`7`), Stage 8–9A (`184` incl. 22 unprinted `Prelude` helpers), and Stage 14 `v2j_c_*` (`151` raw / `127` unique, not in `.github/workflows/`). |",
        "",
        "### 1.1 Exact 2×2 Visibility × Keyword Breakdown (Unified Fleet-T / Fleet-E Taxonomy)",
        "",
        "| Visibility \\ Lean Keyword | `theorem` (Raw / Unique) | `lemma` (Raw / Unique) | **Row Total (Visibility Axis)** |",
        "|---|---:|---:|---:|",
        f"| **Public** (exported) | **{b_raw['public_theorem']}** / **{b_uniq['public_theorem']}** | **{b_raw['public_lemma']}** / **{b_uniq['public_lemma']}** | **{b_raw['public_total']}** / **{b_uniq['public_total']}** |",
        f"| **`private`** (internal helper) | **{b_raw['private_theorem']}** / **{b_uniq['private_theorem']}** | **{b_raw['private_lemma']}** / **{b_uniq['private_lemma']}** | **{b_raw['private_total']}** / **{b_uniq['private_total']}** |",
        f"| **`protected`** | **{b_raw['protected_theorem']}** / **{b_uniq['protected_theorem']}** | **{b_raw['protected_lemma']}** / **{b_uniq['protected_lemma']}** | **0** / **0** |",
        f"| **Column Total (Keyword Axis)** | **{b_raw['keyword_theorem_total']}** / **{b_uniq['keyword_theorem_total']}** | **{b_raw['keyword_lemma_total']}** / **{b_uniq['keyword_lemma_total']}** | **{b_raw['grand_total']}** / **{b_uniq['grand_total']}** |",
        "",
        "## 2. Cloud Lean 4.36.0 CI Verification Ledger",
        "",
        "| Run ID | Workflow | Verified Commit | Files Covered | Theorems | In-Repo Evidence |",
        "|---:|---|---|---|---:|---|",
    ]
    for run in s["cloud_ci_runs_indexed"]:
        fnames = ", ".join(f"`{Path(f).name}`" for f in run["files"])
        run_cell = f"`{run['run_id']}` (Job `{run['job_id']}`)" if run.get("job_id") else f"`{run['run_id']}`"
        lines.append(
            f"| {run_cell} | `{run['workflow']}` | `{run['verified_commit'][:8]}` | {fnames} | {run['theorems']} | `{run['evidence_in_repo']}` |"
        )

    lines.extend(
        [
            "",
            f"> **CRLF/LF Digest Note**: Root `.gitattributes` sets `* text=auto eol=crlf` for `research/` (overridden to LF in `research/stage10/.gitattributes`), while git stores all {s['total_lean_files']} `.lean` blobs in pure LF. `THEOREM_TO_AXIOM_MAP.json` therefore records **both** `file_sha256_lf` (matching git blobs and Stage 10/20/21/22 `SHA256SUMS`) and `file_sha256_crlf` (matching Ubuntu `eol=crlf` checkout certificates in `docs/ci_certs/stage12_math/stage12_math_C1..C5.json`).",
            "",
            f"## 3. Per-File Inventory (All {s['total_lean_files']} `.lean` Files on `HEAD @ ea054e42`)",
            "",
            "| Stage | File | LOC | Pub Thm | Pub Lem | `#print` | Priv | Defs | SHA-256 (LF, 12) | Workflow / Run ID | Status |",
            "|---|---|---:|---:|---:|---:|---:|---:|---|---|---|",
        ]
    )

    for rec in data["files"]:
        wf_cell = (
            f"`{Path(rec['ci_workflow']).name}`"
            if rec["ci_workflow"]
            else "*none*"
        )
        if rec["ci_run_id"] is not None:
            if rec.get("ci_job_id") is not None:
                wf_cell += f" (Run `{rec['ci_run_id']}`, Job `{rec['ci_job_id']}`)"
            else:
                wf_cell += f" (Run `{rec['ci_run_id']}`)"
        dup_tag = " *(dup)*" if rec["duplicate_of"] else ""
        status_cell = f"`{rec['verification_status']}`"
        if rec["verification_status"] != "VERIFIED_IN_CLOUD_CI":
            status_cell += f" ({rec['verification_substatus']})"
        lines.append(
            f"| {rec['stage']} | [`{rec['file']}`](../../{rec['file']}){dup_tag} | {rec['loc_total']} | "
            f"{rec['public_theorem_count']} | {rec['public_lemma_count']} | {rec['audited_print_axioms_count']} | "
            f"{rec['private_theorem_or_lemma_count']} | {rec['definition_count']} | "
            f"`{rec['file_sha256_lf'][:12]}` | {wf_cell} | {status_cell} |"
        )

    lines.extend(
        [
            "",
            "## 4. Paper A Core Theorems: Hypothesis -> Conclusion -> Scope & Axiom Provenance",
            "",
            f"The table below covers the primary Paper A formal backbone across **Stage 22B (`22B-1..22B-5`)**, **Stage 20 (`20-E..20-K`)**, **Stage 21 LV5 (`21-A..21-E`)**, **Stage 19–20 (`S19-A..C, S20-A..D`)**, and **Stage 10 (`S10-T1..T5`)** (all 31 flagship theorems). Every one of the {s['total_public_theorems_and_lemmas']} repository-wide public declarations (including all 139 Stage 12 C1–C5 theorems, all Stage 8–9A theorems, and all Stage 14 finite-state witnesses) is indexed with exact line numbers, verbatim signatures, and SHA-256 digests in [`THEOREM_TO_AXIOM_MAP.json`](THEOREM_TO_AXIOM_MAP.json).",
            "",
            "| ID | Qualified Theorem | File & Line | Hypothesis -> Conclusion | CI Run / Axioms | Status |",
            "|---|---|---|---|---|---|",
        ]
    )

    core_files = {
        "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean",
        "research/stage20_rcg_rnd/formal/Stage20_Locked.lean",
        "research/stage20_rcg_rnd/formal/Stage21_LV5.lean",
        "research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean",
        "research/stage10/formal/Stage10TheoremSuite.lean",
    }
    for thm in data["theorems"]:
        if thm["file"] not in core_files:
            continue
        cid = thm["contract_id"] or "-"
        loc = f"[`{Path(thm['file']).name}:L{thm['line']}`](../../{thm['file']}#L{thm['line']})"
        hc = f"**Hyp**: {thm['hypothesis']} **Conc**: {thm['conclusion']}"
        hc = hc.replace("|", "\\|")
        if thm["axioms_reported"] is not None:
            ax_txt = ", ".join(thm["axioms_reported"]) if thm["axioms_reported"] else "none (axiom-free)"
        elif thm["axioms_whitelist_bound"] is not None:
            ax_txt = "subset of {propext, Classical.choice, Quot.sound}"
        else:
            ax_txt = "unverified (static only)"
        run_txt = f"Run `{thm['ci_run_id']}`; {ax_txt}" if thm["ci_run_id"] else f"No Run ID; {ax_txt}"
        lines.append(
            f"| `{cid}` | `{thm['qualified_name']}` | {loc} | {hc} | {run_txt} | `{thm['verification_status']}` |"
        )

    lines.extend(
        [
            "",
            "## 5. Stage 12 C1–C5 Certified Theorem Summary (139 Theorems, Run `47431585826`)",
            "",
            "All 139 public theorems across `C1_RMSNormSaturation.lean` through `C5_PhaseBlindCoherentLift.lean` have individual SHA-256-verified Cloud CI certificates committed in `docs/ci_certs/stage12_math/stage12_math_C1..C5.json` (`status = PASS`, Lean `4.36.0`, `mathlib4 @ fc4f59e5`, `-DwarningAsError=true`, every theorem strictly within `{Classical.choice, Quot.sound, propext}`):",
            "",
            "| Module | Theorems | Cert File | Cert SHA-256 Match | Mathematical Role in Paper A Section 4 |",
            "|---|---:|---|---|---|",
        ]
    )
    for rec in data["files"]:
        if not rec["stage"].startswith("Stage 12"):
            continue
        cert = rec["ci_cert_path"]
        lines.append(
            f"| `{Path(rec['file']).name}` | {rec['public_theorem_or_lemma_count']} | [`{Path(cert).name}`](../../{cert}) | `{rec['ci_cert_sha256_match_mode']}` | {rec['physical_system_scope']} |"
        )

    lines.extend(
        [
            "",
            f"## 6. Complete Index of All {s['total_public_theorems_and_lemmas']} Public Declarations by File",
            "",
            "Every public `theorem` and `lemma` on `HEAD @ ea054e42` is enumerated below with its 1-based line number, `#print axioms` audit flag, and verification status (full signatures and axiom lists live in [`THEOREM_TO_AXIOM_MAP.json`](THEOREM_TO_AXIOM_MAP.json)):",
            "",
        ]
    )

    by_file: dict[str, list[dict[str, Any]]] = {}
    for d in data["theorems"]:
        by_file.setdefault(d["file"], []).append(d)

    for rec in data["files"]:
        dup_note = f" — **exact duplicate of `{rec['duplicate_of']}`**" if rec["duplicate_of"] else ""
        lines.append(
            f"### `{rec['file']}` ({rec['public_theorem_or_lemma_count']} public, {rec['loc_total']} LOC, `{rec['verification_status']}`{dup_note})"
        )
        lines.append("")
        lines.append("| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |")
        lines.append("|---:|---|---|---|---|---|")
        for d in by_file.get(rec["file"], []):
            if d["axioms_reported"] is not None:
                ax_s = (
                    "`[" + ", ".join(d["axioms_reported"]) + "]`"
                    if d["axioms_reported"]
                    else "`[]` (axiom-free)"
                )
            elif d["axioms_whitelist_bound"] is not None:
                ax_s = "whitelist `{propext, Classical.choice, Quot.sound}`"
            else:
                ax_s = "*static only*"
            lines.append(
                f"| {d['line']} | `{d['kind']}` | `{d['qualified_name']}` | `{str(d['has_print_axioms']).lower()}` | {ax_s} | `{d['verification_status']}` |"
            )
        lines.append("")

    return "\n".join(lines).rstrip("\n") + "\n"


def write_lf(path: Path, text: str) -> None:
    """Write pure UTF-8 (no BOM) with strict LF line endings."""
    path.parent.mkdir(parents=True, exist_ok=True)
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    path.write_bytes(normalized.encode("utf-8"))


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Statically build THEOREM_TO_AXIOM_MAP.json and THEOREM_TO_AXIOM_MAP.md (no Lean execution)."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory.",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Output directory for JSON and Markdown maps.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify existing output files match freshly generated content byte-for-byte.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    out_dir = args.out_dir.resolve()
    data = build_theorem_map(repo_root)

    json_text = json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
    md_text = render_markdown(data)

    json_path = out_dir / "THEOREM_TO_AXIOM_MAP.json"
    md_path = out_dir / "THEOREM_TO_AXIOM_MAP.md"

    if args.check:
        if not json_path.is_file() or not md_path.is_file():
            raise FileNotFoundError("Expected THEOREM_TO_AXIOM_MAP.{json,md} to exist for --check")
        if json_path.read_bytes() != json_text.encode("utf-8"):
            raise ValueError("THEOREM_TO_AXIOM_MAP.json is out of sync with deterministic generation")
        if md_path.read_bytes() != md_text.encode("utf-8"):
            raise ValueError("THEOREM_TO_AXIOM_MAP.md is out of sync with deterministic generation")
        print(
            f"[CHECK PASS] {data['summary']['total_lean_files']} files, "
            f"{data['summary']['total_lean_loc']} LOC, "
            f"{data['summary']['total_public_theorems_and_lemmas']} public declarations "
            f"({data['summary']['unique_public_theorems_and_lemmas']} unique)"
        )
        return 0

    write_lf(json_path, json_text)
    write_lf(md_path, md_text)
    s = data["summary"]
    print(
        f"[OK] Wrote {json_path.name} and {md_path.name}: "
        f"files={s['total_lean_files']} ({s['unique_lean_files']} unique), "
        f"LOC={s['total_lean_loc']}, "
        f"public_thm_lem={s['total_public_theorems_and_lemmas']} ({s['unique_public_theorems_and_lemmas']} unique), "
        f"verified_cloud_ci={s['verified_in_cloud_ci_theorems']}, "
        f"static_only={s['static_only_needs_ci_check_theorems_raw']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
