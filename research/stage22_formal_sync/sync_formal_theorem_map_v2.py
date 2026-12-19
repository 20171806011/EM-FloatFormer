#!/usr/bin/env python3
"""Cloud-CI Lean 4.36.0 Theorem Map & Axiom Provenance Synchronizer (Stage 22).

Pure Python static parser and provenance gatekeeper for:
  - research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean (frozen Cloud-CI module)
  - research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean (additive Cloud-CI module)

Design invariants:
  1. Never invokes `lean`, `lake`, `elan`, GPU, or network APIs.
  2. Never modifies frozen `research/stage22_evidence/FORMAL_THEOREM_MAP.json` or `.lean` files.
  3. Verifies zero banned tokens (`sorry`, `admit`, `axiom `, `native_decide`, `bv_decide`,
     plus `implemented_by`, `unsafe`, `Lean.ofReduceBool`, `sorryAx`) on comment-stripped code.
  4. Classifies every declaration strictly by `kind` in
     `{"theorem", "lemma", "proposition", "hardware_assumption"}`.
  5. Separates `CRT(256, 255)` noiseless algebraic existence from the `>= 30 dB` AWGN
     reliability hypothesis (Dot #58 clause #6).
  6. Keeps all `Stage22_CFO_Unwrap.lean` declarations at `ci_status = "PENDING_CLOUD_CI"`
     (holding verified public declaration count at `177`) unless an explicit valid HTTPS
     `--unwrap-ci-url` AND `--unwrap-ci-conclusion success` receipt is supplied.
  7. Emits deterministic, finite, UTF-8 (no BOM), pure-LF JSON with POSIX-relative paths only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from pathlib import Path
from typing import Any, Sequence
from urllib.parse import urlparse

SCHEMA_VERSION = "stage22_formal_theorem_map_sync_v2"
ALLOWED_AXIOMS: tuple[str, ...] = ("Classical.choice", "Quot.sound", "propext")
EXPECTED_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_LEAN_VERSION = "4.36.0"
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
BASELINE_VERIFIED_PUBLIC_COUNT = 177

FROZEN_MAP_REL = "research/stage22_evidence/FORMAL_THEOREM_MAP.json"
NONDEG_LEAN_REL = "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"
UNWRAP_LEAN_REL = "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean"
NONDEG_WORKFLOW_REL = ".github/workflows/stage22-cfo-nondeg-lean.yml"
UNWRAP_WORKFLOW_REL = ".github/workflows/stage22-cfo-unwrap-lean.yml"
DEFAULT_OUT_REL = "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json"

DECLARATION_KINDS: tuple[str, ...] = (
    "theorem",
    "lemma",
    "proposition",
    "hardware_assumption",
)

BANNED_TOKEN_SPECS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom ", re.compile(r"\baxiom\s+")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
)

IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)
DECL_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(private|protected)\s+)?(?:noncomputable\s+)?(theorem|lemma)\s+([A-Za-z0-9_.']+)"
)
DEF_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(private|protected)\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_.']+)"
)
PRINT_AXIOMS_RE = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)")
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)")
SECTION_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.']+))?")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?")
MOD_HEADING_RE = re.compile(r"^/-!\s*##\s*(.+?)\s*-/\s*$")

PLACEHOLDER_URL_TOKENS = frozenset({"pending", "todo", "tbd", "none", "null", "n/a", "placeholder"})


class BannedTokenError(ValueError):
    """Raised when a forbidden Lean token appears in comment-stripped source code."""

    def __init__(self, rel_path: str, hits: list[dict[str, Any]]) -> None:
        self.rel_path = rel_path
        self.hits = hits
        summary = ", ".join(f"{h['token']}@L{h['line']}" for h in hits[:8])
        super().__init__(f"Banned Lean token(s) detected in {rel_path}: {summary}")


class CIReceiptError(ValueError):
    """Raised when Cloud-CI receipt arguments are incomplete, malformed, or not `success`."""


# Explicit editorial/kind metadata for public declarations in Stage22 Lean modules.
# Every private `lemma` is automatically classified as `kind="lemma"`, `visibility="private"`.
PUBLIC_DECL_CLASSIFICATION: dict[str, dict[str, Any]] = {
    # Frozen Stage22_CFO_NonDeg.lean (Cloud CI Run 50314913121)
    "Stage22_CFO_NonDeg.edge_only_cfo_gauge_nonidentifiability": {
        "kind": "theorem",
        "paper_group": "paper_a_frozen_22b",
        "tag": "22B-1",
        "editorial_role": "frozen_baseline_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Edge-only phase gauge non-identifiability under arbitrary delta in R.",
        ],
    },
    "Stage22_CFO_NonDeg.intraburst_two_half_breaks_gauge": {
        "kind": "theorem",
        "paper_group": "paper_a_frozen_22b",
        "tag": "22B-2",
        "editorial_role": "frozen_baseline_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Unwrapped real-phase uniqueness only; complex exp(i*.) wrapping gap is closed by "
            "Stage22_CFO_Unwrap.two_half_complex_alias_iff.",
        ],
    },
    "Stage22_CFO_NonDeg.b2_nondeg64_zero_single_edge_mi": {
        "kind": "theorem",
        "paper_group": "paper_a_frozen_22b",
        "tag": "22B-3",
        "editorial_role": "frozen_baseline_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Covers k=1 single-edge mutual information only; multi-edge K4(Z4) subset lattice "
            "(incl. non-queried 2-bit M2 rewiring) is formalized in "
            "Stage22_CFO_Unwrap.b2_ksubset_component_homomorphism.",
        ],
    },
    "Stage22_CFO_NonDeg.b2_collapsible_edge_pairs_exact_count": {
        "kind": "theorem",
        "paper_group": "paper_a_frozen_22b",
        "tag": "22B-4",
        "editorial_role": "frozen_baseline_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Exact E12 x E12 partition: 72 collapsible, 48 shared-node, 24 four-distinct.",
        ],
    },
    "Stage22_CFO_NonDeg.deterministic_frontend_host_bound": {
        "kind": "proposition",
        "paper_group": "demoted_proposition",
        "tag": "22B-5",
        "editorial_role": "demoted_proposition_companion",
        "demoted_from_headline_theorem": True,
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Upper bound only (vacuous on weak hosts); demoted to Proposition 1 companion. "
            "Counted inside the immutable 177-declaration baseline Lean theorem total.",
        ],
    },
    # Additive Stage22_CFO_Unwrap.lean (PENDING_CLOUD_CI until valid green receipt)
    "Stage22_CFO_Unwrap.two_half_complex_alias_iff": {
        "kind": "theorem",
        "paper_group": "paper_a_flagship",
        "tag": "T1",
        "editorial_role": "paper_a_flagship_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Exact complex two-half alias lattice g' = g + k*pi/Delta_tau; pi/128 < 0.05 rad/sample.",
        ],
    },
    "Stage22_CFO_Unwrap.wrapped_phase_zero_slip_margin": {
        "kind": "lemma",
        "paper_group": "paper_a_flagship",
        "tag": "T1b",
        "editorial_role": "paper_a_supporting_lemma",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Labeled Theorem 1b in Lean docstring and Paper A Lemma (T1b) in UNWRAP_THEOREM_INDEX.md.",
        ],
    },
    "Stage22_CFO_Unwrap.full_burst_mf_global_identifiability": {
        "kind": "theorem",
        "paper_group": "paper_a_flagship",
        "tag": "T2",
        "editorial_role": "paper_a_flagship_theorem",
        "hardware_assumptions_ref": ["hw_assumption_flat_fading_nonvanishing_pilot"],
        "scope_notes": [
            "Requires explicit flat-fading non-vanishing pilot assumption (forall t, p t != 0).",
        ],
    },
    "Stage22_CFO_Unwrap.mf_8w_grid_branch_margin_and_concavity": {
        "kind": "theorem",
        "paper_group": "paper_a_flagship",
        "tag": "T3",
        "editorial_role": "paper_a_flagship_theorem",
        "hardware_assumptions_ref": ["hw_assumption_unit_modulus_even_window_pilot"],
        "scope_notes": [
            "Even window W=2H>=16 and unit-modulus pilot |p[t]|^2 = 1.",
        ],
    },
    "Stage22_CFO_Unwrap.b2_ksubset_component_homomorphism": {
        "kind": "theorem",
        "paper_group": "paper_a_flagship",
        "tag": "T4",
        "editorial_role": "paper_a_flagship_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "All 2^6=64 K4(Z4) undirected edge subsets: 23 (0-bit) / 1 (1-bit M3) / 40 (2-bit incl. M2).",
        ],
    },
    "Stage22_CFO_Unwrap.discrete_coboundary_blindness": {
        "kind": "theorem",
        "paper_group": "paper_a_flagship",
        "tag": "T5",
        "editorial_role": "paper_a_flagship_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Z4 coboundaries preserve 100% triangle cocycle closure while breaking cross-gauge truth.",
        ],
    },
    "Stage22_CFO_Unwrap.em2_k4_holonomy_contraction_factor": {
        "kind": "theorem",
        "paper_group": "paper_a_flagship",
        "tag": "T6",
        "editorial_role": "paper_a_flagship_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Linearized 2-layer EM2 contraction eigenvalue ((1-2*mu)/(1+2*mu))^2 in (0.157, 0.158).",
        ],
    },
    "Stage22_CFO_Unwrap.unitary_cfo_bargmann_invariance": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW1",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": ["hw_assumption_real_unitary_cp0_model"],
        "scope_notes": [
            "Global linear CFO acts as a unitary rotation leaving 3-point Bargmann triple invariant.",
        ],
    },
    "Stage22_CFO_Unwrap.centered_diff_cfo_real_holonomy_dichotomy": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW2",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": ["hw_assumption_real_unitary_cp0_model"],
        "scope_notes": [
            "Symmetric centered differential CFO yields purely real Dirichlet sums (Im W = 0).",
        ],
    },
    "Stage22_CFO_Unwrap.dd_unit_cp0_holonomy_zero": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW3",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": ["hw_assumption_real_unitary_cp0_model"],
        "scope_notes": [
            "Hard-sliced single-antenna QPSK CP^0 projection forces Im(W_012) = 0.",
        ],
    },
    "Stage22_CFO_Unwrap.qpsk_3blk_pythagorean_witness": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW4",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": ["hw_assumption_unsliced_3blk_qpsk_chirality"],
        "scope_notes": [
            "Un-sliced 3-block QPSK CURVED(+/-) gives W_c = (3 +/- 4i)/27 with identical norm 5/27.",
        ],
    },
    "Stage22_CFO_Unwrap.mf_wrong_branch_isi_perturbed": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW5",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": ["hw_assumption_bounded_isi_envelope"],
        "scope_notes": [
            "Deterministic envelope perturbation bound |e[t]| <= eps_ISI < eps_crit in (0.122179, 0.122180).",
        ],
    },
    "Stage22_CFO_Unwrap.dyadic_ladder_unwrapping": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW6",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": ["hw_assumption_crt_256_255_high_snr_30db"],
        "scope_notes": [
            "Combines noiseless algebraic coprime CRT(256,255) existence with dyadic lag-doubling ladder; "
            "AWGN reliability at >= 30 dB is a SEPARATE non-formalized noisy hypothesis (Dot #58 #6).",
        ],
        "crt_256_255_separation": {
            "policy_ref": "Dot2API_58_clause_6",
            "algebraic_existence": {
                "statement": "Noiseless coprime two-lag CRT uniqueness for (L1, L2) = (256, 255) "
                "with Nat.Coprime 256 255 and Bezout identity 1*256 + (-1)*255 = 1 on [-pi, pi).",
                "formalized_in_lean": True,
                "lean_declaration": "Stage22_CFO_Unwrap.dyadic_ladder_unwrapping",
                "noise_model": "noiseless_exact_complex_exponential",
                "follows_ci_status_of_module": True,
            },
            "noisy_reliability_hypothesis": {
                "statement": "Practical CRT(256, 255) unwrapping under AWGN requires SNR >= 30 dB "
                "because the Bezout margin pi/256 (~0.01227 rad) corresponds to 0.20*sigma at 0 dB, "
                "0.62*sigma at 10 dB, 1.96*sigma at 20 dB, and 6.20*sigma at 30 dB.",
                "tag": "HIGH_SNR_ONLY_GE_30DB",
                "formalized_in_lean": False,
                "ci_status": "NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS",
                "min_snr_db": 30,
                "bezout_margin_rad": round(math.pi / 256.0, 6),
                "margin_sigma_by_snr_db": {
                    "0": 0.20,
                    "10": 0.62,
                    "20": 1.96,
                    "30": 6.20,
                },
                "derives_from_algebraic_crt": False,
                "preferred_low_snr_alternative": "full_burst_mf_plus_dyadic_ladder",
            },
        },
    },
    "Stage22_CFO_Unwrap.q4_aliasing_and_aligned_start_blinding": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW7",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Q4 4th-power aliasing at k*pi/2 and aligned-start blinding (4 | st); Q4 is diagnostic-only.",
        ],
    },
    "Stage22_CFO_Unwrap.s4_two_neg_two_pos_cfo_pairing_law": {
        "kind": "theorem",
        "paper_group": "hardware_appendix",
        "tag": "HW8",
        "editorial_role": "hardware_appendix_theorem",
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Exact S4 (24 perms) 2-neg/2-pos CFO pairing law: four_distinct -> (8,0,8,8)/24 (1/3 floor).",
        ],
    },
    "Stage22_CFO_Unwrap.deterministic_frontend_host_prop1": {
        "kind": "proposition",
        "paper_group": "demoted_proposition",
        "tag": "PROP1",
        "editorial_role": "demoted_proposition",
        "demoted_from_headline_theorem": True,
        "hardware_assumptions_ref": [],
        "scope_notes": [
            "Demoted Proposition 1 complementing frozen 22B-5: epsilon/eta lower bound, constant-host "
            "collapse gamma_host=0, BF16 tvDist coupling, and dual FourDistinct parity s1 == s2 (mod 2).",
        ],
    },
}

# Explicit hardware / physical-channel assumptions strictly separated from Lean-proved theorems.
HARDWARE_ASSUMPTIONS: tuple[dict[str, Any], ...] = (
    {
        "id": "hw_assumption_flat_fading_nonvanishing_pilot",
        "name": "flat_fading_nonvanishing_pilot",
        "kind": "hardware_assumption",
        "lean_keyword": None,
        "ci_status": "ASSUMPTION_NOT_LEAN_THEOREM",
        "source_module": UNWRAP_LEAN_REL,
        "source_declaration": "Stage22_CFO_Unwrap.full_burst_mf_global_identifiability",
        "condition": "Flat fading across burst window with forall t : Fin (2*H), p t != 0.",
        "failure_mode_if_violated": "Deep frequency-selective nulls or dispersive multipath break exact cancellation.",
        "source_marker_regex": r"∀\s*t\s*:\s*Fin\s*\(2\s*\*\s*H\)\s*,\s*p\s*t\s*≠\s*0",
    },
    {
        "id": "hw_assumption_unit_modulus_even_window_pilot",
        "name": "unit_modulus_even_window_pilot",
        "kind": "hardware_assumption",
        "lean_keyword": None,
        "ci_status": "ASSUMPTION_NOT_LEAN_THEOREM",
        "source_module": UNWRAP_LEAN_REL,
        "source_declaration": "Stage22_CFO_Unwrap.mf_8w_grid_branch_margin_and_concavity",
        "condition": "Even correlation window W = 2*H >= 16 with unit-modulus pilot |p[t]|^2 = 1.",
        "failure_mode_if_violated": "Non-unit pilot envelopes shrink the 0.993574 vs 3/4 branch margin (see HW5).",
        "source_marker_regex": r"theorem\s+mf_8w_grid_branch_margin_and_concavity\s*\(H\s*:\s*ℕ\)\s*\(hH\s*:\s*8\s*≤\s*H\)",
    },
    {
        "id": "hw_assumption_bounded_isi_envelope",
        "name": "bounded_isi_envelope_lt_eps_crit",
        "kind": "hardware_assumption",
        "lean_keyword": None,
        "ci_status": "ASSUMPTION_NOT_LEAN_THEOREM",
        "source_module": UNWRAP_LEAN_REL,
        "source_declaration": "Stage22_CFO_Unwrap.mf_wrong_branch_isi_perturbed",
        "condition": "Bounded pilot envelope perturbation |e[t]| <= eps_ISI < eps_crit (~0.122180).",
        "failure_mode_if_violated": "Unmatched RRC / fractional timing interpolation (0.55-0.67) exceeds eps_crit.",
        "source_marker_regex": r"0\.122179.*ε_crit.*0\.122180",
    },
    {
        "id": "hw_assumption_crt_256_255_high_snr_30db",
        "name": "crt_256_255_high_snr_30db",
        "kind": "hardware_assumption",
        "lean_keyword": None,
        "ci_status": "NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS",
        "source_module": UNWRAP_LEAN_REL,
        "source_declaration": "Stage22_CFO_Unwrap.dyadic_ladder_unwrapping",
        "condition": "AWGN SNR >= 30 dB required for CRT(256, 255) Bezout phase margin pi/256 (~0.01227 rad; 6.20 sigma).",
        "failure_mode_if_violated": "Below ~30 dB (0.20 sigma @ 0 dB, 0.62 sigma @ 10 dB, 1.96 sigma @ 20 dB), wrap errors invalidate algebraic CRT.",
        "min_snr_db": 30,
        "source_marker_regex": r"HIGH_SNR_ONLY\s*>=\s*30\s*dB",
        "separated_from_algebraic_crt": True,
    },
    {
        "id": "hw_assumption_real_unitary_cp0_model",
        "name": "real_unitary_cp0_single_antenna_qpsk",
        "kind": "hardware_assumption",
        "lean_keyword": None,
        "ci_status": "ASSUMPTION_NOT_LEAN_THEOREM",
        "source_module": UNWRAP_LEAN_REL,
        "source_declaration": "Stage22_CFO_Unwrap.dd_unit_cp0_holonomy_zero",
        "condition": "Single-antenna hard-sliced QPSK projection (dd_unit -> CP^0) or symmetric centered differential CFO.",
        "failure_mode_if_violated": "Un-sliced multi-block complex pilots escape CP^0 and carry nonzero Im(W_c).",
        "source_marker_regex": r"theorem\s+dd_unit_cp0_holonomy_zero",
    },
    {
        "id": "hw_assumption_unsliced_3blk_qpsk_chirality",
        "name": "unsliced_3blk_qpsk_pilot_observation",
        "kind": "hardware_assumption",
        "lean_keyword": None,
        "ci_status": "ASSUMPTION_NOT_LEAN_THEOREM",
        "source_module": UNWRAP_LEAN_REL,
        "source_declaration": "Stage22_CFO_Unwrap.qpsk_3blk_pythagorean_witness",
        "condition": "Un-sliced complex pilot observation preserving sign of Im(W_c) (no dd_unit, no Z4 snapping).",
        "failure_mode_if_violated": "Hard-slicing or Z4 quantization erases angular chirality (+/- 0.9273 rad -> 0).",
        "source_marker_regex": r"theorem\s+qpsk_3blk_pythagorean_witness",
    },
)


def lf_bytes(raw: bytes) -> bytes:
    """Normalize CRLF/CR line endings to pure LF bytes without altering UTF-8 payload."""
    return raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def ensure_finite_json(value: Any, path: str = "$") -> None:
    """Recursively reject NaN, Infinity, or -Infinity floats."""
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"Non-finite float {value!r} at {path}")
    elif isinstance(value, dict):
        for k, v in value.items():
            ensure_finite_json(v, f"{path}.{k}")
    elif isinstance(value, (list, tuple)):
        for i, v in enumerate(value):
            ensure_finite_json(v, f"{path}[{i}]")


def strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- -/` block comments, preserving strings and newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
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
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def find_banned_tokens(clean_code: str) -> list[dict[str, Any]]:
    """Return every banned-token occurrence in comment-stripped Lean code."""
    hits: list[dict[str, Any]] = []
    for line_no, line in enumerate(clean_code.splitlines(), 1):
        for token, pattern in BANNED_TOKEN_SPECS:
            if pattern.search(line):
                hits.append(
                    {
                        "token": token,
                        "line": line_no,
                        "snippet": line.strip()[:120],
                    }
                )
    return hits


def _extract_preceding_doc(lines: list[str], decl_line_idx: int) -> str:
    j = decl_line_idx - 1
    while j >= 0 and not lines[j].strip():
        j -= 1
    if j < 0 or not lines[j].strip().endswith("-/"):
        return ""
    k = j
    while k >= 0 and "/--" not in lines[k] and "/-" not in lines[k]:
        k -= 1
    if k < 0 or "/--" not in lines[k]:
        return ""
    raw_doc = " ".join(part.strip() for part in lines[k : j + 1])
    raw_doc = raw_doc.replace("/--", "").replace("-/", "").strip()
    return re.sub(r"\s+", " ", raw_doc)[:280]


def _classify_declaration(
    qualified_name: str,
    visibility: str,
    lean_keyword: str,
) -> dict[str, Any]:
    meta = PUBLIC_DECL_CLASSIFICATION.get(qualified_name)
    if meta is not None:
        kind = meta["kind"]
        if kind not in DECLARATION_KINDS:
            raise ValueError(f"Invalid kind {kind!r} for {qualified_name}")
        return dict(meta)
    if visibility == "private":
        return {
            "kind": "lemma" if lean_keyword == "lemma" else "theorem",
            "paper_group": "private_helper",
            "tag": None,
            "editorial_role": "internal_proof_helper",
            "hardware_assumptions_ref": [],
            "scope_notes": [],
        }
    return {
        "kind": lean_keyword if lean_keyword in DECLARATION_KINDS else "theorem",
        "paper_group": "unclassified_public",
        "tag": None,
        "editorial_role": "unclassified_public_declaration",
        "hardware_assumptions_ref": [],
        "scope_notes": [],
    }


def parse_lean_text(text_lf: str, rel_path: str, *, strict_banned: bool = True) -> dict[str, Any]:
    """Static AST-like parse of a Lean 4 source string (zero Lean invocation)."""
    if "\r" in text_lf:
        text_lf = text_lf.replace("\r\n", "\n").replace("\r", "\n")
    clean = strip_lean_comments(text_lf)
    banned_hits = find_banned_tokens(clean)
    if strict_banned and banned_hits:
        raise BannedTokenError(rel_path, banned_hits)

    raw_lines = text_lf.splitlines()
    clean_lines = clean.splitlines()
    mathlib_modules = sorted(
        {
            imp.replace(".", "/") + ".lean"
            for imp in IMPORT_RE.findall(clean)
            if imp == "Mathlib" or imp.startswith("Mathlib.")
        }
    )

    scope_stack: list[tuple[str, str]] = []
    current_section_heading = ""
    declarations: list[dict[str, Any]] = []
    helper_definitions: list[dict[str, Any]] = []
    printed_targets: list[str] = []

    def current_namespace() -> str:
        return ".".join(name for kind, name in scope_stack if kind == "namespace")

    def qualify(ident: str) -> str:
        ns = current_namespace()
        if not ns or ident == ns or ident.startswith(ns + "."):
            return ident
        return f"{ns}.{ident}"

    for idx, clean_line in enumerate(clean_lines):
        raw_stripped = raw_lines[idx].strip() if idx < len(raw_lines) else ""
        m_heading = MOD_HEADING_RE.match(raw_stripped)
        if m_heading:
            current_section_heading = m_heading.group(1).strip()

        stripped = clean_line.strip()
        if not stripped:
            continue

        m_ns = NAMESPACE_RE.match(stripped)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = SECTION_RE.match(stripped)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            continue
        m_end = END_RE.match(stripped)
        if m_end:
            end_name = m_end.group(1)
            if scope_stack:
                if not end_name:
                    scope_stack.pop()
                else:
                    for pos in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[pos][1] == end_name:
                            del scope_stack[pos:]
                            break
            continue

        m_decl = DECL_RE.match(stripped)
        if m_decl:
            vis = m_decl.group(1) or "public"
            kw = m_decl.group(2)
            short_name = m_decl.group(3)
            qname = qualify(short_name)
            cls = _classify_declaration(qname, vis, kw)
            entry: dict[str, Any] = {
                "name": short_name,
                "qualified_name": qname,
                "file_path": rel_path,
                "line": idx + 1,
                "visibility": vis,
                "lean_keyword": kw,
                "kind": cls["kind"],
                "paper_group": cls["paper_group"],
                "tag": cls["tag"],
                "editorial_role": cls["editorial_role"],
                "section_heading": current_section_heading,
                "hardware_assumptions_ref": list(cls["hardware_assumptions_ref"]),
                "scope_notes": list(cls["scope_notes"]),
                "demoted_from_headline_theorem": bool(cls.get("demoted_from_headline_theorem", False)),
                "doc_summary": _extract_preceding_doc(raw_lines, idx) if vis != "private" else "",
            }
            if "crt_256_255_separation" in cls:
                entry["crt_256_255_separation"] = cls["crt_256_255_separation"]
            declarations.append(entry)
            continue

        m_print = PRINT_AXIOMS_RE.match(stripped)
        if m_print:
            printed_targets.append(qualify(m_print.group(1)))
            continue

        m_def = DEF_RE.match(stripped)
        if m_def:
            helper_definitions.append(
                {
                    "name": m_def.group(2),
                    "qualified_name": qualify(m_def.group(2)),
                    "visibility": m_def.group(1) or "public",
                    "line": idx + 1,
                }
            )

    public_decls = [d for d in declarations if d["visibility"] != "private"]
    public_names = {d["qualified_name"] for d in public_decls}
    printed_set = set(printed_targets)
    dup_prints = len(printed_targets) != len(printed_set)
    print_parity_ok = (not dup_prints) and (printed_set == public_names)

    for d in declarations:
        if d["visibility"] != "private":
            d["has_print_axioms"] = d["qualified_name"] in printed_set
        else:
            d["has_print_axioms"] = False

    non_empty_loc = sum(1 for ln in raw_lines if ln.strip())
    non_empty_code_loc = sum(1 for ln in clean_lines if ln.strip())

    return {
        "file_path": rel_path,
        "total_loc": len(raw_lines),
        "non_empty_loc": non_empty_loc,
        "non_empty_code_loc": non_empty_code_loc,
        "mathlib_modules": mathlib_modules,
        "mathlib_import_count": len(mathlib_modules),
        "banned_token_hits": len(banned_hits),
        "banned_tokens_found": banned_hits,
        "banned_tokens_checked": [name for name, _ in BANNED_TOKEN_SPECS],
        "declarations": declarations,
        "helper_definitions_count": len(helper_definitions),
        "print_axioms_targets": printed_targets,
        "print_axioms_duplicate": dup_prints,
        "print_axioms_missing": sorted(public_names - printed_set),
        "print_axioms_extra": sorted(printed_set - public_names),
        "print_axioms_parity_ok": print_parity_ok,
    }


def parse_lean_module(repo_root: Path, rel_path: str, *, strict_banned: bool = True) -> dict[str, Any]:
    abs_path = (repo_root / rel_path).resolve()
    if not abs_path.is_file():
        raise FileNotFoundError(f"Missing Lean module: {rel_path}")
    raw = abs_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM detected in {rel_path}")
    raw_lf = lf_bytes(raw)
    text_lf = raw_lf.decode("utf-8")
    parsed = parse_lean_text(text_lf, rel_path, strict_banned=strict_banned)
    if not parsed["print_axioms_parity_ok"]:
        raise ValueError(
            f"`#print axioms` parity check failed in {rel_path}: "
            f"missing={parsed['print_axioms_missing']}, "
            f"extra={parsed['print_axioms_extra']}, "
            f"duplicate={parsed['print_axioms_duplicate']}"
        )
    parsed["sha256"] = sha256_hex(raw_lf)
    parsed["sha256_crlf"] = sha256_hex(raw_lf.replace(b"\n", b"\r\n"))
    parsed["working_tree_eol"] = "CRLF" if b"\r\n" in raw else "LF"
    parsed["text_lf_bytes_len"] = len(raw_lf)
    return parsed


def _verify_source_markers(unwrap_text_lf: str) -> list[dict[str, Any]]:
    """Verify each explicit hardware assumption marker is anchored in Lean source text."""
    verified: list[dict[str, Any]] = []
    for item in HARDWARE_ASSUMPTIONS:
        rec = {k: v for k, v in item.items() if k != "source_marker_regex"}
        match = re.search(item["source_marker_regex"], unwrap_text_lf)
        if not match:
            raise ValueError(
                f"Hardware assumption anchor not found in {UNWRAP_LEAN_REL}: {item['id']}"
            )
        rec["source_line"] = unwrap_text_lf[: match.start()].count("\n") + 1
        rec["anchor_verified"] = True
        verified.append(rec)
    return verified


def _verify_workflow_pins(repo_root: Path, rel_path: str, target_lean_rel: str) -> dict[str, Any]:
    wf_path = repo_root / rel_path
    if not wf_path.is_file():
        return {"workflow_path": rel_path, "present": False, "pins_ok": False}
    txt = lf_bytes(wf_path.read_bytes()).decode("utf-8")
    has_mathlib = EXPECTED_MATHLIB_REV in txt
    has_target = target_lean_rel in txt
    has_audit = "scripts/ci/stage12_math_lean_audit.py" in txt
    has_lean_label = EXPECTED_LEAN_VERSION in txt
    return {
        "workflow_path": rel_path,
        "present": True,
        "pins_ok": has_mathlib and has_target and has_audit and has_lean_label,
        "mathlib_rev_pinned": has_mathlib,
        "target_file_referenced": has_target,
        "audit_script_referenced": has_audit,
        "lean_version_referenced": has_lean_label,
    }


def _is_valid_https_ci_url(url: str) -> bool:
    u = url.strip()
    if not u or u.lower() in PLACEHOLDER_URL_TOKENS or any(ch.isspace() for ch in u):
        return False
    parsed = urlparse(u)
    if parsed.scheme != "https":
        return False
    if not parsed.netloc or "." not in parsed.netloc or parsed.netloc.startswith("."):
        return False
    if not parsed.path or parsed.path == "/":
        return False
    return True


def validate_ci_receipt(
    *,
    unwrap_ci_url: str | None,
    unwrap_ci_conclusion: str | None,
    unwrap_ci_run_id: str | None = None,
    unwrap_ci_job_id: str | None = None,
    unwrap_ci_commit: str | None = None,
    unwrap_ci_cert_json: Path | None = None,
    expected_unwrap_sha256: str | None = None,
    expected_unwrap_sha256_crlf: str | None = None,
    expected_public_theorems: set[str] | None = None,
) -> dict[str, Any]:
    """Validate optional Cloud-CI receipt for Stage22_CFO_Unwrap.lean (strict fail-closed).

    Returns {"upgraded": False, ...} when NO receipt arguments are passed.
    Raises CIReceiptError if partial, invalid, non-HTTPS, or non-`success` receipt args are passed.
    """
    any_flag = any(
        val is not None
        for val in (
            unwrap_ci_url,
            unwrap_ci_conclusion,
            unwrap_ci_run_id,
            unwrap_ci_job_id,
            unwrap_ci_commit,
            unwrap_ci_cert_json,
        )
    )
    if not any_flag:
        return {
            "upgraded": False,
            "status": "PENDING_CLOUD_CI",
            "url": None,
            "conclusion": None,
            "run_id": None,
            "job_id": None,
            "commit": None,
            "cert_verified": False,
            "cert_sha256": None,
            "axiom_provenance_source": "none_pending_cloud_ci",
        }

    if not unwrap_ci_url or not unwrap_ci_conclusion:
        raise CIReceiptError(
            "Both --unwrap-ci-url and --unwrap-ci-conclusion success are required to upgrade "
            "Stage22_CFO_Unwrap.lean; refusing to bump verified count from 177."
        )
    url = unwrap_ci_url.strip()
    conclusion = unwrap_ci_conclusion.strip()
    if not _is_valid_https_ci_url(url):
        raise CIReceiptError(
            f"Invalid --unwrap-ci-url {url!r}: expected a concrete https://<host>/<path> URL."
        )
    if conclusion != "success":
        raise CIReceiptError(
            f"Refusing to bump verified count from 177: --unwrap-ci-conclusion={conclusion!r} != 'success'."
        )

    run_id_val: int | str | None = None
    if unwrap_ci_run_id is not None:
        s = str(unwrap_ci_run_id).strip()
        if not s:
            raise CIReceiptError("--unwrap-ci-run-id cannot be empty.")
        run_id_val = int(s) if s.isdigit() else s

    job_id_val: int | str | None = None
    if unwrap_ci_job_id is not None:
        s = str(unwrap_ci_job_id).strip()
        if not s:
            raise CIReceiptError("--unwrap-ci-job-id cannot be empty.")
        job_id_val = int(s) if s.isdigit() else s

    commit_val: str | None = None
    if unwrap_ci_commit is not None:
        c = unwrap_ci_commit.strip()
        if not re.fullmatch(r"[0-9a-fA-F]{7,40}", c):
            raise CIReceiptError(f"Invalid --unwrap-ci-commit {c!r}: expected 7-40 hex chars.")
        commit_val = c.lower()

    cert_verified = False
    cert_sha256: str | None = None
    axiom_map: dict[str, list[str]] | None = None
    axiom_source = "receipt_url_only_no_cert_json"

    if unwrap_ci_cert_json is not None:
        cert_bytes = unwrap_ci_cert_json.read_bytes()
        if cert_bytes.startswith(b"\xef\xbb\xbf"):
            raise CIReceiptError("UTF-8 BOM detected in --unwrap-ci-cert-json.")
        cert_lf = lf_bytes(cert_bytes)
        cert_sha256 = sha256_hex(cert_lf)
        cert_data = json.loads(cert_lf.decode("utf-8"))
        ensure_finite_json(cert_data)
        if cert_data.get("status") != "PASS":
            raise CIReceiptError(f"Certificate JSON status {cert_data.get('status')!r} != 'PASS'.")
        if cert_data.get("lean_version") != EXPECTED_LEAN_VERSION:
            raise CIReceiptError(
                f"Certificate lean_version {cert_data.get('lean_version')!r} != {EXPECTED_LEAN_VERSION!r}."
            )
        if cert_data.get("mathlib4_rev") != EXPECTED_MATHLIB_REV:
            raise CIReceiptError(
                f"Certificate mathlib4_rev {cert_data.get('mathlib4_rev')!r} != {EXPECTED_MATHLIB_REV!r}."
            )
        matching_files = [
            f for f in cert_data.get("files", []) if f.get("file") == UNWRAP_LEAN_REL
        ]
        if len(matching_files) != 1:
            raise CIReceiptError(
                f"Certificate JSON must contain exactly 1 entry for {UNWRAP_LEAN_REL}."
            )
        fentry = matching_files[0]
        allowed_shas = {
            s for s in (expected_unwrap_sha256, expected_unwrap_sha256_crlf) if s
        }
        if allowed_shas and fentry.get("sha256") not in allowed_shas:
            raise CIReceiptError(
                f"Certificate SHA-256 mismatch for {UNWRAP_LEAN_REL}: "
                f"{fentry.get('sha256')!r} not in {sorted(allowed_shas)!r}."
            )
        thms = fentry.get("theorems")
        if not isinstance(thms, dict):
            raise CIReceiptError("Certificate JSON missing `theorems` dictionary.")
        if expected_public_theorems is not None and set(thms) != expected_public_theorems:
            raise CIReceiptError(
                f"Certificate theorem set mismatch: "
                f"missing={sorted(expected_public_theorems - set(thms))}, "
                f"extra={sorted(set(thms) - expected_public_theorems)}."
            )
        allowed_set = set(ALLOWED_AXIOMS)
        checked_map: dict[str, list[str]] = {}
        for tname, ax_list in sorted(thms.items()):
            if not isinstance(ax_list, list) or not all(isinstance(a, str) for a in ax_list):
                raise CIReceiptError(f"Invalid axioms list for {tname}.")
            if "sorryAx" in ax_list or "Lean.ofReduceBool" in ax_list:
                raise CIReceiptError(f"Prohibited kernel axiom in cert for {tname}: {ax_list}.")
            extra_ax = sorted(set(ax_list) - allowed_set)
            if extra_ax:
                raise CIReceiptError(f"Disallowed axioms in cert for {tname}: {extra_ax}.")
            checked_map[tname] = sorted(ax_list)
        axiom_map = checked_map
        cert_verified = True
        axiom_source = "cloud_ci_cert_json_verified"

    return {
        "upgraded": True,
        "status": "VERIFIED_IN_CLOUD_CI",
        "url": url,
        "conclusion": conclusion,
        "run_id": run_id_val,
        "job_id": job_id_val,
        "commit": commit_val,
        "cert_verified": cert_verified,
        "cert_sha256": cert_sha256,
        "axiom_map": axiom_map,
        "axiom_provenance_source": axiom_source,
    }


def _count_by_kind(items: Sequence[dict[str, Any]]) -> dict[str, int]:
    counts = {k: 0 for k in DECLARATION_KINDS}
    for it in items:
        counts[it["kind"]] += 1
    return counts


def _module_summary(parsed: dict[str, Any], ci_status: str, ci_meta: dict[str, Any]) -> dict[str, Any]:
    decls = parsed["declarations"]
    pub = [d for d in decls if d["visibility"] != "private"]
    priv = [d for d in decls if d["visibility"] == "private"]
    return {
        "file_path": parsed["file_path"],
        "sha256": parsed["sha256"],
        "working_tree_eol": parsed["working_tree_eol"],
        "total_loc": parsed["total_loc"],
        "non_empty_loc": parsed["non_empty_loc"],
        "non_empty_code_loc": parsed["non_empty_code_loc"],
        "mathlib_import_count": parsed["mathlib_import_count"],
        "mathlib_modules": parsed["mathlib_modules"],
        "banned_token_hits": parsed["banned_token_hits"],
        "banned_tokens_checked": parsed["banned_tokens_checked"],
        "print_axioms_parity_ok": parsed["print_axioms_parity_ok"],
        "helper_definitions_count": parsed["helper_definitions_count"],
        "total_declarations": len(decls),
        "public_declarations_count": len(pub),
        "private_declarations_count": len(priv),
        "public_by_kind": _count_by_kind(pub),
        "private_by_kind": _count_by_kind(priv),
        "lean_keyword_counts": {
            "public_theorem": sum(1 for d in pub if d["lean_keyword"] == "theorem"),
            "public_lemma": sum(1 for d in pub if d["lean_keyword"] == "lemma"),
            "private_theorem": sum(1 for d in priv if d["lean_keyword"] == "theorem"),
            "private_lemma": sum(1 for d in priv if d["lean_keyword"] == "lemma"),
        },
        "ci_status": ci_status,
        "ci_provenance": ci_meta,
    }


def _attach_ci_to_declarations(
    decls: Sequence[dict[str, Any]],
    ci_status: str,
    ci_url: str | None,
    axiom_map: dict[str, list[str]] | None,
    axiom_source: str,
) -> list[dict[str, Any]]:
    enriched: list[dict[str, Any]] = []
    for d in decls:
        row = dict(d)
        row["ci_status"] = ci_status
        row["ci_url"] = ci_url
        if row["visibility"] != "private":
            if axiom_map is not None and row["qualified_name"] in axiom_map:
                row["verified_axioms"] = list(axiom_map[row["qualified_name"]])
                row["axiom_provenance_source"] = axiom_source
            else:
                row["verified_axioms"] = None
                row["axiom_provenance_source"] = axiom_source
        else:
            row["verified_axioms"] = None
            row["axiom_provenance_source"] = "private_helper_transitive_in_module"
        enriched.append(row)
    return enriched


def build_formal_theorem_map_v2(
    repo_root: Path,
    *,
    unwrap_ci_url: str | None = None,
    unwrap_ci_conclusion: str | None = None,
    unwrap_ci_run_id: str | None = None,
    unwrap_ci_job_id: str | None = None,
    unwrap_ci_commit: str | None = None,
    unwrap_ci_cert_json: Path | None = None,
) -> dict[str, Any]:
    """Build FORMAL_THEOREM_MAP_V2 dictionary from read-only repository inputs."""
    repo_root = repo_root.resolve()

    frozen_path = repo_root / FROZEN_MAP_REL
    if not frozen_path.is_file():
        raise FileNotFoundError(f"Missing frozen baseline map: {FROZEN_MAP_REL}")
    frozen_bytes = frozen_path.read_bytes()
    frozen_lf = lf_bytes(frozen_bytes)
    frozen_map = json.loads(frozen_lf.decode("utf-8"))
    ensure_finite_json(frozen_map)

    verified_tier = next(
        (t for t in frozen_map.get("by_ci_status", []) if t.get("ci_status") == "VERIFIED_IN_CLOUD_CI"),
        None,
    )
    if verified_tier is None:
        raise ValueError("Frozen map missing VERIFIED_IN_CLOUD_CI summary tier.")
    baseline_verified_public = int(verified_tier["public_declarations_count"])
    baseline_verified_files = int(verified_tier["file_count"])
    baseline_verified_private_lemmas = int(verified_tier["private_lemma_count"])
    if baseline_verified_public != BASELINE_VERIFIED_PUBLIC_COUNT:
        raise ValueError(
            f"Unexpected baseline verified count: {baseline_verified_public} != {BASELINE_VERIFIED_PUBLIC_COUNT}"
        )

    frozen_nondeg_entries = [
        f for f in frozen_map.get("files", []) if f.get("file_path") == NONDEG_LEAN_REL
    ]
    if len(frozen_nondeg_entries) != 1:
        raise ValueError(f"Frozen map must have exactly 1 entry for {NONDEG_LEAN_REL}.")
    frozen_nondeg = frozen_nondeg_entries[0]

    nondeg_parsed = parse_lean_module(repo_root, NONDEG_LEAN_REL, strict_banned=True)
    unwrap_parsed = parse_lean_module(repo_root, UNWRAP_LEAN_REL, strict_banned=True)

    if nondeg_parsed["sha256"] != frozen_nondeg["sha256"]:
        raise ValueError(
            f"Frozen {NONDEG_LEAN_REL} SHA-256 drift detected: "
            f"{nondeg_parsed['sha256']} != {frozen_nondeg['sha256']}"
        )

    nondeg_pub_count = sum(1 for d in nondeg_parsed["declarations"] if d["visibility"] != "private")
    if nondeg_pub_count != int(frozen_nondeg["public_declarations_count"]):
        raise ValueError(
            f"Frozen {NONDEG_LEAN_REL} public count drift: "
            f"{nondeg_pub_count} != {frozen_nondeg['public_declarations_count']}"
        )

    unwrap_text_lf = lf_bytes((repo_root / UNWRAP_LEAN_REL).read_bytes()).decode("utf-8")
    hw_assumptions = _verify_source_markers(unwrap_text_lf)

    unwrap_pub_names = {
        d["qualified_name"] for d in unwrap_parsed["declarations"] if d["visibility"] != "private"
    }
    receipt = validate_ci_receipt(
        unwrap_ci_url=unwrap_ci_url,
        unwrap_ci_conclusion=unwrap_ci_conclusion,
        unwrap_ci_run_id=unwrap_ci_run_id,
        unwrap_ci_job_id=unwrap_ci_job_id,
        unwrap_ci_commit=unwrap_ci_commit,
        unwrap_ci_cert_json=unwrap_ci_cert_json,
        expected_unwrap_sha256=unwrap_parsed["sha256"],
        expected_unwrap_sha256_crlf=unwrap_parsed["sha256_crlf"],
        expected_public_theorems=unwrap_pub_names,
    )

    nondeg_wf = _verify_workflow_pins(repo_root, NONDEG_WORKFLOW_REL, NONDEG_LEAN_REL)
    unwrap_wf = _verify_workflow_pins(repo_root, UNWRAP_WORKFLOW_REL, UNWRAP_LEAN_REL)

    nondeg_run_id = frozen_nondeg.get("verified_cloud_ci_run_id")
    nondeg_job_id = frozen_nondeg.get("verified_cloud_ci_job_id")
    nondeg_commit = frozen_nondeg.get("verified_commit")
    nondeg_ci_meta = {
        "ci_status": "VERIFIED_IN_CLOUD_CI",
        "workflow": NONDEG_WORKFLOW_REL,
        "workflow_pins_ok": nondeg_wf["pins_ok"],
        "run_id": nondeg_run_id,
        "job_id": nondeg_job_id,
        "commit": nondeg_commit,
        "axiom_whitelist_policy": list(ALLOWED_AXIOMS),
        "axiom_provenance_source": "frozen_formal_theorem_map_baseline",
    }

    unwrap_ci_status = receipt["status"]
    unwrap_ci_meta = {
        "ci_status": unwrap_ci_status,
        "workflow": UNWRAP_WORKFLOW_REL,
        "workflow_pins_ok": unwrap_wf["pins_ok"],
        "url": receipt["url"],
        "conclusion": receipt["conclusion"],
        "run_id": receipt["run_id"],
        "job_id": receipt["job_id"],
        "commit": receipt["commit"],
        "cert_verified": receipt["cert_verified"],
        "cert_sha256": receipt["cert_sha256"],
        "axiom_whitelist_policy": list(ALLOWED_AXIOMS),
        "axiom_provenance_source": receipt["axiom_provenance_source"],
    }

    nondeg_decls = _attach_ci_to_declarations(
        nondeg_parsed["declarations"],
        "VERIFIED_IN_CLOUD_CI",
        None,
        None,
        "frozen_formal_theorem_map_baseline",
    )
    unwrap_decls = _attach_ci_to_declarations(
        unwrap_parsed["declarations"],
        unwrap_ci_status,
        receipt["url"],
        receipt.get("axiom_map"),
        receipt["axiom_provenance_source"],
    )

    all_lean_decls = nondeg_decls + unwrap_decls
    unwrap_pub_decls = [d for d in unwrap_decls if d["visibility"] != "private"]
    unwrap_priv_decls = [d for d in unwrap_decls if d["visibility"] == "private"]
    nondeg_pub_decls = [d for d in nondeg_decls if d["visibility"] != "private"]

    # Baseline 177 breakdown: 172 other frozen Cloud-CI theorems + 4 NonDeg theorems + 1 NonDeg demoted proposition.
    other_verified_public = baseline_verified_public - len(nondeg_pub_decls)
    verified_public_decls_delta = len(unwrap_pub_decls) if receipt["upgraded"] else 0
    verified_public_total = baseline_verified_public + verified_public_decls_delta
    verified_file_count = baseline_verified_files + (1 if receipt["upgraded"] else 0)
    verified_private_lemmas = baseline_verified_private_lemmas + (
        len(unwrap_priv_decls) if receipt["upgraded"] else 0
    )

    pending_pub_count = 0 if receipt["upgraded"] else len(unwrap_pub_decls)
    pending_priv_count = 0 if receipt["upgraded"] else len(unwrap_priv_decls)
    pending_file_count = 0 if receipt["upgraded"] else 1

    # Verified breakdown by `kind` (never counts hardware_assumption entries inside Lean totals).
    verified_nondeg_kind = _count_by_kind(nondeg_pub_decls)
    unwrap_pub_kind = _count_by_kind(unwrap_pub_decls)
    verified_by_kind = {
        "theorem": other_verified_public
        + verified_nondeg_kind["theorem"]
        + (unwrap_pub_kind["theorem"] if receipt["upgraded"] else 0),
        "lemma": verified_nondeg_kind["lemma"]
        + (unwrap_pub_kind["lemma"] if receipt["upgraded"] else 0),
        "proposition": verified_nondeg_kind["proposition"]
        + (unwrap_pub_kind["proposition"] if receipt["upgraded"] else 0),
        "hardware_assumption": 0,
    }
    pending_by_kind = {
        k: (0 if receipt["upgraded"] else unwrap_pub_kind[k]) for k in DECLARATION_KINDS
    }

    crt_decl = next(
        d for d in unwrap_pub_decls if d["name"] == "dyadic_ladder_unwrapping"
    )
    crt_split = crt_decl["crt_256_255_separation"]

    # Preserve non-verified historical archive tier counts strictly untouched and segregated.
    historical_tiers = [
        {
            "ci_status": t["ci_status"],
            "file_count": int(t["file_count"]),
            "public_declarations_count": int(t["public_declarations_count"]),
            "total_declarations": int(t["total_declarations"]),
        }
        for t in frozen_map.get("by_ci_status", [])
        if t.get("ci_status") != "VERIFIED_IN_CLOUD_CI"
    ]

    result: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "scan_method": "static_python_ast_regex_zero_local_lean_execution",
        "local_lean_executed": False,
        "frozen_baseline_map": FROZEN_MAP_REL,
        "frozen_baseline_map_sha256": sha256_hex(frozen_lf),
        "frozen_baseline_base_commit": frozen_map.get("base_commit_full"),
        "lean_toolchain_cloud": EXPECTED_LEAN_TOOLCHAIN,
        "mathlib4_pinned_commit": EXPECTED_MATHLIB_REV,
        "axiom_whitelist": list(ALLOWED_AXIOMS),
        "banned_tokens_checked": [name for name, _ in BANNED_TOKEN_SPECS],
        "declaration_kinds": list(DECLARATION_KINDS),
        "ci_gate_status": (
            "UPGRADED_WITH_CLOUD_CI_RECEIPT"
            if receipt["upgraded"]
            else "HOLD_COUNT_AT_177_PENDING_CLOUD_CI"
        ),
        "accounting": {
            "baseline_verified_public_count": baseline_verified_public,
            "baseline_verified_file_count": baseline_verified_files,
            "baseline_verified_private_lemma_count": baseline_verified_private_lemmas,
            "verified_public_declarations_count": verified_public_total,
            "verified_lean_theorem_keyword_count": verified_public_total,
            "verified_public_declarations_delta": verified_public_decls_delta,
            "verified_file_count": verified_file_count,
            "verified_private_lemma_count": verified_private_lemmas,
            "pending_public_declarations_count": pending_pub_count,
            "pending_private_lemma_count": pending_priv_count,
            "pending_file_count": pending_file_count,
            "verified_public_by_kind": verified_by_kind,
            "pending_public_by_kind": pending_by_kind,
            "hardware_assumptions_count_excluded_from_lean_total": len(hw_assumptions),
            "stage22_unwrap_paper_a_flagship_theorem_count": sum(
                1 for d in unwrap_pub_decls if d["paper_group"] == "paper_a_flagship"
            ),
            "stage22_unwrap_hardware_appendix_count": sum(
                1 for d in unwrap_pub_decls if d["paper_group"] == "hardware_appendix"
            ),
            "stage22_unwrap_demoted_proposition_count": sum(
                1 for d in unwrap_pub_decls if d["paper_group"] == "demoted_proposition"
            ),
            "dot58_note": (
                (
                    "Upgraded via verified Cloud-CI receipt and kernel axiom certificate: "
                    "177 frozen 11-file baseline + 16 newly verified public declarations in "
                    f"Stage22_CFO_Unwrap.lean ({len(unwrap_priv_decls)} private helper lemmas) "
                    "= 193 verified public declarations (paper role split: 190 theorems, 1 lemma T1b, "
                    "2 demoted propositions; excluding 6 explicit hardware assumptions; "
                    "CRT(256,255) >= 30 dB AWGN reliability remains an empirical hypothesis)."
                )
                if receipt["upgraded"]
                else (
                    "Dot #58 clause #6 cited 177->185 for an earlier 8-headline T1-T8 sketch. "
                    "The actual Stage22_CFO_Unwrap.lean module contains 16 public Lean declarations "
                    "(6 flagship theorems + 1 flagship lemma T1b + 8 hardware appendix theorems + "
                    f"1 demoted Proposition 1) and {len(unwrap_priv_decls)} private helper lemmas. "
                    "Verified count stays strictly at 177 until a valid green Cloud-CI receipt "
                    "upgrades all 16 public declarations to 193 (reported separately by kind, "
                    "excluding 6 hardware assumptions)."
                )
            ),
        },
        "unwrap_ci_receipt": {
            "upgraded": receipt["upgraded"],
            "status": receipt["status"],
            "url": receipt["url"],
            "conclusion": receipt["conclusion"],
            "run_id": receipt["run_id"],
            "job_id": receipt["job_id"],
            "commit": receipt["commit"],
            "cert_verified": receipt["cert_verified"],
            "cert_sha256": receipt["cert_sha256"],
            "axiom_provenance_source": receipt["axiom_provenance_source"],
        },
        "crt_256_255_policy_split": crt_split,
        "by_ci_status": [
            {
                "ci_status": "VERIFIED_IN_CLOUD_CI",
                "file_count": verified_file_count,
                "public_declarations_count": verified_public_total,
                "private_lemma_count": verified_private_lemmas,
            },
            {
                "ci_status": "PENDING_CLOUD_CI",
                "file_count": pending_file_count,
                "public_declarations_count": pending_pub_count,
                "private_lemma_count": pending_priv_count,
            },
            *historical_tiers,
        ],
        "workflows": {
            "stage22_cfo_nondeg": nondeg_wf,
            "stage22_cfo_unwrap": unwrap_wf,
        },
        "stage22_modules": [
            _module_summary(nondeg_parsed, "VERIFIED_IN_CLOUD_CI", nondeg_ci_meta),
            _module_summary(unwrap_parsed, unwrap_ci_status, unwrap_ci_meta),
        ],
        "hardware_assumptions": hw_assumptions,
        "declarations": all_lean_decls + hw_assumptions,
        "banned_token_audit": {
            "all_clean": (
                nondeg_parsed["banned_token_hits"] == 0 and unwrap_parsed["banned_token_hits"] == 0
            ),
            "modules": {
                NONDEG_LEAN_REL: {
                    "banned_token_hits": nondeg_parsed["banned_token_hits"],
                    "print_axioms_parity_ok": nondeg_parsed["print_axioms_parity_ok"],
                },
                UNWRAP_LEAN_REL: {
                    "banned_token_hits": unwrap_parsed["banned_token_hits"],
                    "print_axioms_parity_ok": unwrap_parsed["print_axioms_parity_ok"],
                },
            },
        },
    }
    ensure_finite_json(result)
    return result


def write_json_lf(path: Path, data: dict[str, Any]) -> None:
    ensure_finite_json(data)
    payload = json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(payload.encode("utf-8"))


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Static Python synchronizer for Stage 22 Lean 4.36.0 theorem map and "
            "Cloud-CI axiom provenance (never runs lean/lake/elan locally)."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root path (defaults to two levels above this script).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help=f"Output JSON path (defaults to <repo-root>/{DEFAULT_OUT_REL}).",
    )
    parser.add_argument(
        "--unwrap-ci-url",
        type=str,
        default=None,
        help="HTTPS GitHub Actions run URL for Stage22_CFO_Unwrap.lean.",
    )
    parser.add_argument(
        "--unwrap-ci-conclusion",
        type=str,
        default=None,
        help="Cloud-CI conclusion string; must equal 'success' to upgrade from PENDING_CLOUD_CI.",
    )
    parser.add_argument("--unwrap-ci-run-id", type=str, default=None)
    parser.add_argument("--unwrap-ci-job-id", type=str, default=None)
    parser.add_argument("--unwrap-ci-commit", type=str, default=None)
    parser.add_argument(
        "--unwrap-ci-cert-json",
        type=Path,
        default=None,
        help="Optional stage12_math_lean_audit.py certificate JSON for exact axiom-map verification.",
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Run static audits and build map in memory without writing --out.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    out_path = args.out.resolve() if args.out is not None else (repo_root / DEFAULT_OUT_REL)

    try:
        doc = build_formal_theorem_map_v2(
            repo_root,
            unwrap_ci_url=args.unwrap_ci_url,
            unwrap_ci_conclusion=args.unwrap_ci_conclusion,
            unwrap_ci_run_id=args.unwrap_ci_run_id,
            unwrap_ci_job_id=args.unwrap_ci_job_id,
            unwrap_ci_commit=args.unwrap_ci_commit,
            unwrap_ci_cert_json=args.unwrap_ci_cert_json,
        )
    except (BannedTokenError, CIReceiptError, ValueError, FileNotFoundError) as exc:
        print(f"[ERROR] {exc}", file=sys.stderr)
        return 2

    if not args.check_only:
        write_json_lf(out_path, doc)

    acc = doc["accounting"]
    print(
        f"[OK] gate={doc['ci_gate_status']} "
        f"verified_public={acc['verified_public_declarations_count']} "
        f"pending_public={acc['pending_public_declarations_count']} "
        f"hw_assumptions={acc['hardware_assumptions_count_excluded_from_lean_total']} "
        f"banned_hits=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
