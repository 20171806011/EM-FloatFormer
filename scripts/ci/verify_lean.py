"""Unified Lean 4.36.0 verifier for all EM-FloatFormer packages and Stage 9B extensions."""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Sequence

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
BANNED_TOKENS_RE = re.compile(r"\b(sorry|admit|native_decide|implemented_by|unsafe|axiom)\b")
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)
AXIOM_DEP_RE = re.compile(r"'([A-Za-z0-9_.']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
AXIOM_NONE_RE = re.compile(r"'([A-Za-z0-9_.']+)' does not depend on any axioms")
VERSION_RE = re.compile(r"Lean \(version ([^, )]+)")


@dataclass(frozen=True)
class LeanTarget:
    rel_path: str
    package: str
    uses_mathlib: bool
    warning_as_error: bool
    expected_theorems: tuple[str, ...]
    allow_empty_axioms: bool = False
    use_stage9a_runner: bool = False


REGISTERED_TARGETS: tuple[LeanTarget, ...] = (
    LeanTarget(
        rel_path="research/stage8_math_optimal/lean4/Stage8Math/Prelude.lean",
        package="Stage8Math.Prelude",
        uses_mathlib=True,
        warning_as_error=True,
        expected_theorems=(
            "Stage8Math.Prelude.gaussGain_concave",
            "Stage8Math.Prelude.decorr_phase_boundary",
            "Stage8Math.Prelude.decorr_archival_irreplaceable",
            "Stage8Math.Prelude.decorrEffPrec_bounds",
            "Stage8Math.Prelude.gaussMMSE_decorrEffPrec_eq",
            "Stage8Math.Prelude.binary_pinsker",
            "Stage8Math.Prelude.log_sum_ineq",
            "Stage8Math.Prelude.klDiv_nonneg",
            "Stage8Math.Prelude.tvDist_eq_pos_part",
            "Stage8Math.Prelude.pinsker_finset",
            "Stage8Math.Prelude.lecam_binary_error_lower",
            "Stage8Math.Prelude.lecam_mse_tv_lower",
            "Stage8Math.Prelude.lecam_mse_kl_lower",
            "Stage8Math.Prelude.all_miss_coupling_lower",
            "Stage8Math.Prelude.cauchy_schwarz_sq",
            "Stage8Math.Prelude.nullspace_opposite_update",
            "Stage8Math.Prelude.identifiable_iff_orth_ker",
            "Stage8Math.Prelude.rowspace_ker_pythagoras",
            "Stage8Math.Prelude.transfer_cone_weighted_cs",
            "Stage8Math.Prelude.kernel_component_risk_floor",
            "Stage8Math.Prelude.minimal_disambiguating_probe_rank",
            "Stage8Math.Prelude.weighted_am_gm",
            "Stage8Math.Prelude.exp_bit_split_lower",
            "Stage8Math.Prelude.exp_bit_split_attained",
            "Stage8Math.Prelude.subgrad_kkt_min_opt",
            "Stage8Math.Prelude.exists_fiber_card_ge_avg",
            "Stage8Math.Prelude.pigeonhole_collision_of_card_lt",
        ),
    ),
    LeanTarget(
        rel_path="research/stage8_math_optimal/lean4/Stage8Math/M1M4Frontier.lean",
        package="Stage8Math.M1M4Frontier",
        uses_mathlib=True,
        warning_as_error=True,
        expected_theorems=(
            "Stage8Math.M1M4Frontier.m4_coset_bad_event_linear_bound",
            "Stage8Math.M1M4Frontier.m4_endpoint_coupling_and_strip_kernel",
            "Stage8Math.M1M4Frontier.m4_tail_gaussian_exp_bound",
            "Stage8Math.M1M4Frontier.m4_two_point_strip_barrier",
            "Stage8Math.M1M4Frontier.m1_fiber_cs_bound",
            "Stage8Math.M1M4Frontier.m1_liouville_plateau_exact",
            "Stage8Math.M1M4Frontier.m1_continued_fraction_floor_shift",
            "Stage8Math.M1M4Frontier.m1_monomial_span_slow_step",
            "Stage8Math.M1M4Frontier.m1_leading_digit_radix_gap",
            "Stage8Math.M1M4Frontier.m1_sqrt2_pair_norm_gap",
            "Stage8Math.M1M4Frontier.m1_scube_constellation_admissible",
            "Stage8Math.M1M4Frontier.m2_joint_exponent_beats_g9",
            "Stage8Math.M1M4Frontier.m2_boundary_kappa_small_budget",
            "Stage8Math.M1M4Frontier.m2_joint_collision_vertical_offset",
            "Stage8Math.M1M4Frontier.m2_dyadic_maximal_disjoint_sum",
            "Stage8Math.M1M4Frontier.m2_two_query_target_subtract",
            "Stage8Math.M1M4Frontier.m3_veronese_exponent_corrected",
            "Stage8Math.M1M4Frontier.m3_mahler_uk_threshold",
            "Stage8Math.M1M4Frontier.m3_reader_complexity_corrected",
            "Stage8Math.M1M4Frontier.m3_vertical_replication_gap",
            "Stage8Math.M1M4Frontier.m3_quarter_slope_readout_identity",
        ),
    ),
    LeanTarget(
        rel_path="research/stage8_math_optimal/lean4/Stage8Math/M6M7HostFrontier.lean",
        package="Stage8Math.M6M7HostFrontier",
        uses_mathlib=True,
        warning_as_error=True,
        expected_theorems=(
            "Stage8Math.M6M7HostFrontier.rolle_zeros_card_le",
            "Stage8Math.M6M7HostFrontier.exp_sum_zeros_bound",
            "Stage8Math.M6M7HostFrontier.exp_poly1_zeros_bound",
            "Stage8Math.M6M7HostFrontier.weighted_rolle_step",
            "Stage8Math.M6M7HostFrontier.weighted_rolle_iter",
            "Stage8Math.M6M7HostFrontier.boundary_exp_poly1_annihilated",
            "Stage8Math.M6M7HostFrontier.deep_relu_binary_mod_exact",
            "Stage8Math.M6M7HostFrontier.deep_relu_binary_mod_bounded",
            "Stage8Math.M6M7HostFrontier.bss_cs_shift_ineq",
            "Stage8Math.M6M7HostFrontier.bss_tight_step_count_bound",
            "Stage8Math.M6M7HostFrontier.aug_pool_gram_psd",
            "Stage8Math.M6M7HostFrontier.aug_pool_unit_completion",
            "Stage8Math.M6M7HostFrontier.carleman_kappa_kernels",
            "Stage8Math.M6M7HostFrontier.carleman_uniform_two_cue_lower",
            "Stage8Math.M6M7HostFrontier.t11_five_term_telescoping",
            "Stage8Math.M6M7HostFrontier.f2_span_unseen_flip",
            "Stage8Math.M6M7HostFrontier.bernoulli_unseen_lower",
            "Stage8Math.M6M7HostFrontier.host_evidence_cos2_threshold",
            "Stage8Math.M6M7HostFrontier.two_channel_prose_closed_form",
            "Stage8Math.M6M7HostFrontier.prose_snr_interior_peak_iff",
            "Stage8Math.M6M7HostFrontier.schur_complement_snr_gain",
            "Stage8Math.M6M7HostFrontier.markov_pure_prop_zero_gain",
        ),
    ),
    LeanTarget(
        rel_path="research/stage8_math_optimal/lean4/Stage8Math/M8MemoryTradeoff.lean",
        package="Stage8Math.M8MemoryTradeoff",
        uses_mathlib=True,
        warning_as_error=True,
        expected_theorems=(
            "Stage8Math.M8MemoryTradeoff.cvar_kernel_energy_avg_bound",
            "Stage8Math.M8MemoryTradeoff.cvar_zero_leak_bound",
            "Stage8Math.M8MemoryTradeoff.cvar_global_floor_bound",
            "Stage8Math.M8MemoryTradeoff.cvar_localized_sidelobe_bound",
            "Stage8Math.M8MemoryTradeoff.support_hit_count_bound",
            "Stage8Math.M8MemoryTradeoff.k_min_cvar_lower",
            "Stage8Math.M8MemoryTradeoff.charge_one_tv_hybrid",
            "Stage8Math.M8MemoryTradeoff.gaussian_chi2_dv_multiplier",
            "Stage8Math.M8MemoryTradeoff.multi_active_markov_survival",
            "Stage8Math.M8MemoryTradeoff.full_circle_alternating_kl_lower",
            "Stage8Math.M8MemoryTradeoff.gaussian_waterfilling_regime1_opt",
            "Stage8Math.M8MemoryTradeoff.gaussian_waterfilling_regime2_opt",
            "Stage8Math.M8MemoryTradeoff.phase_boundary_rho_star_gauss",
            "Stage8Math.M8MemoryTradeoff.three_region_phase_diagram_exact",
            "Stage8Math.M8MemoryTradeoff.blind_fusion_strictly_worse_than_wz",
            "Stage8Math.M8MemoryTradeoff.fusion_phase_boundary_exact",
            "Stage8Math.M8MemoryTradeoff.binary_blind_fusion_llr_cutoff",
            "Stage8Math.M8MemoryTradeoff.binary_wz_strictly_between_twosided_and_ra",
            "Stage8Math.M8MemoryTradeoff.t7_confounding_line_iff",
            "Stage8Math.M8MemoryTradeoff.t7_confounding_negative_weight_exists",
            "Stage8Math.M8MemoryTradeoff.t7_bhattacharyya_nonneg",
            "Stage8Math.M8MemoryTradeoff.t7_bhattacharyya_eq_zero_iff",
            "Stage8Math.M8MemoryTradeoff.t7_dup_nll_bounds",
            "Stage8Math.M8MemoryTradeoff.t7_mis_gt_dup_nll",
            "Stage8Math.M8MemoryTradeoff.t7_stale_nll_pos",
            "Stage8Math.M8MemoryTradeoff.t7_law_of_total_variance",
            "Stage8Math.M8MemoryTradeoff.bpsk_fourth_mixed_cumulant",
        ),
    ),
    LeanTarget(
        rel_path="research/stage8_math_optimal/lean4/Stage8Math/M9M5FeedbackIdent.lean",
        package="Stage8Math.M9M5FeedbackIdent",
        uses_mathlib=True,
        warning_as_error=True,
        expected_theorems=(
            "Stage8Math.M9M5FeedbackIdent.quadrature_iq_det_exact",
            "Stage8Math.M9M5FeedbackIdent.symbol_cfo_two_window_collision_and_three_window_sep",
            "Stage8Math.M9M5FeedbackIdent.bpsk_always_rank_deficient",
            "Stage8Math.M9M5FeedbackIdent.qpsk_four_probe_rank_obstruction",
            "Stage8Math.M9M5FeedbackIdent.qpsk_five_and_pi4_four_full_rank",
            "Stage8Math.M9M5FeedbackIdent.qpsk_nonlinear_ambiguity_curve_exact",
            "Stage8Math.M9M5FeedbackIdent.rank_one_k_probe_fisher_attainment",
            "Stage8Math.M9M5FeedbackIdent.transfer_cone_minimax_exact",
            "Stage8Math.M9M5FeedbackIdent.transfer_damped_dichotomy",
            "Stage8Math.M9M5FeedbackIdent.high_prob_transfer_all_eta_bound",
            "Stage8Math.M9M5FeedbackIdent.soft_threshold_moments_transfer_bound",
            "Stage8Math.M9M5FeedbackIdent.ridge_eigen_transfer_identity",
            "Stage8Math.M9M5FeedbackIdent.multi_mechanism_risk_decomposition",
            "Stage8Math.M9M5FeedbackIdent.map_tv_margin_stability",
            "Stage8Math.M9M5FeedbackIdent.binary_flip_llr_threshold",
            "Stage8Math.M9M5FeedbackIdent.huber_chernoff_misspec_exponent",
            "Stage8Math.M9M5FeedbackIdent.surgical_revision_iff_cov_orth",
            "Stage8Math.M9M5FeedbackIdent.bhattacharyya_tv_lecam_sharpened",
            "Stage8Math.M9M5FeedbackIdent.fold_collision_integer_and_jensen_kernel",
            "Stage8Math.M9M5FeedbackIdent.fold_near_threshold_exact_kernel",
        ),
    ),
    LeanTarget(
        rel_path="research/one_bit_evidence_routing/OneBit.lean",
        package="EMFloatFormer.OneBit",
        uses_mathlib=False,
        warning_as_error=True,
        expected_theorems=(
            "EMFloatFormer.OneBit.bestBitDominates",
            "EMFloatFormer.OneBit.bestBitGain",
            "EMFloatFormer.OneBit.bestOfTwoWords",
        ),
    ),
    LeanTarget(
        rel_path="research/one_bit_evidence_routing/CacheRouting.lean",
        package="EMFloatFormer.CacheRouting",
        uses_mathlib=False,
        warning_as_error=True,
        expected_theorems=(
            "EMFloatFormer.CacheRouting.routingGain",
            "EMFloatFormer.CacheRouting.strictGainIff",
            "EMFloatFormer.CacheRouting.twoStrataCrossing",
            "EMFloatFormer.CacheRouting.pairedIndependentDifference",
            "EMFloatFormer.CacheRouting.independentLeBestFixed",
            "EMFloatFormer.CacheRouting.oppositeSignsExample",
        ),
    ),
    LeanTarget(
        rel_path="research/stage9a/SharedRouting.lean",
        package="EMFloatFormer.Stage9A",
        uses_mathlib=False,
        warning_as_error=True,
        use_stage9a_runner=True,
        expected_theorems=(
            "EMFloatFormer.Stage9A.winnerMember",
            "EMFloatFormer.Stage9A.winnerDominates",
            "EMFloatFormer.Stage9A.optimalSharedEncoder",
            "EMFloatFormer.Stage9A.codebookMonotone",
            "EMFloatFormer.Stage9A.codewordMarginal",
            "EMFloatFormer.Stage9A.oracleWordRegret",
            "EMFloatFormer.Stage9A.antipodalFibreZero",
            "EMFloatFormer.Stage9A.relativeUnitRotation",
            "EMFloatFormer.Stage9A.binaryPilotReliability",
        ),
    ),
    LeanTarget(
        rel_path="research/u1_shared_evidence/FiniteEnvelope.lean",
        package="U1Route",
        uses_mathlib=False,
        warning_as_error=True,
        allow_empty_axioms=True,
        expected_theorems=(
            "U1Route.peak_mem",
            "U1Route.peak_upper",
        ),
    ),
    LeanTarget(
        rel_path="research/u1_shared_evidence/U1Routing.lean",
        package="EMFloatFormer.U1Routing",
        uses_mathlib=True,
        warning_as_error=True,
        expected_theorems=(
            "EMFloatFormer.U1Routing.score_le_envelope",
            "EMFloatFormer.U1Routing.encode_attains",
            "EMFloatFormer.U1Routing.measurable_envelope",
            "EMFloatFormer.U1Routing.measurable_word_event",
            "EMFloatFormer.U1Routing.integrable_envelope",
            "EMFloatFormer.U1Routing.expected_book_optimal",
            "EMFloatFormer.U1Routing.binary_advantage",
            "EMFloatFormer.U1Routing.add_sign_coordinate",
            "EMFloatFormer.U1Routing.unit_action_bound",
            "EMFloatFormer.U1Routing.unit_action_attains",
            "EMFloatFormer.U1Routing.shared_power_product",
            "EMFloatFormer.U1Routing.common_power_covariance",
            "EMFloatFormer.U1Routing.gaussian_power_covariance_pos",
        ),
    ),
    LeanTarget(
        rel_path="research/m2_m3_exact_frontier/M2M3Exact.lean",
        package="A2Frontier",
        uses_mathlib=True,
        warning_as_error=True,
        expected_theorems=(
            "A2Frontier.cluster_mse",
            "A2Frontier.tangent_read",
            "A2Frontier.centered_mse",
            "A2Frontier.strict_ray_budget",
            "A2Frontier.thick_line_multiplicity",
            "A2Frontier.exponential_chart",
            "A2Frontier.common_column_bound",
            "A2Frontier.two_query_bin",
            "A2Frontier.crowding_converse",
            "A2Frontier.grid_square_sum",
            "A2Frontier.rank_gap",
            "A2Frontier.spaced_grid_variance",
        ),
    ),
    LeanTarget(
        rel_path="research/prefix_routing_dynamics/Routing.lean",
        package="PrefixRouting",
        uses_mathlib=True,
        warning_as_error=False,  # Legacy 6ca95f2 line 66:43 unusedTactic/unnecessarySeqFocus warning
        expected_theorems=(
            "PrefixRouting.erase_energy",
            "PrefixRouting.erase_nonexpansive",
            "PrefixRouting.erase_key_increment",
            "PrefixRouting.update_difference",
            "PrefixRouting.retain_is_erase",
            "PrefixRouting.pair_iterate",
            "PrefixRouting.strict_erasure",
            "PrefixRouting.strict_witness_noncommutes",
            "PrefixRouting.order_reads_a_bit",
            "PrefixRouting.replay_iff",
            "PrefixRouting.index_cardinality",
        ),
    ),
)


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


def parse_declarations_and_prints(clean_code: str) -> tuple[set[str], list[str]]:
    """Track Lean namespace/section scopes to resolve public theorems and `#print axioms` targets."""
    scope_stack: list[tuple[str, str]] = []  # ("namespace"|"section", name)
    public_theorems: set[str] = set()
    printed_targets: list[str] = []

    def current_namespace() -> str:
        parts = [name for kind, name in scope_stack if kind == "namespace"]
        return ".".join(parts)

    def qualify(ident: str) -> str:
        ns = current_namespace()
        if not ns:
            return ident
        if ident == ns or ident.startswith(ns + "."):
            return ident
        return f"{ns}.{ident}"

    for line in clean_code.splitlines():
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
        m_thm = re.match(r"^(?:(private|protected)\s+)?theorem\s+([A-Za-z0-9_.']+)", stripped)
        if m_thm:
            if m_thm.group(1) != "private":
                public_theorems.add(qualify(m_thm.group(2)))
            continue
        m_print = re.match(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)", stripped)
        if m_print:
            printed_targets.append(qualify(m_print.group(1)))
    return public_theorems, printed_targets


def extract_mathlib_modules(clean_code: str) -> list[str]:
    modules: list[str] = []
    for imp in IMPORT_RE.findall(clean_code):
        if imp == "Mathlib" or imp.startswith("Mathlib."):
            modules.append(imp.replace(".", "/") + ".lean")
    return modules


def discover_stage9b_files(repo_root: Path) -> list[Path]:
    research_dir = repo_root / "research"
    if not research_dir.is_dir():
        return []
    found: list[Path] = []
    for sub in sorted(research_dir.glob("stage9b*")):
        if sub.is_dir():
            found.extend(sorted(sub.rglob("*.lean")))
    return found


def collect_cache_modules(repo_root: Path) -> list[str]:
    modules: set[str] = set()
    rel_paths = [t.rel_path for t in REGISTERED_TARGETS]
    for p in discover_stage9b_files(repo_root):
        rel_paths.append(p.relative_to(repo_root).as_posix())
    for rel in rel_paths:
        path = repo_root / rel
        if not path.is_file():
            continue
        clean = strip_lean_comments(path.read_text(encoding="utf-8"))
        modules.update(extract_mathlib_modules(clean))
    return sorted(modules)


def run_cmd(cmd: Sequence[str], cwd: Path) -> str:
    proc = subprocess.run(
        list(cmd),
        cwd=cwd,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=600,
        check=False,
    )
    combined = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise RuntimeError(f"Command {' '.join(cmd)} (cwd={cwd}) failed ({proc.returncode}):\n{combined}")
    return combined


def parse_axiom_output(raw: str) -> dict[str, list[str]]:
    if "sorryAx" in raw or "Lean.ofReduceBool" in raw:
        raise RuntimeError(f"Prohibited kernel axiom (`sorryAx` or `Lean.ofReduceBool`) detected:\n{raw}")
    reports: dict[str, list[str]] = {}
    for name, terms in AXIOM_DEP_RE.findall(raw):
        reports[name] = sorted(term.strip() for term in terms.split(",") if term.strip())
    for name in AXIOM_NONE_RE.findall(raw):
        reports[name] = []
    return reports


def static_check_file(path: Path) -> tuple[str, set[str], list[str], list[str]]:
    raw_bytes = path.read_bytes()
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM detected in {path}")
    text = raw_bytes.decode("utf-8")
    clean = strip_lean_comments(text)
    ban = BANNED_TOKENS_RE.search(clean)
    if ban:
        raise ValueError(f"Prohibited token `{ban.group(1)}` found in {path}")
    public_theorems, printed_targets = parse_declarations_and_prints(clean)
    mathlib_modules = extract_mathlib_modules(clean)
    return clean, public_theorems, printed_targets, mathlib_modules


def verify_target(
    repo_root: Path,
    target: LeanTarget,
    lean_bin: str,
    mathlib_dir: Path | None,
) -> dict[str, object]:
    abs_path = (repo_root / target.rel_path).resolve()
    if not abs_path.is_file():
        raise FileNotFoundError(f"Missing Lean target: {target.rel_path}")

    _, public_theorems, printed_targets, mathlib_modules = static_check_file(abs_path)
    expected = set(target.expected_theorems)
    if len(printed_targets) != len(set(printed_targets)):
        raise ValueError(f"Duplicate #print axioms in {target.rel_path}")
    if set(printed_targets) != expected:
        raise ValueError(
            f"#print axioms mismatch in {target.rel_path}: "
            f"missing={sorted(expected - set(printed_targets))}, "
            f"extra={sorted(set(printed_targets) - expected)}"
        )
    missing_decls = expected - public_theorems
    if missing_decls:
        raise ValueError(f"Expected public theorems missing in {target.rel_path}: {sorted(missing_decls)}")

    if target.use_stage9a_runner:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_path = Path(tmpdir) / "stage9a_lean.json"
            run_cmd(
                [sys.executable, str(repo_root / "research/stage9a/check_lean.py"), "--lean", lean_bin, "--out", str(out_path)],
                cwd=repo_root,
            )
            payload = json.loads(out_path.read_text(encoding="utf-8"))
        reports = payload["public_theorems"]
        if set(reports) != expected:
            raise ValueError(f"Stage 9A theorem mismatch: {set(reports) ^ expected}")
        for thm, ax in reports.items():
            if set(ax) - ALLOWED_AXIOMS:
                raise ValueError(f"Disallowed axioms for {thm}: {ax}")
        return {
            "file": target.rel_path,
            "package": target.package,
            "uses_mathlib": False,
            "warning_as_error": True,
            "audited_count": len(reports),
            "theorems": reports,
        }

    flags = ["-DwarningAsError=true"] if target.warning_as_error else []
    if target.uses_mathlib:
        if mathlib_dir is None:
            raise ValueError(f"--mathlib-dir is required to verify {target.rel_path}")
        raw = run_cmd(["lake", "env", "lean", *flags, str(abs_path)], cwd=mathlib_dir)
    else:
        if mathlib_modules:
            raise ValueError(f"{target.rel_path} imports Mathlib unexpectedly: {mathlib_modules}")
        raw = run_cmd([lean_bin, *flags, str(abs_path)], cwd=abs_path.parent)

    reports = parse_axiom_output(raw)
    if set(reports) != expected:
        raise ValueError(
            f"Compiler axiom report mismatch in {target.rel_path}: "
            f"missing={sorted(expected - set(reports))}, "
            f"extra={sorted(set(reports) - expected)}\n{raw}"
        )
    for thm, ax in reports.items():
        if not ax and not target.allow_empty_axioms:
            raise ValueError(f"Unexpected empty axiom list for {thm} in {target.rel_path}")
        if set(ax) - ALLOWED_AXIOMS:
            raise ValueError(f"Disallowed axioms for {thm} in {target.rel_path}: {ax}")

    return {
        "file": target.rel_path,
        "package": target.package,
        "uses_mathlib": target.uses_mathlib,
        "warning_as_error": target.warning_as_error,
        "audited_count": len(reports),
        "theorems": dict(sorted(reports.items())),
    }


def verify_stage9b_file(
    repo_root: Path,
    abs_path: Path,
    lean_bin: str,
    mathlib_dir: Path | None,
) -> dict[str, object]:
    rel_path = abs_path.relative_to(repo_root).as_posix()
    _, public_theorems, printed_targets, mathlib_modules = static_check_file(abs_path)
    if not public_theorems:
        raise ValueError(f"Stage 9B Lean file declares zero public theorems: {rel_path}")
    if len(printed_targets) != len(set(printed_targets)) or set(printed_targets) != public_theorems:
        raise ValueError(
            f"Stage 9B `#print axioms` must match all public theorems 1:1 in {rel_path}: "
            f"missing={sorted(public_theorems - set(printed_targets))}, "
            f"extra={sorted(set(printed_targets) - public_theorems)}"
        )

    uses_mathlib = bool(mathlib_modules)
    if uses_mathlib:
        if mathlib_dir is None:
            raise ValueError(f"--mathlib-dir is required to verify {rel_path}")
        raw = run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(abs_path.resolve())], cwd=mathlib_dir)
    else:
        raw = run_cmd([lean_bin, "-DwarningAsError=true", str(abs_path.resolve())], cwd=abs_path.parent)

    reports = parse_axiom_output(raw)
    if set(reports) != public_theorems:
        raise ValueError(
            f"Stage 9B compiler axiom mismatch in {rel_path}: "
            f"missing={sorted(public_theorems - set(reports))}, "
            f"extra={sorted(set(reports) - public_theorems)}\n{raw}"
        )
    for thm, ax in reports.items():
        if set(ax) - ALLOWED_AXIOMS:
            raise ValueError(f"Disallowed axioms for {thm} in {rel_path}: {ax}")

    return {
        "file": rel_path,
        "package": "Stage9B.Dynamic",
        "uses_mathlib": uses_mathlib,
        "warning_as_error": True,
        "audited_count": len(reports),
        "theorems": dict(sorted(reports.items())),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--mathlib-dir", type=Path)
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"))
    parser.add_argument("--print-cache-modules", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    repo_root = args.repo_root.resolve()
    if args.print_cache_modules:
        print(" ".join(collect_cache_modules(repo_root)))
        return 0

    mathlib_dir = args.mathlib_dir.resolve() if args.mathlib_dir else None
    version_out = run_cmd([args.lean, "--version"], cwd=repo_root)
    version_match = VERSION_RE.search(version_out)
    lean_version = version_match.group(1) if version_match else version_out.strip()

    results: list[dict[str, object]] = []
    registered_count = 0
    for target in REGISTERED_TARGETS:
        res = verify_target(repo_root, target, args.lean, mathlib_dir)
        results.append(res)
        registered_count += int(res["audited_count"])  # type: ignore[arg-type]
        print(f"[PASS] {target.rel_path} ({res['audited_count']} audited theorems)", flush=True)

    if registered_count != 173:
        raise RuntimeError(f"Expected 173 legacy audited theorems, got {registered_count}")

    stage9b_files = discover_stage9b_files(repo_root)
    stage9b_count = 0
    for path in stage9b_files:
        res = verify_stage9b_file(repo_root, path, args.lean, mathlib_dir)
        results.append(res)
        stage9b_count += int(res["audited_count"])  # type: ignore[arg-type]
        print(f"[PASS] {res['file']} ({res['audited_count']} dynamic Stage 9B theorems)", flush=True)

    summary = {
        "lean_version": lean_version,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "registered_files": len(REGISTERED_TARGETS),
        "registered_theorems": registered_count,
        "stage9b_files": len(stage9b_files),
        "stage9b_theorems": stage9b_count,
        "total_theorems": registered_count + stage9b_count,
        "files": results,
    }
    encoded = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(encoded.encode("utf-8"))
    print(
        f"Verified {summary['registered_files']} registered files ({registered_count} theorems) "
        f"+ {summary['stage9b_files']} Stage 9B files ({stage9b_count} theorems); "
        f"total={summary['total_theorems']}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
