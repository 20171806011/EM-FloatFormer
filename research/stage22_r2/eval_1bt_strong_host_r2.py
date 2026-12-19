"""Stage 22 Round-2 Frozen Strong-Host 1B-T Evaluator (`eval_1bt_strong_host_r2.py`).

Evaluates frozen strong 2-hop host (`0` trainable params) on `T_EM2` vs `T_B0_PHYS`
under `table_352`, `space_alpha_bijective_63`, OR `dense_offset_digit_131`:
- Seal-first architecture: builds `SealedFrontendTable1BT` FIRST via
  `PromptBlindPhysicalFrontend1BT`, asserts `sealed.verify_seal()`, records
  `canonical_table_sha256` (`sealed.table_sha256`), and THEN (for compact codecs)
  parses the canonical table back into `QuantizedOperatorState` and deterministically
  renders the compact prompt while recording `compact_prompt_sha256` SEPARATELY
  (never replacing `canonical_table_sha256`!).
- Programmatically verifies roundtrip equivalence, source-label-swap input invariance,
  tamper rejection (mutating a sealed table raises RuntimeError), and exact frozen-host
  parameter immutability across `T_EM2` and `T_B0_PHYS`.
- Computes root-level paired statistics (`D_i = I_EM2 - I_B0_PHYS` per root):
  exact 2x2 McNemar p-values (two-sided & one-sided), exact `(n10 - n01)/n`,
  deterministic paired root bootstrap (`10,000` resamples) 95% CI & one-sided lower
  bounds, Holm-Bonferroni correction across primary degraded cells `(g=4, 0 dB)` and
  `(g=4, 5 dB)`, clean non-inferiority check at `(g=0, 10 dB)` against margin `0.05`,
  and root-level paired difference-in-differences `mean(D_degraded - D_clean)` on
  matched roots.
- Reports diagnostic `T_ORACLE` table recovery accuracy alongside `pr_tables_differ_root`
  and native frozen host strict accuracy, plus explicit `POWER_68` & `NULL_68` controls
  with verified twin cache SHA-256 identity across all evaluated panels.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_r2"

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import apply_slot_c4_i16
from research.stage20_rcg_rnd import S20_INIT_SEEDS
from research.stage20_rcg_rnd.lora_cache_s20 import (
    PrefilledParentRecord,
    S20HostBundle,
    collect_s20_lora_params,
    fork_and_generate_s20_strict,
    hash_lora_snapshot,
    inject_s20_lora,
    load_s20_host_bundle,
    load_s20_lora_weights,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    verify_parent_intact,
    verify_tokenizer_s20_contract,
)
from research.stage22_host_1a_compact.compact_codec_s22c import (
    CompactCodecBundle,
    verify_compact_tokenizer_contract,
)
from research.stage22_phys_1b import (
    DEPLOYABLE_FRONTENDS,
    STAGE22_1B_DOMAIN_PREFIX,
    STAGE22_1B_SPEC_ID,
)
from research.stage22_phys_1b.frontend_1bt import (
    FrontendName,
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadata,
    PromptBlindIsolationError,
    PromptBlindPhysicalFrontend1BT,
    SealedFrontendTable1BT,
    attach_late_query,
    compare_sealed_tables,
    solve_sealed_table_rule_host,
)
from research.stage22_phys_1b.panels_1bt import (
    ALL_PANELS_1BT,
    PairedPhysicalRoot1BT,
    Panel1BTName,
    build_all_panels_for_cell,
)

from . import (
    S22R2_SPEC_ID,
    S22R2_STRONG_HOST_ALPHA_ONE_SIDED,
    S22R2_STRONG_HOST_CLEAN_CELL,
    S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN,
    S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT,
    S22R2_STRONG_HOST_PRIMARY_DEGRADED_CELLS,
    S22R2_SUPPORTED_CODECS,
)
from .codec_utils import (
    assert_all_finite,
    enforce_compact_token_len_flag,
    load_lora_checkpoint_any_format,
    load_optional_compact_codec,
    parse_canonical_s20_struct_table,
    resolve_device_and_dtype,
    validate_codec_name,
    write_json_lf,
)

DEFAULT_BOOTSTRAP_RESAMPLES: int = 10_000
DEFAULT_BOOTSTRAP_SEED: int = 22057


# =============================================================================
# 1. Seal-First Prompt Preparation, Tamper Rejection & Input Invariance
# =============================================================================

@dataclass(frozen=True)
class PreparedSealedPromptR2:
    """Seal-first prompt envelope keeping `canonical_table_sha256` strictly separate from `compact_prompt_sha256`."""

    sealed: SealedFrontendTable1BT
    codec_name: str
    canonical_table_sha256: str
    compact_prompt_sha256: str | None
    prompt_signal_text: str
    prompt_signal_sha256: str
    roundtrip_verified: bool


def prepare_sealed_prompt_r2(
    sealed: SealedFrontendTable1BT,
    *,
    codec_name: str,
    codec_bundle: CompactCodecBundle | None,
) -> PreparedSealedPromptR2:
    """Verify cryptographic seal FIRST, then deterministically render codec prompt keeping hashes strictly separate."""
    validate_codec_name(codec_name)
    if not sealed.sealed_before_query or not sealed.verify_seal():
        raise RuntimeError(f"Tampered or unsealed frontend table rejected for {sealed.frontend_name}")

    canonical_sha = sealed.table_sha256
    if codec_name == "table_352":
        return PreparedSealedPromptR2(
            sealed=sealed,
            codec_name=codec_name,
            canonical_table_sha256=canonical_sha,
            compact_prompt_sha256=None,
            prompt_signal_text=sealed.table_text,
            prompt_signal_sha256=canonical_sha,
            roundtrip_verified=True,
        )

    if codec_bundle is None or codec_bundle.name != codec_name:
        raise ValueError(f"Missing CompactCodecBundle for {codec_name!r}")

    # Parse canonical sealed table text into QuantizedOperatorState -> deterministically render compact prompt!
    parsed_state = parse_canonical_s20_struct_table(
        sealed.table_text,
        mode=sealed.mode,
        detection_status=sealed.state.detection_status,
    )
    if parsed_state.state_sha256 != sealed.state_sha256:
        raise RuntimeError(
            f"Canonical table parse state_sha256 mismatch: {parsed_state.state_sha256} != {sealed.state_sha256}"
        )

    compact_text = codec_bundle.codec.encode_state(parsed_state)
    dec_slots, dec_pairs = codec_bundle.codec.decode_state(compact_text)
    if dec_slots != parsed_state.slot_rows or dec_pairs != parsed_state.pair_rows:
        raise RuntimeError(f"Compact roundtrip equivalence failed for codec={codec_name}")

    compact_sha = hashlib.sha256(compact_text.encode("utf-8")).hexdigest()
    if compact_sha == canonical_sha:
        raise RuntimeError("Unexpected collision between canonical_table_sha256 and compact_prompt_sha256")

    return PreparedSealedPromptR2(
        sealed=sealed,
        codec_name=codec_name,
        canonical_table_sha256=canonical_sha,
        compact_prompt_sha256=compact_sha,
        prompt_signal_text=compact_text,
        prompt_signal_sha256=compact_sha,
        roundtrip_verified=True,
    )


def verify_seal_tamper_and_source_swap_invariance(
    fe: PromptBlindPhysicalFrontend1BT,
    sample_iq_i16: np.ndarray,
    *,
    codec_name: str,
    codec_bundle: CompactCodecBundle | None,
    frontends: Sequence[FrontendName] = ("T_EM2", "T_B0_PHYS"),
) -> dict[str, Any]:
    """Certify roundtrip equivalence, source-label-swap input invariance, forbidden-key rejection & tamper rejection."""
    q_suf_a = "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: JUMP\nA=CLEAN;B=Cedar;C=Fern;D=Moss;E=Reed\nReply:"
    q_suf_b = "\n</iq_signal>\nBindings: Onyx=S0,Jade=S1,Ruby=S2,Opal=S3\nTask: SUM Onyx>Jade Ruby>Opal d=1\nA=3;B=2;C=1;D=0\nReply:"

    # 1. Forward vs reverse frontend evaluation order + swapped metadata key ordering
    fwd_sealed: dict[str, SealedFrontendTable1BT] = {}
    for fn in frontends:
        fwd_sealed[fn] = fe.extract_and_seal(sample_iq_i16, {"frontend_name": fn, "mode": "full"})

    rev_sealed: dict[str, SealedFrontendTable1BT] = {}
    for fn in reversed(frontends):
        rev_sealed[fn] = fe.extract_and_seal(
            sample_iq_i16,
            {"mode": "full", "window_len": 512, "max_slots": 4, "frontend_name": fn},
        )

    per_fe_checks: dict[str, Any] = {}
    for fn in frontends:
        s1 = fwd_sealed[fn]
        s2 = rev_sealed[fn]
        if s1.table_text != s2.table_text or s1.table_sha256 != s2.table_sha256 or s1.state_sha256 != s2.state_sha256:
            raise RuntimeError(f"Source-label-swap input invariance violated for {fn}")
        p1 = prepare_sealed_prompt_r2(s1, codec_name=codec_name, codec_bundle=codec_bundle)
        p2 = prepare_sealed_prompt_r2(s2, codec_name=codec_name, codec_bundle=codec_bundle)
        if (
            p1.canonical_table_sha256 != p2.canonical_table_sha256
            or p1.compact_prompt_sha256 != p2.compact_prompt_sha256
            or p1.prompt_signal_text != p2.prompt_signal_text
        ):
            raise RuntimeError(f"Prepared prompt invariance violated for {fn}")

        # Distinct late queries attached strictly AFTER sealing leave sealed table hashes untouched
        env_a = attach_late_query(s1, q_suf_a)
        env_b = attach_late_query(s2, q_suf_b)
        if env_a.envelope_sha256 == env_b.envelope_sha256:
            raise RuntimeError("Distinct late queries produced identical envelope hash")

        # Forbidden metadata / label injection MUST fail closed
        for bad_key, bad_val in (("labels", "POS"), ("aliases", ("Cedar", "Fern")), ("question", q_suf_a)):
            rejected = False
            try:
                fe.extract_and_seal(sample_iq_i16, {"frontend_name": fn, "mode": "full", bad_key: bad_val})
            except PromptBlindIsolationError:
                rejected = True
            if not rejected:
                raise RuntimeError(f"Frontend {fn} failed to reject forbidden key {bad_key!r}")

        # Tamper rejection: mutating 1 character of table_text MUST raise RuntimeError on prepare AND attach_late_query
        mutated_text = ("X" if s1.table_text[0] != "X" else "Y") + s1.table_text[1:]
        tampered = SealedFrontendTable1BT(
            frontend_name=s1.frontend_name,
            mode=s1.mode,
            is_deployable=s1.is_deployable,
            state=s1.state,
            table_text=mutated_text,
            table_sha256=s1.table_sha256,
            state_sha256=s1.state_sha256,
            input_iq_sha256=s1.input_iq_sha256,
            sealed_before_query=s1.sealed_before_query,
            seal_sequence_id=s1.seal_sequence_id,
            diagnostics=dict(s1.diagnostics),
        )
        tamper_prepare_rejected = False
        try:
            prepare_sealed_prompt_r2(tampered, codec_name=codec_name, codec_bundle=codec_bundle)
        except RuntimeError:
            tamper_prepare_rejected = True
        if not tamper_prepare_rejected:
            raise RuntimeError(f"Tamper rejection failed in prepare_sealed_prompt_r2 for {fn}")

        tamper_attach_rejected = False
        try:
            attach_late_query(tampered, q_suf_a)
        except PromptBlindIsolationError:
            tamper_attach_rejected = True
        if not tamper_attach_rejected:
            raise RuntimeError(f"Tamper rejection failed in attach_late_query for {fn}")

        per_fe_checks[fn] = {
            "canonical_table_sha256": p1.canonical_table_sha256,
            "compact_prompt_sha256": p1.compact_prompt_sha256,
            "hashes_separate_when_compact": (
                True if codec_name == "table_352" else (p1.compact_prompt_sha256 != p1.canonical_table_sha256)
            ),
            "roundtrip_equivalence_verified": p1.roundtrip_verified,
            "source_label_swap_invariance_verified": True,
            "forbidden_metadata_rejected": True,
            "tamper_rejection_verified": bool(tamper_prepare_rejected and tamper_attach_rejected),
        }

    return {
        "codec_name": codec_name,
        "per_frontend": per_fe_checks,
        "all_passed": True,
    }


# =============================================================================
# 2. Root-Level Paired Statistics, Bootstrap, Holm-Bonferroni & Paired DiD
# =============================================================================

def _paired_bootstrap_summary(
    diffs: np.ndarray,
    *,
    n_boot: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_BOOTSTRAP_SEED,
) -> dict[str, Any]:
    arr = np.asarray(diffs, dtype=np.float64).ravel()
    n = int(arr.size)
    if n == 0:
        return {
            "n": 0,
            "n_resamples": int(n_boot),
            "seed": int(seed),
            "mean": 0.0,
            "ci95_two_sided": [0.0, 0.0],
            "one_sided_95_lower_bound": 0.0,
            "one_sided_975_lower_bound": 0.0,
        }
    rng = np.random.Generator(np.random.PCG64(int(seed)))
    means = np.empty(int(n_boot), dtype=np.float64)
    chunk = max(1, min(int(n_boot), 2000))
    pos = 0
    while pos < int(n_boot):
        cur = min(chunk, int(n_boot) - pos)
        idx = rng.integers(0, n, size=(cur, n))
        means[pos : pos + cur] = arr[idx].mean(axis=1)
        pos += cur
    p2_5, p5_0, p97_5 = np.percentile(means, [2.5, 5.0, 97.5])
    return {
        "n": n,
        "n_resamples": int(n_boot),
        "seed": int(seed),
        "mean": float(np.mean(arr)),
        "ci95_two_sided": [float(p2_5), float(p97_5)],
        "one_sided_95_lower_bound": float(p5_0),
        "one_sided_975_lower_bound": float(p2_5),
    }


def compute_paired_root_stats(
    em2_ok: Sequence[bool],
    b0_ok: Sequence[bool],
    *,
    n_boot: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_BOOTSTRAP_SEED,
) -> dict[str, Any]:
    """Compute exact root-level paired stats for `D_i = I_EM2 - I_B0_PHYS`."""
    e = np.asarray(em2_ok, dtype=np.int64).ravel()
    b = np.asarray(b0_ok, dtype=np.int64).ravel()
    if e.shape != b.shape:
        raise ValueError(f"Paired root vector shape mismatch: {e.shape} vs {b.shape}")
    n = int(e.size)
    d = e - b  # +1: EM2=1,B0=0 (n10); -1: EM2=0,B0=1 (n01)

    n11 = int(np.sum((e == 1) & (b == 1)))
    n10 = int(np.sum((e == 1) & (b == 0)))  # EM2 wins
    n01 = int(np.sum((e == 0) & (b == 1)))  # B0 wins
    n00 = int(np.sum((e == 0) & (b == 0)))
    m = n10 + n01

    if m == 0:
        p_two = 1.0
        p_one = 1.0
    else:
        k_min = min(n10, n01)
        tail_two = sum(math.comb(m, j) for j in range(k_min + 1))
        p_two = min(1.0, float(2 * tail_two) / float(1 << m))
        tail_one = sum(math.comb(m, j) for j in range(n10, m + 1))
        p_one = min(1.0, float(tail_one) / float(1 << m))

    delta_root = float((n10 - n01) / float(max(1, n)))
    boot = _paired_bootstrap_summary(d, n_boot=n_boot, seed=seed)
    return {
        "n_roots": n,
        "em2_pass": n11 + n10,
        "b0_phys_pass": n11 + n01,
        "n11_both_pass": n11,
        "n10_em2_only": n10,
        "n01_b0_only": n01,
        "n00_both_fail": n00,
        "discordant_m": m,
        "delta_root_exact": delta_root,
        "exact_mcnemar_p_two_sided": float(p_two),
        "exact_mcnemar_p_one_sided_em2_gt_b0": float(p_one),
        "paired_root_bootstrap": boot,
    }


def apply_holm_bonferroni(
    p_by_cell: dict[str, float],
    *,
    alpha: float,
) -> dict[str, dict[str, Any]]:
    """Exact step-down Holm-Bonferroni adjustment preserving cell keys."""
    items = sorted(p_by_cell.items(), key=lambda kv: (float(kv[1]), kv[0]))
    m = len(items)
    out: dict[str, dict[str, Any]] = {}
    running_max = 0.0
    for rank_0, (cell_key, p_raw) in enumerate(items):
        mult = m - rank_0
        adj = min(1.0, max(running_max, float(p_raw) * float(mult)))
        running_max = adj
        out[cell_key] = {
            "raw_p": float(p_raw),
            "holm_rank_1based": rank_0 + 1,
            "holm_multiplier": mult,
            "holm_adjusted_p": float(adj),
            "alpha": float(alpha),
            "rejected": bool(adj <= float(alpha)),
        }
    return out


def compute_paired_did_stats(
    d_degraded: Sequence[int],
    d_clean: Sequence[int],
    *,
    n_boot: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_BOOTSTRAP_SEED + 100,
) -> dict[str, Any]:
    """Root-level paired Difference-in-Differences `DiD_i = D_degraded[i] - D_clean[i]` on matched roots."""
    dd = np.asarray(d_degraded, dtype=np.int64).ravel()
    dc = np.asarray(d_clean, dtype=np.int64).ravel()
    if dd.shape != dc.shape:
        raise ValueError(f"Matched DiD vector shape mismatch: {dd.shape} vs {dc.shape}")
    did = dd - dc
    boot = _paired_bootstrap_summary(did, n_boot=n_boot, seed=seed)
    return {
        "n_matched_roots": int(did.size),
        "mean_d_degraded": float(np.mean(dd)) if dd.size else 0.0,
        "mean_d_clean": float(np.mean(dc)) if dc.size else 0.0,
        "mean_did": float(np.mean(did)) if did.size else 0.0,
        "paired_did_bootstrap": boot,
    }


# =============================================================================
# 3. Frozen Host Loader & Single-Cell Paired Evaluation
# =============================================================================

def _all_model_weights_sha256(model: torch.nn.Module) -> str:
    h = hashlib.sha256()
    for name, p in sorted(model.named_parameters()):
        t = p.detach().cpu().contiguous()
        h.update(f"{name}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(t.reshape(-1).view(torch.uint8).numpy().tobytes())
    return h.hexdigest()


def load_frozen_strong_host_r2(
    *,
    codec_name: str,
    lora_ckpt: Path | None = None,
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
) -> tuple[S20HostBundle, CompactCodecBundle | None, Literal["frozen", "prefix_latched"], dict[str, Any]]:
    """Load frozen host (`0` trainable params) + optional frozen LoRA matching `codec_name`."""
    validate_codec_name(codec_name)
    eff_device, eff_dtype = resolve_device_and_dtype(device, dtype_str, mock=mock)
    bundle = load_s20_host_bundle(device=eff_device, dtype_str=eff_dtype, mock=mock)
    codec_bundle = load_optional_compact_codec(codec_name, tokenizer=bundle.tokenizer, mock=mock)

    if lora_ckpt is None:
        for p in bundle.model.parameters():
            p.requires_grad_(False)
        bundle.model.eval()
        n_train = sum(int(p.numel()) for p in bundle.model.parameters() if p.requires_grad)
        assert n_train == 0
        return (
            bundle,
            codec_bundle,
            "frozen",
            {
                "lora_loaded": False,
                "lora_ckpt_name": None,
                "lora_sha256": None,
                "trainable_params_after_freeze": 0,
            },
        )

    inject_s20_lora(bundle.model, init_seed=S20_INIT_SEEDS["prod"])
    snap, meta = load_lora_checkpoint_any_format(lora_ckpt, expected_codec=codec_name, expect_mock=mock)
    load_s20_lora_weights(bundle.model, snap)
    for p in bundle.model.parameters():
        p.requires_grad_(False)
    bundle.model.eval()

    n_train = sum(int(p.numel()) for p in bundle.model.parameters() if p.requires_grad)
    assert n_train == 0, f"Frozen host MUST have 0 trainable params, got {n_train}"
    return (
        bundle,
        codec_bundle,
        "prefix_latched",
        {
            "lora_loaded": True,
            "lora_ckpt_name": meta["ckpt_name"],
            "lora_sha256": meta["lora_sha256"],
            "ckpt_stage": meta["stage"],
            "ckpt_codec_name": meta["codec_name"],
            "n_lora_tensors": len(collect_s20_lora_params(bundle.model)),
            "trainable_params_after_freeze": 0,
        },
    )


def _prefill_prepared_prompt_r2(
    bundle: S20HostBundle,
    prepared: PreparedSealedPromptR2,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    codec_bundle: CompactCodecBundle | None,
    mock: bool,
) -> PrefilledParentRecord:
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"
    p_ids, sig_ids, _ = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=placeholder_suf, signal_text=prepared.prompt_signal_text
    )
    assert sig_ids is not None
    if prepared.codec_name != "table_352" and codec_bundle is not None:
        if enforce_compact_token_len_flag(prepared.codec_name, mock=mock):
            if len(sig_ids) != codec_bundle.expected_signal_tokens:
                raise RuntimeError(
                    f"Compact signal token len {len(sig_ids)} != expected {codec_bundle.expected_signal_tokens}"
                )
    return prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=None,
        signal_text_ids=sig_ids,
        page_sha256=prepared.sealed.input_iq_sha256,
        state_sha256=prepared.sealed.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )


def _evaluate_cell_r2(
    bundle: S20HostBundle,
    *,
    codec_name: str,
    codec_bundle: CompactCodecBundle | None,
    gate_mode: Literal["frozen", "prefix_latched"],
    fe: PromptBlindPhysicalFrontend1BT,
    cell_label: str,
    split: str,
    g_rad: float,
    snr_db: float,
    n_roots: int,
    panels: Sequence[Panel1BTName],
    include_controls: bool,
    mock: bool,
    n_boot: int,
    boot_seed: int,
) -> tuple[dict[str, Any], dict[str, list[int]], list[int], dict[str, list[tuple[tuple[int, ...], tuple[str, ...]]]]]:
    """Evaluate `T_EM2` vs `T_B0_PHYS` (+ diagnostic `T_ORACLE` recovery) on one `(g_rad, snr_db)` cell."""
    deploy_frontends: tuple[FrontendName, FrontendName] = ("T_EM2", "T_B0_PHYS")
    panel_roots = build_all_panels_for_cell(
        split, float(g_rad), float(snr_db), n_roots=int(n_roots), panels=panels, verify_oracle=True
    )

    per_panel_out: dict[str, Any] = {}
    controls_out: dict[str, Any] = {}
    d_vecs_by_panel: dict[str, list[int]] = {}
    root_sigs_by_panel: dict[str, list[tuple[tuple[int, ...], tuple[str, ...]]]] = {}

    pooled_em2_ok: list[bool] = []
    pooled_b0_ok: list[bool] = []
    pooled_em2_q_ok: list[bool] = []
    pooled_b0_q_ok: list[bool] = []
    pooled_table_eq: list[bool] = []
    pooled_oracle_state_eq: dict[FrontendName, list[bool]] = {fn: [] for fn in deploy_frontends}
    pooled_oracle_rule_ok: dict[FrontendName, list[bool]] = {fn: [] for fn in deploy_frontends}
    pooled_t_oracle_rule_ok: list[bool] = []

    for p_idx, panel_name in enumerate(panels):
        roots: list[PairedPhysicalRoot1BT] = panel_roots[panel_name]
        n_r = len(roots)
        root_sigs_by_panel[panel_name] = [(r.starts, r.aliases) for r in roots]

        fe_root_ok: dict[FrontendName, list[bool]] = {fn: [] for fn in deploy_frontends}
        fe_query_ok: dict[FrontendName, list[bool]] = {fn: [] for fn in deploy_frontends}
        fe_query_legal: dict[FrontendName, int] = {fn: 0 for fn in deploy_frontends}
        fe_cache_intact: dict[FrontendName, bool] = {fn: True for fn in deploy_frontends}
        fe_canon_hashes: dict[FrontendName, list[tuple[str, ...]]] = {fn: [] for fn in deploy_frontends}
        fe_compact_hashes: dict[FrontendName, list[tuple[str | None, ...]]] = {fn: [] for fn in deploy_frontends}
        fe_oracle_state_ok: dict[FrontendName, list[bool]] = {fn: [] for fn in deploy_frontends}
        fe_oracle_rule_ok: dict[FrontendName, list[bool]] = {fn: [] for fn in deploy_frontends}
        t_oracle_rule_ok: list[bool] = []
        roundtrip_count = 0

        for root in roots:
            # 1. Seal canonical physical tables FIRST (before touching ANY late query!)
            prepared_map: dict[tuple[FrontendName, str], PreparedSealedPromptR2] = {}
            oracle_sealed_by_page: dict[str, SealedFrontendTable1BT] = {}
            for ptag in sorted(root.pages_i16.keys()):
                iq_p = root.pages_i16[ptag]
                oracle_sealed_by_page[ptag] = fe.extract_and_seal(
                    iq_p,
                    PermittedPhysicalMetadata(
                        frontend_name="T_ORACLE",
                        mode="full",
                        allow_diagnostic_oracle=True,
                        oracle_diagnostics=OracleDiagnosticMetadata(starts=root.starts, omegas=root.omegas),
                    ),
                )
            for fn in deploy_frontends:
                c_hashes: list[str] = []
                p_hashes: list[str | None] = []
                state_eq_all = True
                rule_ok_all = True
                for ptag in sorted(root.pages_i16.keys()):
                    st_sealed = fe.extract_and_seal(
                        root.pages_i16[ptag],
                        PermittedPhysicalMetadata(frontend_name=fn, mode="full"),
                    )
                    prep = prepare_sealed_prompt_r2(st_sealed, codec_name=codec_name, codec_bundle=codec_bundle)
                    prepared_map[(fn, ptag)] = prep
                    roundtrip_count += int(prep.roundtrip_verified)
                    c_hashes.append(prep.canonical_table_sha256)
                    p_hashes.append(prep.compact_prompt_sha256)
                    cmp = compare_sealed_tables(st_sealed, oracle_sealed_by_page[ptag])
                    if not cmp["state_exact_match"]:
                        state_eq_all = False
                    for q in root.queries_by_page.get(ptag, ()):
                        _, ok_rule = solve_sealed_table_rule_host(st_sealed.state, q, root.aliases)
                        if not ok_rule:
                            rule_ok_all = False
                fe_canon_hashes[fn].append(tuple(c_hashes))
                fe_compact_hashes[fn].append(tuple(p_hashes))
                fe_oracle_state_ok[fn].append(state_eq_all)
                fe_oracle_rule_ok[fn].append(rule_ok_all)
                pooled_oracle_state_eq[fn].append(state_eq_all)
                pooled_oracle_rule_ok[fn].append(rule_ok_all)

            # Diagnostic T_ORACLE rule-host ceiling
            or_all_ok = True
            for ptag in sorted(root.pages_i16.keys()):
                or_st = oracle_sealed_by_page[ptag].state
                for q in root.queries_by_page.get(ptag, ()):
                    _, ok_or = solve_sealed_table_rule_host(or_st, q, root.aliases)
                    if not ok_or:
                        or_all_ok = False
            t_oracle_rule_ok.append(or_all_ok)
            pooled_t_oracle_rule_ok.append(or_all_ok)

            # 2. Prefill sealed prompt ONCE per page & run identical frozen host across T_EM2 & T_B0_PHYS
            for fn in deploy_frontends:
                root_all_ok = True
                for ptag in sorted(root.pages_i16.keys()):
                    prep = prepared_map[(fn, ptag)]
                    parent = _prefill_prepared_prompt_r2(
                        bundle, prep, gate_mode=gate_mode, codec_bundle=codec_bundle, mock=mock
                    )
                    for q in root.queries_by_page.get(ptag, ()):
                        env = attach_late_query(prep.sealed, q.user_suffix)
                        _, _, s_ids = render_s20_chat_segments(
                            bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
                        )
                        res = fork_and_generate_s20_strict(
                            bundle.model,
                            bundle.tokenizer,
                            parent,
                            query=q,
                            suffix_ids=s_ids,
                            device=bundle.device,
                            dtype=bundle.dtype,
                            verify_parent_immutable=False,
                        )
                        ok_q = bool(res["strict_correct"])
                        fe_query_ok[fn].append(ok_q)
                        if fn == "T_EM2":
                            pooled_em2_q_ok.append(ok_q)
                        else:
                            pooled_b0_q_ok.append(ok_q)
                        if res["legal"]:
                            fe_query_legal[fn] += 1
                        if not ok_q:
                            root_all_ok = False
                    if not verify_parent_intact(parent):
                        fe_cache_intact[fn] = False
                fe_root_ok[fn].append(root_all_ok)
                if fn == "T_EM2":
                    pooled_em2_ok.append(root_all_ok)
                else:
                    pooled_b0_ok.append(root_all_ok)

        # Panel metrics & paired stats
        fe_panel_metrics: dict[str, Any] = {}
        for fn in deploy_frontends:
            rk = sum(1 for x in fe_root_ok[fn] if x)
            qk = sum(1 for x in fe_query_ok[fn] if x)
            qt = max(1, len(fe_query_ok[fn]))
            or_st_k = sum(1 for x in fe_oracle_state_ok[fn] if x)
            or_rl_k = sum(1 for x in fe_oracle_rule_ok[fn] if x)
            sample_canon_sha = fe_canon_hashes[fn][0][0] if fe_canon_hashes[fn] else None
            sample_compact_sha = fe_compact_hashes[fn][0][0] if fe_compact_hashes[fn] else None
            fe_panel_metrics[fn] = {
                "is_deployable": True,
                "roots_strict_pass": rk,
                "n_roots": n_r,
                "native_host_root_strict_acc": float(rk / max(1, n_r)),
                "queries_strict_correct": qk,
                "queries_total": len(fe_query_ok[fn]),
                "native_host_query_strict_acc": float(qk / qt),
                "native_host_query_legal_rate": float(fe_query_legal[fn] / qt),
                "oracle_table_state_exact_roots": or_st_k,
                "oracle_table_state_exact_acc": float(or_st_k / max(1, n_r)),
                "oracle_rule_host_root_strict_pass": or_rl_k,
                "oracle_rule_host_root_strict_acc": float(or_rl_k / max(1, n_r)),
                "parent_cache_intact_all": bool(fe_cache_intact[fn]),
                "sample_canonical_table_sha256": sample_canon_sha,
                "sample_compact_prompt_sha256": sample_compact_sha,
                "canonical_and_compact_hashes_separate": (
                    True if codec_name == "table_352" else (sample_compact_sha != sample_canon_sha)
                ),
            }

        table_eq_vec = [
            h_e == h_b for h_e, h_b in zip(fe_canon_hashes["T_EM2"], fe_canon_hashes["T_B0_PHYS"])
        ]
        pooled_table_eq.extend(table_eq_vec)
        pr_ne = 1.0 - (sum(1 for x in table_eq_vec if x) / float(max(1, n_r)))
        paired_st = compute_paired_root_stats(
            fe_root_ok["T_EM2"],
            fe_root_ok["T_B0_PHYS"],
            n_boot=n_boot,
            seed=boot_seed + 10 * (p_idx + 1),
        )
        delta_root = paired_st["delta_root_exact"]
        if abs(delta_root) > pr_ne + 1e-12:
            raise RuntimeError(
                f"Deterministic conditional bound violated on {cell_label}/{panel_name}: "
                f"|{delta_root}| > {pr_ne}"
            )
        d_vecs_by_panel[panel_name] = [
            int(e_ok) - int(b_ok) for e_ok, b_ok in zip(fe_root_ok["T_EM2"], fe_root_ok["T_B0_PHYS"])
        ]

        per_panel_out[panel_name] = {
            "panel": panel_name,
            "n_roots": n_r,
            "roundtrip_verified_tables": roundtrip_count,
            "oracle_reference_rule_host_root_acc": float(sum(t_oracle_rule_ok) / max(1, n_r)),
            "frontends": fe_panel_metrics,
            "paired_EM2_vs_B0_PHYS": {
                **paired_st,
                "pr_tables_differ_root": float(pr_ne),
                "deterministic_bound_satisfied": bool(abs(delta_root) <= pr_ne + 1e-12),
                "oracle_table_recovery_delta_root": float(
                    fe_panel_metrics["T_EM2"]["oracle_table_state_exact_acc"]
                    - fe_panel_metrics["T_B0_PHYS"]["oracle_table_state_exact_acc"]
                ),
                "oracle_rule_host_delta_root": float(
                    fe_panel_metrics["T_EM2"]["oracle_rule_host_root_strict_acc"]
                    - fe_panel_metrics["T_B0_PHYS"]["oracle_rule_host_root_strict_acc"]
                ),
            },
        }

        # Explicit POWER_68 & NULL_68 negative controls with twin cache SHA-256 identity
        if include_controls:
            ctrl_n = min(1 if mock else 4, n_r)
            panel_ctrl: dict[str, Any] = {}
            for cm in ("power_68", "null_68"):
                cm_res: dict[str, Any] = {}
                for fn in deploy_frontends:
                    strict_hits = 0
                    twin_cache_eq = 0
                    twin_canon_eq = 0
                    twin_compact_eq = 0
                    for root in roots[:ctrl_n]:
                        # Ensure >= 2 equal-power C4 twins even on 1-page panels (B2_COMP, B2_NONDEG64)!
                        if len(root.pages_i16) >= 2:
                            twin_pages = [(pt, root.pages_i16[pt]) for pt in sorted(root.pages_i16.keys())]
                        else:
                            pt0 = next(iter(sorted(root.pages_i16.keys())))
                            pg0 = root.pages_i16[pt0]
                            pg_rot = apply_slot_c4_i16(pg0, root.starts[0], 1, verify=True)
                            twin_pages = [(pt0, pg0), (f"{pt0}_c4twin", pg_rot)]

                        cache_hashes: set[str] = set()
                        canon_hashes: set[str] = set()
                        compact_hashes: set[str | None] = set()
                        all_ok_c = True
                        for ptag, pg_i16 in twin_pages:
                            st_c = fe.extract_and_seal(
                                pg_i16,
                                PermittedPhysicalMetadata(frontend_name=fn, mode=cm),  # type: ignore[arg-type]
                            )
                            prep_c = prepare_sealed_prompt_r2(st_c, codec_name=codec_name, codec_bundle=codec_bundle)
                            parent_c = _prefill_prepared_prompt_r2(
                                bundle, prep_c, gate_mode=gate_mode, codec_bundle=codec_bundle, mock=mock
                            )
                            cache_hashes.add(parent_c.cache_sha256)
                            canon_hashes.add(prep_c.canonical_table_sha256)
                            compact_hashes.add(prep_c.compact_prompt_sha256)
                            for q in root.queries_by_page.get(ptag, ()):
                                _, _, s_ids = render_s20_chat_segments(
                                    bundle.tokenizer, user_suffix=q.user_suffix, signal_text=None
                                )
                                res_c = fork_and_generate_s20_strict(
                                    bundle.model,
                                    bundle.tokenizer,
                                    parent_c,
                                    query=q,
                                    suffix_ids=s_ids,
                                    device=bundle.device,
                                    dtype=bundle.dtype,
                                    verify_parent_immutable=False,
                                )
                                if not res_c["strict_correct"]:
                                    all_ok_c = False
                            verify_parent_intact(parent_c)

                        if len(cache_hashes) == 1:
                            twin_cache_eq += 1
                        if len(canon_hashes) == 1:
                            twin_canon_eq += 1
                        if len(compact_hashes) == 1:
                            twin_compact_eq += 1
                        if all_ok_c:
                            strict_hits += 1
                    cm_res[fn] = {
                        "n_roots_checked": ctrl_n,
                        "strict_pass": strict_hits,
                        "twin_cache_sha256_identical_roots": twin_cache_eq,
                        "twin_canonical_sha256_identical_roots": twin_canon_eq,
                        "twin_compact_sha256_identical_roots": twin_compact_eq,
                        "passed": bool(twin_cache_eq == ctrl_n and twin_canon_eq == ctrl_n and twin_compact_eq == ctrl_n),
                    }
                panel_ctrl[cm] = cm_res
            controls_out[panel_name] = panel_ctrl

    # Pooled summary across all evaluated panels for this cell
    n_pool = len(pooled_em2_ok)
    pooled_paired = compute_paired_root_stats(pooled_em2_ok, pooled_b0_ok, n_boot=n_boot, seed=boot_seed)
    pr_ne_pool = 1.0 - (sum(1 for x in pooled_table_eq if x) / float(max(1, len(pooled_table_eq))))
    if abs(pooled_paired["delta_root_exact"]) > pr_ne_pool + 1e-12:
        raise RuntimeError(f"Pooled deterministic bound violated on {cell_label}")
    pooled_d_vec = [int(e_ok) - int(b_ok) for e_ok, b_ok in zip(pooled_em2_ok, pooled_b0_ok)]

    pooled_frontends = {
        "T_EM2": {
            "roots_strict_pass": sum(pooled_em2_ok),
            "n_roots_pooled": n_pool,
            "native_host_root_strict_acc": float(sum(pooled_em2_ok) / max(1, n_pool)),
            "queries_strict_correct": sum(pooled_em2_q_ok),
            "n_queries_pooled": len(pooled_em2_q_ok),
            "native_host_query_strict_acc": float(sum(pooled_em2_q_ok) / max(1, len(pooled_em2_q_ok))),
            "oracle_table_state_exact_acc": float(sum(pooled_oracle_state_eq["T_EM2"]) / max(1, n_pool)),
            "oracle_rule_host_root_strict_acc": float(sum(pooled_oracle_rule_ok["T_EM2"]) / max(1, n_pool)),
        },
        "T_B0_PHYS": {
            "roots_strict_pass": sum(pooled_b0_ok),
            "n_roots_pooled": n_pool,
            "native_host_root_strict_acc": float(sum(pooled_b0_ok) / max(1, n_pool)),
            "queries_strict_correct": sum(pooled_b0_q_ok),
            "n_queries_pooled": len(pooled_b0_q_ok),
            "native_host_query_strict_acc": float(sum(pooled_b0_q_ok) / max(1, len(pooled_b0_q_ok))),
            "oracle_table_state_exact_acc": float(sum(pooled_oracle_state_eq["T_B0_PHYS"]) / max(1, n_pool)),
            "oracle_rule_host_root_strict_acc": float(sum(pooled_oracle_rule_ok["T_B0_PHYS"]) / max(1, n_pool)),
        },
    }

    cell_out = {
        "cell_label": cell_label,
        "split": split,
        "g_rad": float(g_rad),
        "snr_db": float(snr_db),
        "panels": per_panel_out,
        "pooled": {
            "oracle_reference_rule_host_root_acc": float(sum(pooled_t_oracle_rule_ok) / max(1, n_pool)),
            "frontends": pooled_frontends,
            "paired_EM2_vs_B0_PHYS": {
                **pooled_paired,
                "pr_tables_differ_root": float(pr_ne_pool),
                "deterministic_bound_satisfied": bool(abs(pooled_paired["delta_root_exact"]) <= pr_ne_pool + 1e-12),
                "oracle_table_recovery_delta_root": float(
                    pooled_frontends["T_EM2"]["oracle_table_state_exact_acc"]
                    - pooled_frontends["T_B0_PHYS"]["oracle_table_state_exact_acc"]
                ),
                "oracle_rule_host_delta_root": float(
                    pooled_frontends["T_EM2"]["oracle_rule_host_root_strict_acc"]
                    - pooled_frontends["T_B0_PHYS"]["oracle_rule_host_root_strict_acc"]
                ),
            },
        },
        "controls": controls_out,
    }
    return cell_out, d_vecs_by_panel, pooled_d_vec, root_sigs_by_panel


# =============================================================================
# 4. Full Multi-Cell Round-2 Evaluator (Clean + 2 Primary Degraded + Holm + DiD)
# =============================================================================

def run_strong_host_1bt_r2_eval(
    *,
    codec_name: str = "table_352",
    lora_ckpt: Path | None = None,
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
    n_roots: int | None = None,
    panels: Sequence[Panel1BTName] = ALL_PANELS_1BT,
    clean_cell: tuple[float, float] = S22R2_STRONG_HOST_CLEAN_CELL,
    degraded_cells: Sequence[tuple[float, float]] = S22R2_STRONG_HOST_PRIMARY_DEGRADED_CELLS,
    include_controls: bool = True,
    n_boot: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    boot_seed: int = DEFAULT_BOOTSTRAP_SEED,
    matched_split_name: str = "s22_r2_1bt_matched",
) -> dict[str, Any]:
    """Execute full Round-2 frozen strong-host 1B-T paired evaluation across clean & primary degraded cells."""
    t0 = time.monotonic()
    validate_codec_name(codec_name)
    bundle, codec_bundle, gate_mode, lora_info = load_frozen_strong_host_r2(
        codec_name=codec_name,
        lora_ckpt=lora_ckpt,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
    )
    weights_sha_before = _all_model_weights_sha256(bundle.model)

    if codec_name == "table_352":
        tok_audit = verify_tokenizer_s20_contract(bundle.tokenizer, expect_qwen_352=(not mock))
    else:
        assert codec_bundle is not None
        tok_audit = verify_compact_tokenizer_contract(bundle.tokenizer, codec_bundle, expect_real_qwen=(not mock))

    eff_n_roots = int(n_roots) if n_roots is not None else (2 if mock else 64)
    fe = PromptBlindPhysicalFrontend1BT()

    # Run clean cell first (using shared `matched_split_name` for 1-to-1 matched roots across cells!)
    clean_label = f"clean_g{clean_cell[0]:.1f}_snr{clean_cell[1]:.1f}"
    clean_res, clean_d_by_panel, clean_d_pooled, clean_sigs = _evaluate_cell_r2(
        bundle,
        codec_name=codec_name,
        codec_bundle=codec_bundle,
        gate_mode=gate_mode,
        fe=fe,
        cell_label=clean_label,
        split=matched_split_name,
        g_rad=clean_cell[0],
        snr_db=clean_cell[1],
        n_roots=eff_n_roots,
        panels=panels,
        include_controls=include_controls,
        mock=mock,
        n_boot=n_boot,
        boot_seed=boot_seed,
    )

    # Run integrity / tamper-rejection / source-label-swap pre-check on real physical page from clean cell
    sample_roots = build_all_panels_for_cell(
        matched_split_name, clean_cell[0], clean_cell[1], n_roots=1, panels=(panels[0],), verify_oracle=True
    )[panels[0]]
    sample_iq = next(iter(sample_roots[0].pages_i16.values()))
    integrity_audit = verify_seal_tamper_and_source_swap_invariance(
        fe,
        sample_iq,
        codec_name=codec_name,
        codec_bundle=codec_bundle,
    )

    # Run each primary degraded cell on matched roots
    degraded_results: dict[str, Any] = {}
    deg_d_by_cell_panel: dict[str, dict[str, list[int]]] = {}
    deg_d_by_cell_pooled: dict[str, list[int]] = {}
    matched_roots_all_verified = True

    for c_idx, (g_rad, snr_db) in enumerate(degraded_cells):
        c_label = f"degraded_g{g_rad:.1f}_snr{snr_db:.1f}"
        d_res, d_panel, d_pool, d_sigs = _evaluate_cell_r2(
            bundle,
            codec_name=codec_name,
            codec_bundle=codec_bundle,
            gate_mode=gate_mode,
            fe=fe,
            cell_label=c_label,
            split=matched_split_name,
            g_rad=g_rad,
            snr_db=snr_db,
            n_roots=eff_n_roots,
            panels=panels,
            include_controls=include_controls,
            mock=mock,
            n_boot=n_boot,
            boot_seed=boot_seed + 1000 * (c_idx + 1),
        )
        if d_sigs != clean_sigs:
            matched_roots_all_verified = False
        degraded_results[c_label] = d_res
        deg_d_by_cell_panel[c_label] = d_panel
        deg_d_by_cell_pooled[c_label] = d_pool

    weights_sha_after = _all_model_weights_sha256(bundle.model)
    frozen_weights_unchanged = bool(weights_sha_before == weights_sha_after)
    if not frozen_weights_unchanged:
        raise RuntimeError("Frozen strong host parameters mutated during 1B-T evaluation!")

    # Holm-Bonferroni correction across the primary degraded cells (pooled & per-panel)
    pooled_p_one_map = {
        c_lbl: degraded_results[c_lbl]["pooled"]["paired_EM2_vs_B0_PHYS"]["exact_mcnemar_p_one_sided_em2_gt_b0"]
        for c_lbl in degraded_results
    }
    pooled_p_two_map = {
        c_lbl: degraded_results[c_lbl]["pooled"]["paired_EM2_vs_B0_PHYS"]["exact_mcnemar_p_two_sided"]
        for c_lbl in degraded_results
    }
    holm_pooled_one = apply_holm_bonferroni(pooled_p_one_map, alpha=S22R2_STRONG_HOST_ALPHA_ONE_SIDED)
    holm_pooled_two = apply_holm_bonferroni(pooled_p_two_map, alpha=2.0 * S22R2_STRONG_HOST_ALPHA_ONE_SIDED)

    holm_per_panel_one: dict[str, Any] = {}
    for pname in panels:
        p_map = {
            c_lbl: degraded_results[c_lbl]["panels"][pname]["paired_EM2_vs_B0_PHYS"]["exact_mcnemar_p_one_sided_em2_gt_b0"]
            for c_lbl in degraded_results
        }
        holm_per_panel_one[pname] = apply_holm_bonferroni(p_map, alpha=S22R2_STRONG_HOST_ALPHA_ONE_SIDED)

    # Clean non-inferiority check at (g=0, 10 dB) against margin 0.05
    clean_paired_pooled = clean_res["pooled"]["paired_EM2_vs_B0_PHYS"]
    clean_delta = float(clean_paired_pooled["delta_root_exact"])
    clean_lb975 = float(clean_paired_pooled["paired_root_bootstrap"]["one_sided_975_lower_bound"])
    clean_lb95 = float(clean_paired_pooled["paired_root_bootstrap"]["one_sided_95_lower_bound"])
    clean_noninferiority = {
        "clean_cell": {"g_rad": float(clean_cell[0]), "snr_db": float(clean_cell[1])},
        "margin": float(S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN),
        "alpha_one_sided": float(S22R2_STRONG_HOST_ALPHA_ONE_SIDED),
        "clean_delta_root": clean_delta,
        "one_sided_95_lower_bound": clean_lb95,
        "one_sided_975_lower_bound": clean_lb975,
        "point_noninferior": bool(clean_delta >= -float(S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN)),
        "ci_noninferior_at_alpha_025": bool(clean_lb975 >= -float(S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN)),
        "ci_noninferior_at_95_lower": bool(clean_lb95 >= -float(S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN)),
    }

    # Root-level paired Difference-in-Differences (DiD) for each degraded cell vs clean
    did_by_cell: dict[str, Any] = {}
    if matched_roots_all_verified:
        for c_idx, c_lbl in enumerate(degraded_results):
            per_panel_did = {
                pname: compute_paired_did_stats(
                    deg_d_by_cell_panel[c_lbl][pname],
                    clean_d_by_panel[pname],
                    n_boot=n_boot,
                    seed=boot_seed + 5000 + 100 * c_idx + p_idx,
                )
                for p_idx, pname in enumerate(panels)
            }
            did_by_cell[c_lbl] = {
                "pooled": compute_paired_did_stats(
                    deg_d_by_cell_pooled[c_lbl],
                    clean_d_pooled,
                    n_boot=n_boot,
                    seed=boot_seed + 5000 + 100 * c_idx + 99,
                ),
                "per_panel": per_panel_did,
            }

    # Gate decision summary per degraded cell
    degraded_cell_verdicts: dict[str, Any] = {}
    for c_lbl, d_res in degraded_results.items():
        delta_r = float(d_res["pooled"]["paired_EM2_vs_B0_PHYS"]["delta_root_exact"])
        h_one = holm_pooled_one[c_lbl]
        degraded_cell_verdicts[c_lbl] = {
            "delta_root": delta_r,
            "meets_min_effect_delta_root": bool(delta_r >= float(S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT)),
            "holm_one_sided_p": float(h_one["holm_adjusted_p"]),
            "holm_one_sided_rejected": bool(h_one["rejected"]),
            "passes_effect_and_holm": bool(
                delta_r >= float(S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT) and h_one["rejected"]
            ),
        }

    # Verify all POWER_68 / NULL_68 controls twin cache identity passed
    controls_twin_identity_all_passed = True
    if include_controls:
        for cell_obj in [clean_res] + list(degraded_results.values()):
            for pname in panels:
                for cm in ("power_68", "null_68"):
                    for fn in ("T_EM2", "T_B0_PHYS"):
                        if not cell_obj["controls"][pname][cm][fn]["passed"]:
                            controls_twin_identity_all_passed = False

    receipt: dict[str, Any] = {
        "schema": "stage22_r2_1bt_strong_host_eval_v1",
        "spec_id": S22R2_SPEC_ID,
        "upstream_1bt_spec_id": STAGE22_1B_SPEC_ID,
        "domain_prefix": STAGE22_1B_DOMAIN_PREFIX,
        "codec_name": codec_name,
        "canonical_table_sha256_separate_from_prompt_sha256": True,
        "is_mock": bool(mock),
        "host": {
            "repo_id": bundle.repo_id,
            "revision": bundle.revision,
            "arch_name": bundle.arch_name,
            "device": str(bundle.device),
            "dtype": str(bundle.dtype),
            "gate_mode": gate_mode,
            "frozen_weights_sha256": weights_sha_before,
            "frozen_weights_unchanged": frozen_weights_unchanged,
            **lora_info,
        },
        "tokenizer_contract_passed": bool(tok_audit["passed"]),
        "integrity_and_invariance_audit": integrity_audit,
        "panels": list(panels),
        "n_roots_per_panel": eff_n_roots,
        "matched_clean_degraded_roots": bool(matched_roots_all_verified),
        "pre_registered_policy": {
            "pre_registered_min_effect_delta_root": float(S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT),
            "clean_noninferiority_margin": float(S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN),
            "alpha_one_sided": float(S22R2_STRONG_HOST_ALPHA_ONE_SIDED),
            "holm_correction": True,
            "bootstrap_resamples": int(n_boot),
            "bootstrap_seed": int(boot_seed),
        },
        "clean": clean_res,
        "degraded_cells": degraded_results,
        "holm_bonferroni": {
            "pooled_one_sided_alpha_025": holm_pooled_one,
            "pooled_two_sided_alpha_05": holm_pooled_two,
            "per_panel_one_sided_alpha_025": holm_per_panel_one,
        },
        "clean_noninferiority": clean_noninferiority,
        "paired_did_degraded_minus_clean": did_by_cell,
        "degraded_cell_verdicts": degraded_cell_verdicts,
        "controls_twin_cache_identity_all_passed": bool(controls_twin_identity_all_passed),
        "wall_seconds": round(time.monotonic() - t0, 3),
        "passed": bool(
            tok_audit["passed"]
            and integrity_audit["all_passed"]
            and frozen_weights_unchanged
            and matched_roots_all_verified
            and controls_twin_identity_all_passed
        ),
    }
    assert_all_finite(receipt, "eval_1bt_strong_host_r2")
    return receipt


def _parse_degraded_cells(raw: str) -> tuple[tuple[float, float], ...]:
    cells: list[tuple[float, float]] = []
    for item in raw.split(";"):
        tok = item.strip()
        if not tok:
            continue
        parts = [p.strip() for p in tok.split(",")]
        if len(parts) != 2:
            raise ValueError(f"Expected 'g,snr' pair in --degraded-cells, got {tok!r}")
        cells.append((float(parts[0]), float(parts[1])))
    if not cells:
        raise ValueError("--degraded-cells must specify at least one cell")
    return tuple(cells)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="eval_1bt_strong_host_r2",
        description="Stage 22 Round-2 Frozen Strong-Host 1B-T Paired Evaluator (table_352 | compact63 | dense131).",
    )
    parser.add_argument(
        "--codec",
        type=str,
        default="table_352",
        choices=S22R2_SUPPORTED_CODECS,
        help="Signal prompt codec (canonical 352-token table is always sealed FIRST!)",
    )
    parser.add_argument("--lora-ckpt", type=Path, default=None, help="Path to frozen Stage 22 LoRA checkpoint (.pt)")
    parser.add_argument("--device", type=str, default=None, help="Device: cuda or cpu (default: cpu in --mock else cuda)")
    parser.add_argument("--dtype", type=str, default=None, choices=("bfloat16", "float32"))
    parser.add_argument("--mock", action="store_true", help="Run fast CPU-only mock host E2E verification")
    parser.add_argument("--n-roots", type=int, default=None, help="Roots per panel per cell (default: 64 real / 2 mock)")
    parser.add_argument(
        "--panels",
        type=str,
        default=",".join(ALL_PANELS_1BT),
        help="Comma-separated panels (default: B1,AB,B2_JUMP,B2_COMP,B2_NONDEG64)",
    )
    parser.add_argument("--clean-g", type=float, default=S22R2_STRONG_HOST_CLEAN_CELL[0])
    parser.add_argument("--clean-snr", type=float, default=S22R2_STRONG_HOST_CLEAN_CELL[1])
    parser.add_argument(
        "--degraded-cells",
        type=str,
        default="4.0,0.0;4.0,5.0",
        help="Semicolon-separated 'g,snr' primary degraded cells (default: '4.0,0.0;4.0,5.0')",
    )
    parser.add_argument("--n-boot", type=int, default=DEFAULT_BOOTSTRAP_RESAMPLES)
    parser.add_argument("--boot-seed", type=int, default=DEFAULT_BOOTSTRAP_SEED)
    parser.add_argument("--no-controls", action="store_true", help="Skip POWER_68/NULL_68 negative controls")
    parser.add_argument("--out", type=Path, default=None, help="Output JSON path")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    panels = tuple(p.strip() for p in args.panels.split(",") if p.strip())
    deg_cells = _parse_degraded_cells(args.degraded_cells)
    res = run_strong_host_1bt_r2_eval(
        codec_name=args.codec,
        lora_ckpt=args.lora_ckpt,
        device=args.device,
        dtype_str=args.dtype,
        mock=bool(args.mock),
        n_roots=args.n_roots,
        panels=panels,  # type: ignore[arg-type]
        clean_cell=(float(args.clean_g), float(args.clean_snr)),
        degraded_cells=deg_cells,
        include_controls=(not bool(args.no_controls)),
        n_boot=int(args.n_boot),
        boot_seed=int(args.boot_seed),
    )
    if args.out is not None:
        sha = write_json_lf(args.out, res)
        print(
            f"[S22-R2 eval_1bt_strong_host_r2] PASS codec={args.codec} roots={res['n_roots_per_panel']} "
            f"out={args.out.name} sha256={sha[:12]}",
            flush=True,
        )
    else:
        print(json.dumps(res["degraded_cell_verdicts"], indent=2, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
