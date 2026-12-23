"""Resumable, Fail-Closed Wave-B L4 Execution Manifest & Preflight Validator (`wave_b_l4_plan.py`).

Encodes the exact Q0-Q7 execution queue from `MASTER_BLUEPRINT.md` Section 4.2 with:
- Hard dependency DAG (`Q0 -> Q1 -> Q2 -> Q3 -> Q4 -> Q5 -> [E1 SIGN-OFF GATE] -> Q7 -> Q6`, where BOTH `Q7` and `Q6` depend strictly on `["Q5"]` so cheap `Q7` runs BEFORE `Q6` per Ruling/Finding #9).
- Immutable `blind64` seal enforcement (`HOLD_BLIND` — never auto-executed without explicit E1 sign-off!).
- Locked `backend_tuple` verification across all resumed steps and receipts.
- Policy guardrails: bans `space_alpha_bijective_63` as primary `1B-T` / `blind64` codec, bans `B1c-DoRA`
  on L4, bans left-padding on hybrid GDN, bans `.expand()` cache forks, bans `rsLoRA 16/sqrt(r)`,
  bans `compact_q_only=True & isolate_q_gate=True`, and enforces `49.50 MiB/page` FP32 GDN accounting
  plus `< 19.5 GiB` VRAM ceiling.
- Automatic GPU-stop safety hooks (`GpuStopSafetyGuard`): local receipt-writing & pluggable shutdown
  callback with `try/finally` + signal trapping and CU budget enforcement (ZERO Colab/network imports!).
- Atomic pure-LF JSON state persistence with config/manifest SHA-256 verification for `--resume`.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import hashlib
import json
import math
from pathlib import Path
import signal
import time
from typing import Any, Callable, Sequence

from . import (
    S22_L4_CU_PER_HOUR,
    S22_L4_DEVICE_VRAM_GIB,
    S22_L4_ENGINE_SPEC_ID,
    S22_L4_GDN_PAGE_MIB,
    S22_L4_RSLORA_NUMERATOR,
    S22_L4_VRAM_LIMIT_GIB,
)
from .l4_accel_primitives import (
    BackendTuple,
    lock_backend_tuple,
    resolve_q_gate_mode,
    validate_qproj_flags,
)

WAVE_B_SCHEMA_VERSION: str = "EMFF-WAVE-B-L4-PLAN-V1"
DISQUALIFIED_PRIMARY_CODECS: frozenset[str] = frozenset({"space_alpha_bijective_63", "alpha63", "compact63"})
FORBIDDEN_L4_METHODS: frozenset[str] = frozenset({"b1c_dora", "B1c-DoRA", "dora_full_rank"})
REQUIRED_STAGE_IDS: tuple[str, ...] = ("Q0", "Q1", "Q2", "Q3", "Q4", "Q5", "Q7", "Q6")


def _canonical_json_bytes(payload: dict[str, Any]) -> bytes:
    return (json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")


def _sha256_dict(payload: dict[str, Any]) -> str:
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    ).hexdigest()


def _atomic_write_json_lf(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = _canonical_json_bytes(payload)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("wb") as fh:
        fh.write(raw)
        fh.flush()
    tmp.replace(path)


def build_default_wave_b_manifest(
    *,
    backend_tuple: BackendTuple | None = None,
    max_total_cu_budget: float = 25.0,
    max_stage_vram_gib: float = S22_L4_VRAM_LIMIT_GIB,
) -> dict[str, Any]:
    """Build the canonical Q0-Q7 Wave-B L4 execution manifest (cost-optimal post-E1 DAG: Q7 before Q6)."""
    bt_obj = backend_tuple if backend_tuple is not None else lock_backend_tuple("cpu")
    bt = bt_obj.to_dict()
    stages: list[dict[str, Any]] = [
        {
            "stage_id": "Q0",
            "title": "Archived 352 5-Replay Clamp, T1/T2 Split & 16-step SIGN Probe",
            "depends_on": [],
            "est_wall_min": 2.5,
            "est_cu": 0.11,
            "max_cu": 0.50,
            "max_vram_gib": 18.0,
            "primary_codec": "base352",
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "q_gate_mode": "p0_act_compact",
            "compact_q_only": True,
            "isolate_q_gate": False,
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "p0_act_eval_replay",
            "requires_e1_signoff": False,
            "gate": "rescue_A >= 0.50, B|gold_A(T2) <= 26/32, legal_wrong_A >= 30/32",
            "auto_stop_gpu_on_fail": True,
        },
        {
            "stage_id": "Q1",
            "title": "M14 Phase-0 Parity Microbench (causal-conv1d 5m box, S_sys, B=4/8, VRAM, checksum)",
            "depends_on": ["Q0"],
            "est_wall_min": 15.0,
            "est_cu": 0.68,
            "max_cu": 1.25,
            "max_vram_gib": 19.0,
            "primary_codec": "base352",
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "q_gate_mode": "p0_act_compact",
            "compact_q_only": True,
            "isolate_q_gate": False,
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "m14_phase0_parity",
            "requires_e1_signoff": False,
            "gate": "bypass==0.0, fp32<=1e-4/cos>=0.99999, bf16<=0.125/0flip, grad_cos>=0.9999, intact==True",
            "auto_stop_gpu_on_fail": True,
        },
        {
            "stage_id": "Q2",
            "title": "Fresh B=4 base_352 Anchor (backend_tuple lock)",
            "depends_on": ["Q1"],
            "est_wall_min": 6.0,
            "est_cu": 0.27,
            "max_cu": 0.75,
            "max_vram_gib": 18.5,
            "primary_codec": "base352",
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "q_gate_mode": "p0_act_compact",
            "compact_q_only": True,
            "isolate_q_gate": False,
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "p0_act_b4_anchor",
            "requires_e1_signoff": False,
            "gate": "Reproduces Phase-1 352 trajectory within locked BF16 tolerance",
            "auto_stop_gpu_on_fail": True,
        },
        {
            "stage_id": "Q3",
            "title": "1A Stack v2 (A-S1 v2 -> 3-seed A-D0R -> WSD-512 A-S2)",
            "depends_on": ["Q2"],
            "est_wall_min": 80.0,
            "est_cu": 3.60,
            "max_cu": 5.00,
            "max_vram_gib": 19.0,
            "primary_codec": "base352",
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "q_gate_mode": "p0_act_compact",
            "compact_q_only": True,
            "isolate_q_gate": False,
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "stack_v2_pure_tf",
            "requires_e1_signoff": False,
            "gate": "A-S1 PASS_SIGNAL_GROUNDED; A-D0R>=44/48 (min>=13/16); A-S2>=60/64",
            "auto_stop_gpu_on_fail": True,
        },
        {
            "stage_id": "Q4",
            "title": "3-Arm Signed Codec Matrix (352 vs dense155 vs arrow_colon_209) + g=0 Multi-SNR + SUFFIX-CANON-v1",
            "depends_on": ["Q3"],
            "est_wall_min": 70.0,
            "est_cu": 3.20,
            "max_cu": 4.50,
            "max_vram_gib": 19.0,
            "primary_codec": "arrow_colon_209",
            "allowed_codecs": ["base_352", "dense_signed_no_delim_155", "arrow_colon_209"],
            "optional_negative_control_codecs": ["space_alpha_bijective_63"],
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "q_gate_mode": "p0_act_compact",
            "compact_q_only": True,
            "isolate_q_gate": False,
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "codec_matrix_multi_snr",
            "requires_e1_signoff": False,
            "gate": "T_ORACLE(0/5 dB)>=58/64 (<=5 pp drop); colon209 promoted iff >=+3 pp or ERR_A -30%",
            "auto_stop_gpu_on_fail": True,
        },
        {
            "stage_id": "Q5",
            "title": "Frozen Strong-Host 1B-T on stage22_1bt_pub128 + 1B-T-HOL A-D + N=256 Stress",
            "depends_on": ["Q4"],
            "est_wall_min": 40.0,
            "est_cu": 1.80,
            "max_cu": 2.75,
            "max_vram_gib": 19.0,
            "primary_codec": "arrow_colon_209",
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "q_gate_mode": "p0_act_compact",
            "compact_q_only": True,
            "isolate_q_gate": False,
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "eval_1bt_frozen_host_v2",
            "requires_e1_signoff": False,
            "gate": "ctrl==0/128 (stress 0/256), C3<=0.33, Holm K=2 LB>+0.20, NI LB>-0.05, 1B-T-HOL A+B pass",
            "auto_stop_gpu_on_fail": True,
        },
        {
            "stage_id": "Q7",
            "title": "S5 Qwen2.5-3B Pure-Attention Control + Track 1D Open-Spec NL RF Pilot",
            "depends_on": ["Q5"],
            "est_wall_min": 68.0,
            "est_cu": 3.10,
            "max_cu": 4.30,
            "max_vram_gib": 18.5,
            "primary_codec": "arrow_colon_209",
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "none",
            "gdn_page_mib": 0.0,
            "q_gate_mode": "no_gate_pure_attn",
            "compact_q_only": False,
            "isolate_q_gate": False,
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "s5_crossarch_and_track1d",
            "requires_e1_signoff": True,
            "gate": "RuleHost < 20% vs LLM >= 80% on Track 1D; S5 L8/L35 cross-arch verdict",
            "auto_stop_gpu_on_fail": True,
        },
        {
            "stage_id": "Q6",
            "title": "Post-1B-T 1C-Conjugation (confirm128, BD-Orth-ConstNorm, I1-I6, M2-act vs M6-act)",
            "depends_on": ["Q5"],
            "est_wall_min": 204.0,
            "est_cu": 9.40,
            "max_cu": 12.00,
            "max_vram_gib": 19.2,
            "primary_codec": "bd_orth_constnorm",
            "padding_side": "right",
            "use_expand_fork": False,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "q_gate_mode": "c_qgate_unmasked",
            "compact_q_only": False,
            "isolate_q_gate": False,  # C-QGate / M2-act vs M6-act
            "rslora_numerator": S22_L4_RSLORA_NUMERATOR,
            "method": "track1c_conjugation_r2",
            "requires_e1_signoff": True,
            "gate": "M2-act - M6-act >= +1.0 logit (p<0.025), SIGN>=15/32, PHASE_IM>=7/16, JUMP_LOC>=12/16, flip>=85%",
            "auto_stop_gpu_on_fail": True,
        },
    ]

    est_total_cu = round(sum(float(s["est_cu"]) for s in stages), 4)
    core_q0_q5_cu = round(sum(float(s["est_cu"]) for s in stages if s["stage_id"] in {"Q0", "Q1", "Q2", "Q3", "Q4", "Q5"}), 4)
    manifest: dict[str, Any] = {
        "schema_version": WAVE_B_SCHEMA_VERSION,
        "engine_spec_id": S22_L4_ENGINE_SPEC_ID,
        "hardware": {
            "device": "NVIDIA L4",
            "device_vram_gib": S22_L4_DEVICE_VRAM_GIB,
            "max_stage_vram_gib": float(max_stage_vram_gib),
            "cu_per_hour": S22_L4_CU_PER_HOUR,
            "mamba_ssm_dtype": "float32",
            "gdn_page_mib": S22_L4_GDN_PAGE_MIB,
            "tf32_enabled": False,
        },
        "backend_tuple": bt,
        "compute_abi_sha256": bt_obj.compute_abi_sha256(),
        "blind64_policy": {
            "status": "HOLD_BLIND_SEALED_UNTOUCHED",
            "auto_unseal_allowed": False,
            "requires_dot_signoff_id": "Dot2API_58_plus_E1",
        },
        "safety_policy": {
            "auto_gpu_stop_enabled": True,
            "stop_on_stage_failure": True,
            "stop_on_cu_budget_exceeded": True,
            "stop_on_backend_mismatch": True,
            "max_total_cu_budget": float(max_total_cu_budget),
        },
        "budget_summary": {
            "core_q0_q5_est_cu": core_q0_q5_cu,
            "full_q0_q7_est_cu": est_total_cu,
            "total_est_wall_min": round(sum(float(s["est_wall_min"]) for s in stages), 2),
        },
        "stages": stages,
    }
    manifest["manifest_sha256"] = _sha256_dict(manifest)
    return manifest


def validate_wave_b_manifest(manifest: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed preflight validator for Wave-B Q0-Q7 manifests."""
    errors: list[str] = []
    warnings: list[str] = []

    if manifest.get("schema_version") != WAVE_B_SCHEMA_VERSION:
        errors.append(f"Invalid schema_version: {manifest.get('schema_version')!r}")

    # Verify manifest integrity hash if present
    recorded_sha = manifest.get("manifest_sha256")
    if recorded_sha is not None:
        m_copy = {k: v for k, v in manifest.items() if k != "manifest_sha256"}
        computed_sha = _sha256_dict(m_copy)
        if recorded_sha != computed_sha:
            errors.append(f"manifest_sha256 mismatch: recorded={recorded_sha} computed={computed_sha}")

    # Hardware & blind64 checks
    hw = manifest.get("hardware", {})
    if hw.get("tf32_enabled", True) is not False:
        errors.append("hardware.tf32_enabled must be strictly False")
    if float(hw.get("max_stage_vram_gib", 99.0)) >= S22_L4_DEVICE_VRAM_GIB:
        errors.append("hardware.max_stage_vram_gib exceeds L4 physical memory")
    if float(hw.get("max_stage_vram_gib", 99.0)) > S22_L4_VRAM_LIMIT_GIB:
        errors.append(f"hardware.max_stage_vram_gib exceeds locked limit {S22_L4_VRAM_LIMIT_GIB} GiB")
    if hw.get("mamba_ssm_dtype") == "float32" and float(hw.get("gdn_page_mib", 0.0)) < S22_L4_GDN_PAGE_MIB:
        errors.append(
            f"Under-accounted FP32 GDN page size: {hw.get('gdn_page_mib')} < {S22_L4_GDN_PAGE_MIB} MiB"
        )

    b64 = manifest.get("blind64_policy", {})
    if b64.get("auto_unseal_allowed", True) is not False:
        errors.append("blind64_policy.auto_unseal_allowed must be strictly False")

    safety = manifest.get("safety_policy", {})
    if safety.get("auto_gpu_stop_enabled", False) is not True:
        errors.append("safety_policy.auto_gpu_stop_enabled must be strictly True")
    max_cu_budget = float(safety.get("max_total_cu_budget", 0.0))
    if not math.isfinite(max_cu_budget) or max_cu_budget <= 0.0:
        errors.append(f"Invalid safety_policy.max_total_cu_budget: {max_cu_budget}")

    stages = manifest.get("stages", [])
    if not isinstance(stages, list) or not stages:
        errors.append("stages must be a non-empty list")
        return {"passed": False, "errors": errors, "warnings": warnings, "stage_count": 0}

    seen_ids: list[str] = []
    seen_set: set[str] = set()
    est_sum = 0.0

    for idx, st in enumerate(stages):
        sid = str(st.get("stage_id", ""))
        if not sid:
            errors.append(f"stages[{idx}] missing stage_id")
            continue
        if sid in seen_set:
            errors.append(f"Duplicate stage_id: {sid}")
            continue
        for dep in st.get("depends_on", []):
            if dep not in seen_set:
                errors.append(f"Stage {sid} depends_on {dep!r} which has not appeared earlier (DAG order error)")
        seen_ids.append(sid)
        seen_set.add(sid)

        codec = str(st.get("primary_codec", ""))
        if codec in DISQUALIFIED_PRIMARY_CODECS:
            errors.append(f"Stage {sid} uses disqualified primary codec {codec!r} (Dispute D1)")
        method = str(st.get("method", ""))
        if method in FORBIDDEN_L4_METHODS:
            errors.append(f"Stage {sid} uses forbidden L4 method {method!r} (OOM ban, Dispute D4)")
        if st.get("padding_side") != "right":
            errors.append(f"Stage {sid} must use padding_side='right' for hybrid GDN")
        if bool(st.get("use_expand_fork", False)):
            errors.append(f"Stage {sid} forbids .expand() cache forks")
        if st.get("mamba_ssm_dtype") == "float32" and float(st.get("gdn_page_mib", 0.0)) < S22_L4_GDN_PAGE_MIB:
            errors.append(f"Stage {sid} under-accounts FP32 GDN page memory (< {S22_L4_GDN_PAGE_MIB} MiB)")
        try:
            validate_qproj_flags(
                compact_q_only=bool(st.get("compact_q_only", False)),
                isolate_q_gate=bool(st.get("isolate_q_gate", False)),
            )
            if "q_gate_mode" in st and st.get("q_gate_mode") is not None:
                raw_qgm = str(st["q_gate_mode"])
                resolve_q_gate_mode(
                    raw_qgm,
                    compact_q_only=bool(st.get("compact_q_only", False)),
                    isolate_q_gate=bool(st.get("isolate_q_gate", False)),
                    has_interleaved_q_gate=(raw_qgm != "no_gate_pure_attn"),
                )
        except ValueError as exc:
            errors.append(f"Stage {sid} Ruling H6 violation: {exc}")

        rslora_num = float(st.get("rslora_numerator", S22_L4_RSLORA_NUMERATOR))
        if math.isclose(rslora_num, 16.0, abs_tol=1e-9):
            errors.append(f"Stage {sid} forbids rslora_numerator=16.0 (silent 4x LR jump, Ruling H6)")
        if not math.isfinite(rslora_num) or rslora_num <= 0.0:
            errors.append(f"Stage {sid} invalid rslora_numerator={rslora_num}")

        vram = float(st.get("max_vram_gib", 99.0))
        if not math.isfinite(vram) or vram > S22_L4_VRAM_LIMIT_GIB:
            errors.append(f"Stage {sid} max_vram_gib={vram} exceeds {S22_L4_VRAM_LIMIT_GIB} GiB")

        est_cu = float(st.get("est_cu", -1.0))
        max_cu = float(st.get("max_cu", -1.0))
        if not math.isfinite(est_cu) or est_cu < 0.0 or not math.isfinite(max_cu) or max_cu < est_cu:
            errors.append(f"Stage {sid} invalid CU bounds: est_cu={est_cu}, max_cu={max_cu}")
        est_sum += max(0.0, est_cu)

        if not bool(st.get("auto_stop_gpu_on_fail", False)):
            errors.append(f"Stage {sid} must enable auto_stop_gpu_on_fail=True")

        if sid in {"Q6", "Q7"} and st.get("requires_e1_signoff") is not True:
            errors.append(f"Stage {sid} must require independent E1 sign-off (Dot #59 Choice A)")
        if sid == "Q7" and "Q6" in st.get("depends_on", []):
            errors.append("Stage Q7 must depend on ['Q5'], not 'Q6' (Ruling/Finding #9: Q7 runs before Q6)")

    missing = [req for req in REQUIRED_STAGE_IDS if req not in seen_set]
    if missing:
        errors.append(f"Manifest missing required Wave-B stages: {missing}")

    if est_sum > max_cu_budget:
        errors.append(f"Total estimated CU {est_sum:.3f} exceeds safety max_total_cu_budget {max_cu_budget:.3f}")

    # Enforce strict Q5 -> {Q7, Q6} post-E1 order (neither Q6 nor Q7 may preempt Q5!)
    if "Q5" in seen_ids and "Q6" in seen_ids and seen_ids.index("Q6") < seen_ids.index("Q5"):
        errors.append("Track 1C (Q6) cannot execute before Track 1B-T (Q5)")
    if "Q5" in seen_ids and "Q7" in seen_ids and seen_ids.index("Q7") < seen_ids.index("Q5"):
        errors.append("Track 1D / S5 (Q7) cannot execute before Track 1B-T (Q5)")

    return {
        "passed": len(errors) == 0,
        "errors": errors,
        "warnings": warnings,
        "stage_count": len(seen_ids),
        "stage_order": seen_ids,
        "est_total_cu": round(est_sum, 4),
        "max_total_cu_budget": max_cu_budget,
    }


@dataclass
class GpuStopSafetyGuard:
    """Automatic GPU-stop safety hook manager (local receipt + injectable callback; ZERO network APIs)."""

    receipt_path: Path
    max_cu_budget: float
    stop_callback: Callable[[str, dict[str, Any]], None] | None = None
    install_signal_handlers: bool = False
    _triggered: bool = field(default=False, init=False)
    _stop_reason: str | None = field(default=None, init=False)
    _prev_handlers: dict[int, Any] = field(default_factory=dict, init=False)

    @property
    def triggered(self) -> bool:
        return self._triggered

    @property
    def stop_reason(self) -> str | None:
        return self._stop_reason

    def trigger_stop(self, reason: str, details: dict[str, Any] | None = None) -> dict[str, Any]:
        if self._triggered:
            return {"already_triggered": True, "reason": self._stop_reason}
        self._triggered = True
        self._stop_reason = str(reason)
        receipt = {
            "event": "GPU_STOP_SAFETY_HOOK_TRIGGERED",
            "reason": self._stop_reason,
            "timestamp_unix": round(time.time(), 3),
            "max_cu_budget": float(self.max_cu_budget),
            "details": dict(details or {}),
            "callback_invoked": False,
        }
        if self.stop_callback is not None:
            self.stop_callback(self._stop_reason, receipt)
            receipt["callback_invoked"] = True
        _atomic_write_json_lf(self.receipt_path, receipt)
        return receipt

    def check_cu_budget(self, spent_cu: float, *, stage_id: str) -> None:
        if float(spent_cu) > float(self.max_cu_budget):
            self.trigger_stop(
                f"CU_BUDGET_EXCEEDED:{stage_id}",
                {"spent_cu": float(spent_cu), "limit_cu": float(self.max_cu_budget), "stage_id": stage_id},
            )
            raise RuntimeError(
                f"CU budget exceeded at {stage_id}: spent={spent_cu:.4f} > limit={self.max_cu_budget:.4f}"
            )

    def _signal_handler(self, signum: int, _frame: Any) -> None:
        self.trigger_stop(f"SIGNAL_{signum}", {"signum": int(signum)})
        raise KeyboardInterrupt(f"Wave-B stopped by signal {signum}")

    def __enter__(self) -> GpuStopSafetyGuard:
        if self.install_signal_handlers:
            for sig in (signal.SIGINT, signal.SIGTERM):
                try:
                    self._prev_handlers[int(sig)] = signal.getsignal(sig)
                    signal.signal(sig, self._signal_handler)
                except (ValueError, OSError):
                    continue
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, _tb: Any) -> bool:
        for sig_int, prev in self._prev_handlers.items():
            try:
                signal.signal(sig_int, prev)
            except (ValueError, OSError):
                continue
        self._prev_handlers.clear()
        if exc_type is not None and not self._triggered:
            self.trigger_stop(
                f"UNHANDLED_EXCEPTION:{exc_type.__name__}",
                {"message": str(exc_val)},
            )
        return False


class WaveBPlanState:
    """Resumable, fail-closed Wave-B state tracker keyed by `manifest_sha256` & `backend_tuple`."""

    def __init__(self, manifest: dict[str, Any], state_path: Path) -> None:
        val = validate_wave_b_manifest(manifest)
        if not val["passed"]:
            raise ValueError(f"Invalid Wave-B manifest: {val['errors']}")
        self.manifest = manifest
        self.state_path = Path(state_path)
        self.stages_by_id: dict[str, dict[str, Any]] = {s["stage_id"]: s for s in manifest["stages"]}
        self.state: dict[str, Any] = self._load_or_init()

    def _init_fresh(self) -> dict[str, Any]:
        return {
            "schema_version": WAVE_B_SCHEMA_VERSION,
            "manifest_sha256": self.manifest["manifest_sha256"],
            "backend_tuple": dict(self.manifest["backend_tuple"]),
            "spent_cu": 0.0,
            "halted": False,
            "halt_reason": None,
            "completed_stages": {},
            "failed_stages": {},
        }

    def _load_or_init(self) -> dict[str, Any]:
        if not self.state_path.is_file():
            data = self._init_fresh()
            _atomic_write_json_lf(self.state_path, data)
            return data
        with self.state_path.open("r", encoding="utf-8") as fh:
            data = json.load(fh)
        if data.get("manifest_sha256") != self.manifest["manifest_sha256"]:
            raise RuntimeError(
                "Resume rejected: manifest_sha256 mismatch "
                f"(state={data.get('manifest_sha256')} != manifest={self.manifest['manifest_sha256']})"
            )
        if data.get("backend_tuple") != self.manifest["backend_tuple"]:
            raise RuntimeError(
                "Resume rejected: backend_tuple mismatch "
                f"(state={data.get('backend_tuple')} != manifest={self.manifest['backend_tuple']})"
            )
        return data

    def next_ready_stage(self) -> dict[str, Any] | None:
        if self.state.get("halted", False):
            return None
        done = set(self.state.get("completed_stages", {}).keys())
        for st in self.manifest["stages"]:
            sid = st["stage_id"]
            if sid in done:
                continue
            if all(dep in done for dep in st.get("depends_on", [])):
                return st
        return None

    def record_stage_result(
        self,
        stage_id: str,
        *,
        passed: bool,
        elapsed_s: float,
        cu_used: float,
        peak_vram_gib: float,
        backend_tuple: dict[str, Any],
        receipt_sha256: str,
        safety_guard: GpuStopSafetyGuard | None = None,
        notes: str = "",
    ) -> dict[str, Any]:
        if stage_id not in self.stages_by_id:
            raise KeyError(f"Unknown stage_id: {stage_id!r}")
        if self.state.get("halted", False):
            raise RuntimeError(f"Wave-B plan already halted: {self.state.get('halt_reason')}")
        if backend_tuple != self.manifest["backend_tuple"]:
            reason = f"BACKEND_TUPLE_MISMATCH:{stage_id}"
            self.state["halted"] = True
            self.state["halt_reason"] = reason
            _atomic_write_json_lf(self.state_path, self.state)
            if safety_guard is not None:
                safety_guard.trigger_stop(reason, {"expected": self.manifest["backend_tuple"], "got": backend_tuple})
            raise RuntimeError(f"Backend tuple mismatch recording {stage_id}")

        st = self.stages_by_id[stage_id]
        done = set(self.state["completed_stages"].keys())
        unmet = [d for d in st.get("depends_on", []) if d not in done]
        if unmet:
            raise RuntimeError(f"Stage {stage_id} dependencies not complete: {unmet}")

        cu_f = float(cu_used)
        vram_f = float(peak_vram_gib)
        if not (math.isfinite(cu_f) and cu_f >= 0.0 and math.isfinite(vram_f) and vram_f >= 0.0):
            raise ValueError(f"Non-finite/negative telemetry for {stage_id}: cu={cu_used}, vram={peak_vram_gib}")

        new_total_cu = float(self.state["spent_cu"]) + cu_f
        self.state["spent_cu"] = round(new_total_cu, 6)
        entry = {
            "stage_id": stage_id,
            "passed": bool(passed),
            "elapsed_s": round(float(elapsed_s), 3),
            "cu_used": round(cu_f, 6),
            "peak_vram_gib": round(vram_f, 4),
            "receipt_sha256": str(receipt_sha256),
            "notes": str(notes),
            "recorded_unix": round(time.time(), 3),
        }

        max_cu_budget = float(self.manifest["safety_policy"]["max_total_cu_budget"])
        vram_limit = float(st["max_vram_gib"])
        stage_max_cu = float(st["max_cu"])

        fail_reason: str | None = None
        if not passed:
            fail_reason = f"STAGE_GATE_FAILED:{stage_id}"
        elif vram_f > vram_limit:
            fail_reason = f"VRAM_LIMIT_EXCEEDED:{stage_id}:{vram_f:.3f}>{vram_limit:.3f}"
        elif cu_f > stage_max_cu:
            fail_reason = f"STAGE_CU_LIMIT_EXCEEDED:{stage_id}:{cu_f:.3f}>{stage_max_cu:.3f}"
        elif new_total_cu > max_cu_budget:
            fail_reason = f"TOTAL_CU_BUDGET_EXCEEDED:{stage_id}:{new_total_cu:.3f}>{max_cu_budget:.3f}"

        if fail_reason is not None:
            entry["fail_reason"] = fail_reason
            self.state["failed_stages"][stage_id] = entry
            self.state["halted"] = True
            self.state["halt_reason"] = fail_reason
            _atomic_write_json_lf(self.state_path, self.state)
            if safety_guard is not None:
                safety_guard.trigger_stop(fail_reason, entry)
            return entry

        self.state["completed_stages"][stage_id] = entry
        _atomic_write_json_lf(self.state_path, self.state)
        return entry


def _parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Stage 22 Wave-B L4 Execution Manifest & Preflight Validator")
    sub = p.add_subparsers(dest="cmd", required=True)

    p_init = sub.add_parser("init", help="Generate canonical Q0-Q7 Wave-B manifest JSON")
    p_init.add_argument("--output", type=Path, required=True)
    p_init.add_argument("--max-cu", type=float, default=25.0)

    p_val = sub.add_parser("validate", help="Fail-closed preflight validation of a Wave-B manifest JSON")
    p_val.add_argument("--manifest", type=Path, required=True)

    p_next = sub.add_parser("next-ready", help="Show next ready stage given manifest & resumable state JSON")
    p_next.add_argument("--manifest", type=Path, required=True)
    p_next.add_argument("--state", type=Path, required=True)
    return p.parse_args(list(argv) if argv is not None else None)


def main(argv: Sequence[str] | None = None) -> int:
    args = _parse_args(argv)
    if args.cmd == "init":
        manifest = build_default_wave_b_manifest(max_total_cu_budget=float(args.max_cu))
        _atomic_write_json_lf(args.output, manifest)
        print(json.dumps(manifest, indent=2, sort_keys=True, allow_nan=False))
        return 0
    if args.cmd == "validate":
        with args.manifest.open("r", encoding="utf-8") as fh:
            manifest = json.load(fh)
        report = validate_wave_b_manifest(manifest)
        print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
        return 0 if report["passed"] else 1
    if args.cmd == "next-ready":
        with args.manifest.open("r", encoding="utf-8") as fh:
            manifest = json.load(fh)
        tracker = WaveBPlanState(manifest, args.state)
        nxt = tracker.next_ready_stage()
        print(json.dumps({"next_ready": nxt, "halted": tracker.state["halted"], "spent_cu": tracker.state["spent_cu"]}, indent=2, sort_keys=True, allow_nan=False))
        return 0 if not tracker.state["halted"] else 1
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
