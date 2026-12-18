"""Stage 20B Continuous RND Orthogonal Frontend (`24 -> 64 -> H`, ZERO SVD, ZERO Bridge/MLP).

Implements Section 3.1 of `EMFF-S20-21-A63-v1`:
1. Lossless `24 -> 307` gate (`verify_lossless_24_to_307`, FP32 `torch.equal`, diff `0.0`).
2. `u = [U[..., :24], 0^40]` (64D), `z = u / ||u||_2` (canon zero FP32; zero norm / non-finite /
   non-zero padding raises `BlockedFeatureMappingError`).
3. `Q[H, 64]` constructed on CPU FP32 from `randn([H, 64], Generator.manual_seed(19201))` thin QR
   with column sign-fixing so `diag(R) >= 0` (`0 -> +1`); asserts `maxabs(Q^T Q - I) <= 1e-5`.
4. `embed_c` recomputed in CPU FP64 from frozen `embed_tokens.weight` and asserted within `1e-8`
   of locked `0.6592190364684776` on real Qwen3.5-4B (mock host uses exact locked value).
5. `X = BF16(c * z @ Q^T)` (`[B, 10, H]`), matmul and scaling strictly in FP32 before dtype cast.
6. Blind-anchor recovery audit WITHOUT borrowing original norm:
   `w = (float(X) / c) @ Q`, `a = w0 + w1 > 0`, `u24_rec = w[:24] / a`, `max_abs_err <= 0.05` (BF16),
   re-decoded dual-oracle truths 100% invariant, counterfactual pairs BF16-byte distinct,
   and `POWER_68 == 0.0`, `NULL_68 == 0.0`, `TEXT_STRUCT == 0.0`.
"""
from __future__ import annotations

from collections import OrderedDict
import math
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from . import (
    S20_EMBED_C_TOL,
    S20_LOCKED_EMBED_C,
    S20_NUM_OP_ROWS,
    S20_PROJ_DIM,
    S20_Q_SEED,
    S20_RAW_24_DIM,
)
from .data_s20 import (
    BlockedFeatureMappingError,
    MAX_SLOTS,
    PAIR_INDICES,
    QuantizedOperatorState,
    S20AbstRoot,
    S20B1Root,
    S20B2Root,
    _hash_state_rows,
    canon_zero_f32,
    encode_s20_state_to_307d_rows,
    extract_24d_from_307d,
    extract_s20_operator_state,
    oracle_o2_state_solve,
    verify_lossless_24_to_307,
)


def compute_frozen_embed_rms_fp64(model: nn.Module, *, chunk_rows: int = 4096) -> float:
    """Compute exact row-L2 RMS `c = sqrt((1/V) * sum_v ||E_v||_2^2)` in chunked CPU FP64 (< 160 MB RAM)."""
    emb = model.get_input_embeddings()
    if emb is None or not hasattr(emb, "weight"):
        raise ValueError("Model does not expose input embedding weight")
    w_ref = emb.weight.detach()
    if w_ref.ndim != 2 or int(w_ref.shape[0]) < 1:
        raise ValueError(f"Expected 2D embedding weight table, got {tuple(w_ref.shape)}")
    n_rows = int(w_ref.shape[0])
    step = max(1, int(chunk_rows))
    sq_sum = 0.0
    for start in range(0, n_rows, step):
        chunk = w_ref[start : start + step].to(device="cpu", dtype=torch.float64)
        sq_sum += float(chunk.pow(2).sum().item())
    c = math.sqrt(sq_sum / float(n_rows))
    if not (c > 0.0 and math.isfinite(c)):
        raise RuntimeError(f"Invalid measured embed row-L2 RMS c={c}")
    return c


def build_rnd_q_matrix(
    hidden_size: int,
    *,
    proj_dim: int = S20_PROJ_DIM,
    seed: int = S20_Q_SEED,
    ortho_tol: float = 1e-5,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Construct CPU FP32 thin-QR orthonormal `Q[H, 64]` with non-negative R diagonal (`0 -> +1`)."""
    h = int(hidden_size)
    k = int(proj_dim)
    if h < k:
        raise ValueError(f"hidden_size ({h}) must be >= proj_dim ({k})")
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    g = torch.randn((h, k), generator=gen, dtype=torch.float32)
    q, r = torch.linalg.qr(g, mode="reduced")
    diag_r = torch.diagonal(r)
    # Section 3.1: multiply columns by sign of diag(R) with 0 -> +1
    diag_sign = torch.where(diag_r >= 0.0, torch.ones_like(diag_r), -torch.ones_like(diag_r))
    q_pos = canon_zero_f32(q * diag_sign.unsqueeze(0))

    eye_f32 = torch.eye(k, dtype=torch.float32)
    eye_f64 = torch.eye(k, dtype=torch.float64)
    err_maxabs_f32 = float((q_pos.transpose(0, 1) @ q_pos - eye_f32).abs().max().item())
    q64 = q_pos.to(dtype=torch.float64)
    err_maxabs_f64 = float((q64.transpose(0, 1) @ q64 - eye_f64).abs().max().item())
    err_l2_f64 = float(torch.linalg.matrix_norm(q64.transpose(0, 1) @ q64 - eye_f64, ord=2).item())

    if err_maxabs_f32 > float(ortho_tol) or err_maxabs_f64 > float(ortho_tol):
        raise RuntimeError(
            f"RND QR orthonormality check failed: maxabs_f32={err_maxabs_f32}, maxabs_f64={err_maxabs_f64} > {ortho_tol}"
        )

    telemetry = {
        "proj_variant": "rnd",
        "algorithm": "cpu_fp32_randn_thin_qr_nonneg_r_diag",
        "seed": int(seed),
        "hidden_size": h,
        "proj_dim": k,
        "orthonormality_maxabs_f32": err_maxabs_f32,
        "orthonormality_maxabs_f64": err_maxabs_f64,
        "orthonormality_l2_f64": err_l2_f64,
    }
    return q_pos.contiguous(), telemetry


class S20BContRndFrontend(nn.Module):
    """Frozen Stage 20B continuous `RND` frontend (`0` trainable parameters, ZERO SVD/bridge/MLP)."""

    def __init__(
        self,
        q_matrix: torch.Tensor,
        embed_c: float = S20_LOCKED_EMBED_C,
        *,
        telemetry: dict[str, Any] | None = None,
    ) -> None:
        super().__init__()
        if q_matrix.ndim != 2 or int(q_matrix.shape[1]) != S20_PROJ_DIM:
            raise ValueError(f"Expected Q shape [H, {S20_PROJ_DIM}], got {tuple(q_matrix.shape)}")
        if not (float(embed_c) > 0.0 and math.isfinite(float(embed_c))):
            raise ValueError(f"embed_c must be finite positive, got {embed_c}")
        self.hidden_size = int(q_matrix.shape[0])
        self.proj_dim = int(q_matrix.shape[1])
        self.embed_c = float(embed_c)
        self.proj_variant = "rnd"
        self.telemetry = dict(telemetry or {})
        self._emb_lru: OrderedDict[tuple[str, torch.dtype], torch.Tensor] = OrderedDict()
        self._emb_lru_max: int = 4096
        self.register_buffer("Q", q_matrix.detach().to(dtype=torch.float32).contiguous(), persistent=True)

    @classmethod
    def from_model(
        cls,
        model: nn.Module,
        *,
        is_mock: bool = False,
        seed: int = S20_Q_SEED,
        embed_c_tol: float = S20_EMBED_C_TOL,
    ) -> S20BContRndFrontend:
        cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
        hidden_size = int(getattr(cfg, "hidden_size"))
        measured_c = compute_frozen_embed_rms_fp64(model)
        if not is_mock:
            diff = abs(measured_c - S20_LOCKED_EMBED_C)
            if diff > float(embed_c_tol):
                raise RuntimeError(
                    f"Real host embed_c mismatch: measured={measured_c:.16f}, "
                    f"locked={S20_LOCKED_EMBED_C:.16f}, diff={diff:.3e} > tol={embed_c_tol:.1e}"
                )
        q_mat, tele = build_rnd_q_matrix(hidden_size, proj_dim=S20_PROJ_DIM, seed=seed)
        tele["measured_embed_c_fp64"] = measured_c
        tele["locked_embed_c"] = S20_LOCKED_EMBED_C
        tele["embed_c_abs_diff"] = abs(measured_c - S20_LOCKED_EMBED_C)
        tele["is_mock"] = bool(is_mock)
        return cls(q_mat, embed_c=S20_LOCKED_EMBED_C, telemetry=tele)

    def encode_rows_24_to_64_unit(self, rows_307: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        """Verify lossless 24->307, zero-pad `u=[U[...,:24], 0^40]`, unit-normalize `z=u/||u||_2`."""
        verify_lossless_24_to_307(rows_307)
        u_24 = extract_24d_from_307d(rows_307)
        u_64 = F.pad(u_24, (0, S20_PROJ_DIM - S20_RAW_24_DIM), value=0.0)
        if float(u_64[..., S20_RAW_24_DIM:].abs().max().item()) != 0.0:
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-zero padding cols 24..63")
        norms = torch.linalg.norm(u_64, dim=-1, keepdim=True)
        if not bool(torch.isfinite(norms).all().item()) or bool((norms <= 0.0).any().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: zero-norm or non-finite row")
        z = canon_zero_f32(u_64 / norms)
        if float(z[..., S20_RAW_24_DIM:].abs().max().item()) != 0.0:
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-zero padding in unit z")
        return z, norms.squeeze(-1)

    def lift_rows(
        self,
        rows_307: torch.Tensor,
        *,
        out_dtype: torch.dtype | None = None,
        state_sha256: str | None = None,
    ) -> torch.Tensor:
        """Compute `X = out_dtype(c * z @ Q^T)` in FP32 before final cast (`[..., 10, H]`).

        When `state_sha256` is supplied for a canonicalized `[10, 307]` state, caches the frozen
        projected embedding on CPU in `out_dtype` so repeated training steps skip redundant
        lossless checks and matmuls while remaining bit-identical.
        """
        eff_dtype = out_dtype if out_dtype is not None else torch.float32
        target_dev = rows_307.device
        cache_key = (str(state_sha256), eff_dtype) if (state_sha256 and rows_307.ndim == 2) else None
        if cache_key is not None and cache_key in self._emb_lru:
            self._emb_lru.move_to_end(cache_key)
            return self._emb_lru[cache_key].to(device=target_dev, non_blocking=False)

        z, _ = self.encode_rows_24_to_64_unit(rows_307)
        q_mat = self.Q.to(dtype=torch.float32, device=z.device)
        emb = canon_zero_f32(self.embed_c * torch.matmul(z, q_mat.transpose(0, 1)))
        if out_dtype is not None and out_dtype != torch.float32:
            emb = emb.to(dtype=out_dtype)

        if cache_key is not None:
            self._emb_lru[cache_key] = emb.detach().to(device="cpu").contiguous()
            if len(self._emb_lru) > self._emb_lru_max:
                self._emb_lru.popitem(last=False)
        return emb

    def forward(
        self,
        state: QuantizedOperatorState,
        *,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        rows = encode_s20_state_to_307d_rows(state)
        return self.lift_rows(rows, out_dtype=out_dtype, state_sha256=state.state_sha256)

    @torch.no_grad()
    def blind_anchor_recover_u24(
        self,
        sig_emb: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Section 3.1 blind recovery WITHOUT borrowing original norm:
        `w = (float(X) / c) @ Q`, `a = w[..., 0] + w[..., 1] > 0`, `u24_rec = w[..., :24] / a`.
        """
        q_mat = self.Q.to(dtype=torch.float32, device=sig_emb.device)
        w = torch.matmul(sig_emb.to(dtype=torch.float32) / self.embed_c, q_mat)
        a = w[..., 0] + w[..., 1]
        if not bool(torch.isfinite(a).all().item()) or bool((a <= 0.0).any().item()):
            raise BlockedFeatureMappingError(
                f"BLOCKED_FEATURE_MAPPING: blind anchor sum w0+w1 not strictly positive: min={float(a.min().item())}"
            )
        u24_rec = w[..., :S20_RAW_24_DIM] / a.unsqueeze(-1)
        return u24_rec, a, w


def decode_recovered_u24_to_state(
    u24_rec: torch.Tensor,
    *,
    mode: str = "full",
) -> QuantizedOperatorState:
    """Re-quantize blind-anchor-recovered `[10, 24]` coordinates back to `QuantizedOperatorState`."""
    arr = u24_rec.detach().cpu().to(dtype=torch.float32)
    if tuple(arr.shape) != (S20_NUM_OP_ROWS, S20_RAW_24_DIM):
        raise ValueError(f"Expected shape ({S20_NUM_OP_ROWS}, {S20_RAW_24_DIM}), got {tuple(arr.shape)}")

    slot_rows: list[tuple[int, int, int, int]] = [(0, -1, 0, 0)] * MAX_SLOTS
    pair_rows: list[tuple[int, int, int, int, int]] = [(0, 0, 0, 0, 0)] * len(PAIR_INDICES)

    for r_idx in range(S20_NUM_OP_ROWS):
        row = arr[r_idx]
        if float(row[0].item()) >= float(row[1].item()):
            s_idx = int(torch.argmax(row[2:6]).item())
            v = 1 if float(row[16].item()) >= 0.5 else 0
            if v == 1:
                sb = int(round(float(row[17].item()) * 64.0))
                p0 = max(0, min(9999, int(round(float(row[18].item()) * 100.0))))
                p1 = max(0, min(9999, int(round(float(row[19].item()) * 100.0))))
                slot_rows[s_idx] = (1, sb, p0, p1)
            else:
                slot_rows[s_idx] = (0, -1, 0, 0)
        else:
            p_idx = int(torch.argmax(row[6:12]).item())
            v = 1 if float(row[16].item()) >= 0.5 else 0
            if v == 1:
                r0 = int(round(float(row[20].item()) * 127.0))
                m0 = int(round(float(row[21].item()) * 127.0))
                r1 = int(round(float(row[22].item()) * 127.0))
                m1 = int(round(float(row[23].item()) * 127.0))
                pair_rows[p_idx] = (1, r0, m0, r1, m1)
            else:
                pair_rows[p_idx] = (0, 0, 0, 0, 0)

    slots_t = tuple(slot_rows)
    pairs_t = tuple(pair_rows)
    n_det = sum(1 for row in slots_t if row[0] == 1)
    return QuantizedOperatorState(
        mode=mode,  # type: ignore[arg-type]
        detection_status="OK",
        num_detected=n_det,
        slot_rows=slots_t,
        pair_rows=pairs_t,
        state_sha256=_hash_state_rows(slots_t, pairs_t),
    )


def _tensor_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


@torch.no_grad()
def audit_s20_bcont_rnd_frontend(
    frontend: S20BContRndFrontend,
    *,
    b1_roots: Sequence[S20B1Root],
    ab_roots: Sequence[S20AbstRoot],
    b2_roots: Sequence[S20B2Root],
    out_dtype: torch.dtype,
    max_roots_per_panel: int = 8,
) -> dict[str, Any]:
    """Comprehensive Section 3.1 BF16/FP32 RND audit:
    - Blind-anchor recovery `a = w0 + w1 > 0` and `max_abs_err <= 0.05` (BF16) / `1e-4` (FP32)
      WITHOUT borrowing original norm.
    - Re-decoded O2 truths from recovered `u24` match original truths 100%.
    - Distinct-truth counterfactual twins have distinct `out_dtype` bytes (`min_cf_max_abs_diff > 0`).
    - `POWER_68`, `NULL_68`, and `TEXT_STRUCT` twins have `max_abs_diff == 0.0` AND identical bytes.
    - Padding columns `24..63` strictly `+0.0`; `NULL_68` retains strictly positive type anchors.
    """
    dev = frontend.Q.device
    min_cf_diff = float("inf")
    cf_bytes_all_differ = True
    max_pow_diff = 0.0
    pow_bytes_all_equal = True
    max_null_diff = 0.0
    null_bytes_all_equal = True
    max_ts_diff = 0.0
    ts_bytes_all_equal = True
    max_pad_abs = 0.0
    min_anchor_a = float("inf")
    max_blind_err = 0.0
    redecode_total = 0
    redecode_matches = 0
    pairs_checked = 0

    def _audit_pair(
        pg_a: Any,
        pg_b: Any,
        queries_a: Sequence[Any],
        queries_b: Sequence[Any],
        aliases: Sequence[str],
    ) -> None:
        nonlocal min_cf_diff, cf_bytes_all_differ
        nonlocal max_pow_diff, pow_bytes_all_equal
        nonlocal max_null_diff, null_bytes_all_equal
        nonlocal max_ts_diff, ts_bytes_all_equal
        nonlocal max_pad_abs, min_anchor_a, max_blind_err
        nonlocal redecode_total, redecode_matches, pairs_checked
        pairs_checked += 1

        st_a = extract_s20_operator_state(pg_a, mode="full")
        st_b = extract_s20_operator_state(pg_b, mode="full")
        r_a = encode_s20_state_to_307d_rows(st_a).to(device=dev)
        r_b = encode_s20_state_to_307d_rows(st_b).to(device=dev)

        z_a, _ = frontend.encode_rows_24_to_64_unit(r_a)
        z_b, _ = frontend.encode_rows_24_to_64_unit(r_b)
        max_pad_abs = max(
            max_pad_abs,
            float(z_a[:, S20_RAW_24_DIM:].abs().max().item()),
            float(z_b[:, S20_RAW_24_DIM:].abs().max().item()),
        )

        emb_a = frontend.lift_rows(r_a, out_dtype=out_dtype)
        emb_b = frontend.lift_rows(r_b, out_dtype=out_dtype)
        cf_diff = float((emb_a.float() - emb_b.float()).abs().max().item())
        min_cf_diff = min(min_cf_diff, cf_diff)
        if _tensor_bytes(emb_a) == _tensor_bytes(emb_b):
            cf_bytes_all_differ = False

        # Blind-anchor recovery WITHOUT original norm on BOTH pg_a and pg_b
        for emb_x, r_x, q_list in ((emb_a, r_a, queries_a), (emb_b, r_b, queries_b)):
            u24_rec, anchor_v, _ = frontend.blind_anchor_recover_u24(emb_x)
            u24_true = extract_24d_from_307d(r_x)
            min_anchor_a = min(min_anchor_a, float(anchor_v.min().item()))
            max_blind_err = max(max_blind_err, float((u24_rec - u24_true).abs().max().item()))

            # Re-judge dual-oracle O2 truths from BF16-recovered state
            st_rec = decode_recovered_u24_to_state(u24_rec, mode="full")
            for q in q_list:
                redecode_total += 1
                pred_out, _ = oracle_o2_state_solve(
                    st_rec,
                    task_type=q.task_type,
                    expr_spec=q.expr_spec,
                    option_map=q.option_map,
                    aliases_by_slot=aliases,
                )
                if pred_out == q.truth_output:
                    redecode_matches += 1

        # Negative controls: POWER_68, NULL_68, TEXT_STRUCT
        for ctrl_mode in ("power_68", "null_68", "text_struct"):
            cs_a = extract_s20_operator_state(pg_a, mode=ctrl_mode)
            cs_b = extract_s20_operator_state(pg_b, mode=ctrl_mode)
            ce_a = frontend.lift_rows(encode_s20_state_to_307d_rows(cs_a).to(device=dev), out_dtype=out_dtype)
            ce_b = frontend.lift_rows(encode_s20_state_to_307d_rows(cs_b).to(device=dev), out_dtype=out_dtype)
            # Also verify NULL_68 preserves positive type anchors via blind recovery on both sides
            _, a_ctrl_a, _ = frontend.blind_anchor_recover_u24(ce_a)
            _, a_ctrl_b, _ = frontend.blind_anchor_recover_u24(ce_b)
            min_anchor_a = min(min_anchor_a, float(a_ctrl_a.min().item()), float(a_ctrl_b.min().item()))
            cdiff = float((ce_a.float() - ce_b.float()).abs().max().item())
            beq = _tensor_bytes(ce_a) == _tensor_bytes(ce_b)
            if ctrl_mode == "power_68":
                max_pow_diff = max(max_pow_diff, cdiff)
                pow_bytes_all_equal = pow_bytes_all_equal and beq
            elif ctrl_mode == "null_68":
                max_null_diff = max(max_null_diff, cdiff)
                null_bytes_all_equal = null_bytes_all_equal and beq
            else:
                max_ts_diff = max(max_ts_diff, cdiff)
                ts_bytes_all_equal = ts_bytes_all_equal and beq

    for r in b1_roots[:max_roots_per_panel]:
        _audit_pair(
            r.pages_by_tag["base"],
            r.pages_by_tag["flip_leaf1"],
            r.queries_by_page["base"],
            r.queries_by_page["flip_leaf1"],
            r.aliases,
        )
        _audit_pair(
            r.pages_by_tag["base"],
            r.pages_by_tag["flip_leaf2"],
            r.queries_by_page["base"],
            r.queries_by_page["flip_leaf2"],
            r.aliases,
        )
    for r in ab_roots[:max_roots_per_panel]:
        _audit_pair(
            r.pages_by_tag["k0"],
            r.pages_by_tag["k1_pos"],
            r.queries_by_page["k0"],
            r.queries_by_page["k1_pos"],
            r.aliases,
        )
        _audit_pair(
            r.pages_by_tag["k1_pos"],
            r.pages_by_tag["k3_neg"],
            r.queries_by_page["k1_pos"],
            r.queries_by_page["k3_neg"],
            r.aliases,
        )
    for r in b2_roots[:max_roots_per_panel]:
        _audit_pair(
            r.pages_by_tag["CLEAN"],
            r.pages_by_tag["S0"],
            r.queries_by_page["CLEAN"],
            r.queries_by_page["S0"],
            r.aliases,
        )

    if pairs_checked == 0:
        raise ValueError("audit_s20_bcont_rnd_frontend requires at least one root")

    inv_tol = 0.05 if out_dtype == torch.bfloat16 else 1e-4
    passed = (
        min_cf_diff > 0.0
        and cf_bytes_all_differ
        and max_pow_diff == 0.0
        and pow_bytes_all_equal
        and max_null_diff == 0.0
        and null_bytes_all_equal
        and max_ts_diff == 0.0
        and ts_bytes_all_equal
        and max_pad_abs == 0.0
        and min_anchor_a > 0.0
        and max_blind_err <= inv_tol
        and redecode_total > 0
        and redecode_matches == redecode_total
    )
    return {
        "proj_variant": "rnd",
        "embed_c": frontend.embed_c,
        "dtype": str(out_dtype),
        "pairs_checked": pairs_checked,
        "min_counterfactual_max_abs_diff": min_cf_diff,
        "counterfactual_bytes_all_differ": cf_bytes_all_differ,
        "power_68_max_abs_diff": max_pow_diff,
        "power_68_bytes_all_equal": pow_bytes_all_equal,
        "null_68_max_abs_diff": max_null_diff,
        "null_68_bytes_all_equal": null_bytes_all_equal,
        "text_struct_max_abs_diff": max_ts_diff,
        "text_struct_bytes_all_equal": ts_bytes_all_equal,
        "padding_cols_24_63_max_abs": max_pad_abs,
        "blind_anchor_min_a": min_anchor_a,
        "blind_anchor_u24_recovery_max_err": max_blind_err,
        "inv_tol": inv_tol,
        "redecode_oracle_matches": redecode_matches,
        "redecode_oracle_total": redecode_total,
        "trainable_params": sum(int(p.numel()) for p in frontend.parameters() if p.requires_grad),
        "passed": bool(passed),
    }


__all__ = [
    "S20BContRndFrontend",
    "audit_s20_bcont_rnd_frontend",
    "build_rnd_q_matrix",
    "compute_frozen_embed_rms_fp64",
    "decode_recovered_u24_to_state",
]
