"""Stage 22B Deliverable 3A: Runtime-Isolated Prompt-Blind 1B-T Physical Frontend & Token Certifier.

Implements Astra 6.3 Max Audit Section 6 (`1B-T` Prompt-Blind EM-Pairformer Interface):
- `PromptBlindPhysicalFrontend1BT`: accepts ONLY `(measured_iq, permitted_metadata)` with
  fail-closed rejection of any query, edge, delta, option, alias, label, or generator-truth field.
- Seals `table_sha256` BEFORE any late query object is constructed or attached; supports
  programmatic invariance verification `F_phys(X, q1) == F_phys(X, q2) == F_phys(X)`.
- Maps ALL 5 locked frontends into the EXACT SAME canonical `352`-token Stage 20/22A `B-Struct`
  table schema (`render_s20_struct_table`), preserving independent `h0`/`h1` half-windows,
  validity bits, and non-closed anomaly fidelity so `ABST` and `JUMP` are NEVER erased:
    1. `T_EM2`     (pre-declared primary 1B frontend: Stage 20C `F/MF/EM2`)
    2. `T_B0_PHYS` (baseline Stage 17/20 `B0_phys`)
    3. `T_SINGER`  (matched Stage 20C `F/MF/SINGER` physics baseline)
    4. `T_EDGE`    (matched Stage 20C `F/MF/EDGE` physics baseline)
    5. `T_ORACLE`  (strictly diagnostic-only non-deployable reference; explicit opt-in required)
- Supports `full`, `power_68`, `null_68`, and `text_struct` modes with verified exact C4
  power twin byte-identity under `power_68` and input-independence under `null_68`.
"""
from __future__ import annotations

import os

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

from dataclasses import dataclass, field
import hashlib
from typing import Any, Literal, Mapping, Sequence

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    HALF_BURST_LEN,
    HOP_LEN,
    MAX_SLOTS,
    PAGE_LEN,
    PAIR_INDICES_4,
    adc_i16_to_c64,
    canonical_power_f64,
    canonicalize_complex128,
    canonicalize_complex64,
    make_power0_page,
)
from research.stage20_pairformer_cpu.operators_s20c import (
    EPS,
    GraphArmResult,
    LocalizationResult,
    _compute_pair_cross_and_dens,
    _z4_digit_from_complex,
    localize_full_page,
    run_derotator,
    run_graph_arm,
    run_oracle_exact_timing_cfo,
)
from research.stage20_rcg_rnd.data_s20 import (
    DEFAULT_ENERGY_THRESHOLD,
    PAIR_INDICES,
    QuantizedOperatorState,
    S20QuerySpec,
    _hash_state_rows,
    _quant_power,
    _quant_unit,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    oracle_o2_state_solve,
    render_s20_struct_table,
    verify_lossless_24_to_307,
)

from . import ALL_FRONTENDS, DEPLOYABLE_FRONTENDS, PRIMARY_FRONTEND, STAGE22_1B_TABLE_TOKEN_LEN

FrontendName = Literal["T_EM2", "T_B0_PHYS", "T_SINGER", "T_EDGE", "T_ORACLE"]
ControlMode = Literal["full", "power_68", "null_68", "text_struct"]

# Explicitly forbidden query / truth / prompt field names (fail-closed runtime guard)
FORBIDDEN_QUERY_KEYS: frozenset[str] = frozenset(
    {
        "question",
        "query",
        "queries",
        "query_id",
        "queried_edges",
        "edge1",
        "edge2",
        "e1",
        "e2",
        "d",
        "delta",
        "deltas",
        "options",
        "option_map",
        "opt_residues",
        "opts_line",
        "labels",
        "label",
        "truth",
        "truth_output",
        "truth_letter",
        "truth_fields",
        "truth_a",
        "truth_b",
        "truth_s",
        "truth_r",
        "aliases",
        "alias_to_slot",
        "user_suffix",
        "suffix",
        "prompt",
        "expr",
        "expr_spec",
        "phases_z4",
        "base_phases_z4",
        "pi",
        "jump_tags",
    }
)

PERMITTED_METADATA_KEYS: frozenset[str] = frozenset(
    {
        "frontend_name",
        "mode",
        "window_len",
        "hop_len",
        "energy_threshold",
        "max_slots",
        "allow_diagnostic_oracle",
        "oracle_diagnostics",
    }
)


class PromptBlindIsolationError(RuntimeError):
    """Raised whenever forbidden query, label, or generator-truth data enters the physical frontend."""


class NonDeployableOracleError(RuntimeError):
    """Raised when diagnostic-only T_ORACLE is invoked without explicit diagnostic authorization."""


@dataclass(frozen=True)
class OracleDiagnosticMetadata:
    """Strictly non-deployable ground-truth timing/CFO metadata for T_ORACLE diagnostic reference ONLY."""

    starts: tuple[int, ...]
    omegas: tuple[float, ...]

    def __post_init__(self) -> None:
        if len(self.starts) != len(self.omegas) or not (1 <= len(self.starts) <= MAX_SLOTS):
            raise ValueError(
                f"OracleDiagnosticMetadata requires matching starts/omegas of length 1..{MAX_SLOTS}"
            )


@dataclass(frozen=True)
class PermittedPhysicalMetadata:
    """Strictly whitelisted capture-side metadata accepted by PromptBlindPhysicalFrontend1BT.

    Contains ZERO query, edge, delta, option, alias, label, or phase-truth fields.
    """

    frontend_name: FrontendName = PRIMARY_FRONTEND  # type: ignore[assignment]
    mode: ControlMode = "full"
    window_len: int = BURST_LEN
    hop_len: int = HOP_LEN
    energy_threshold: float = DEFAULT_ENERGY_THRESHOLD
    max_slots: int = MAX_SLOTS
    allow_diagnostic_oracle: bool = False
    oracle_diagnostics: OracleDiagnosticMetadata | None = None

    def __post_init__(self) -> None:
        if self.frontend_name not in ALL_FRONTENDS:
            raise ValueError(f"Unknown frontend_name={self.frontend_name!r}; expected one of {ALL_FRONTENDS}")
        if self.mode not in ("full", "power_68", "null_68", "text_struct"):
            raise ValueError(f"Unknown mode={self.mode!r}")
        if self.frontend_name == "T_ORACLE":
            if not self.allow_diagnostic_oracle:
                raise NonDeployableOracleError(
                    "T_ORACLE is strictly diagnostic-only and NEVER deployable; set allow_diagnostic_oracle=True explicitly."
                )
            if self.mode != "null_68" and self.oracle_diagnostics is None:
                raise NonDeployableOracleError(
                    "T_ORACLE requires explicit OracleDiagnosticMetadata(starts, omegas) for non-null modes."
                )
        else:
            if self.oracle_diagnostics is not None:
                raise PromptBlindIsolationError(
                    f"Deployable frontend {self.frontend_name!r} MUST NOT receive oracle_diagnostics!"
                )

    @classmethod
    def from_mapping(cls, raw: Mapping[str, Any]) -> PermittedPhysicalMetadata:
        """Fail-closed constructor from a mapping, rejecting any forbidden or unknown keys."""
        if not isinstance(raw, Mapping):
            raise PromptBlindIsolationError(f"Expected Mapping, got {type(raw).__name__}")
        keys = set(str(k) for k in raw.keys())
        bad_forbidden = sorted(keys & FORBIDDEN_QUERY_KEYS)
        if bad_forbidden:
            raise PromptBlindIsolationError(
                f"Forbidden query/truth keys passed to prompt-blind frontend: {bad_forbidden}"
            )
        unknown = sorted(keys - PERMITTED_METADATA_KEYS)
        if unknown:
            raise PromptBlindIsolationError(
                f"Unwhitelisted metadata keys rejected by prompt-blind frontend: {unknown}"
            )
        return cls(**dict(raw))


@dataclass(frozen=True)
class SealedFrontendTable1BT:
    """Cryptographically sealed 352-token canonical B-Struct table produced strictly BEFORE any late query."""

    frontend_name: FrontendName
    mode: ControlMode
    is_deployable: bool
    state: QuantizedOperatorState
    table_text: str
    table_sha256: str
    state_sha256: str
    input_iq_sha256: str
    sealed_before_query: bool = True
    seal_sequence_id: int = 0
    diagnostics: dict[str, Any] = field(default_factory=dict)

    def verify_seal(self) -> bool:
        expected = hashlib.sha256(self.table_text.encode("utf-8")).hexdigest()
        return expected == self.table_sha256 and self.state.state_sha256 == self.state_sha256


@dataclass(frozen=True)
class SealedQueryEnvelope1BT:
    """Late-query attachment envelope wrapping an ALREADY-sealed physical table."""

    sealed_table: SealedFrontendTable1BT
    late_query_suffix: str
    envelope_sha256: str


# =============================================================================
# 1. Waveform Canonicalization & QuantizedOperatorState Builders
# =============================================================================


def _normalize_iq_input(measured_iq: np.ndarray | torch.Tensor) -> tuple[np.ndarray, np.ndarray, np.ndarray | None]:
    """Convert raw ADC int16[T, 2] or complex64/128[T] into canonical (c64, c128, optional_i16)."""
    if isinstance(measured_iq, torch.Tensor):
        arr = measured_iq.detach().cpu().numpy()
    else:
        arr = np.asarray(measured_iq)

    if arr.dtype == np.int16 and arr.ndim == 2 and arr.shape == (PAGE_LEN, 2):
        c64 = adc_i16_to_c64(arr)
        c128 = canonicalize_complex128(c64.astype(np.complex128))
        return c64, c128, arr

    if arr.ndim == 1 and arr.shape[0] == PAGE_LEN and np.iscomplexobj(arr):
        c64 = canonicalize_complex64(arr.astype(np.complex64))
        c128 = canonicalize_complex128(arr.astype(np.complex128))
        return c64, c128, None

    raise ValueError(
        f"Expected measured_iq of shape ({PAGE_LEN}, 2) int16 or ({PAGE_LEN},) complex, "
        f"got shape={arr.shape}, dtype={arr.dtype}"
    )


def _null_operator_state() -> QuantizedOperatorState:
    slots = tuple((0, -1, 0, 0) for _ in range(MAX_SLOTS))
    pairs = tuple((0, 0, 0, 0, 0) for _ in PAIR_INDICES)
    return QuantizedOperatorState(
        mode="null_68",
        detection_status="OK",
        num_detected=0,
        slot_rows=slots,
        pair_rows=pairs,
        state_sha256=_hash_state_rows(slots, pairs),
    )


def _slot_rows_from_loc_and_power(
    loc: LocalizationResult,
    page_c64: np.ndarray,
    *,
    zero_powers: bool = False,
) -> tuple[tuple[tuple[int, int, int, int], ...], int]:
    """Build canonical 4 slot rows `(valid, start_blk, p0_q, p1_q)` from localization + pointwise power."""
    pwr = canonical_power_f64(page_c64)
    rows: list[tuple[int, int, int, int]] = []
    n_det = 0
    for s_idx in range(MAX_SLOTS):
        if bool(loc.slot_valid[0, s_idx]):
            st_blk = int(loc.slot_centers[0, s_idx])
            off = int(loc.slot_sample_starts[0, s_idx])
            if st_blk < 0 and off >= 0:
                st_blk = off // HOP_LEN
            if st_blk < 0 or off < 0 or off + BURST_LEN > PAGE_LEN:
                rows.append((0, -1, 0, 0))
                continue
            n_det += 1
            if zero_powers:
                rows.append((1, st_blk, 0, 0))
            else:
                p0 = float(np.mean(pwr[off : off + HALF_BURST_LEN], dtype=np.float64))
                p1 = float(np.mean(pwr[off + HALF_BURST_LEN : off + BURST_LEN], dtype=np.float64))
                rows.append((1, st_blk, _quant_power(p0), _quant_power(p1)))
        else:
            rows.append((0, -1, 0, 0))
    return tuple(rows), n_det


def _pair_rows_from_graph_arm(
    arm: GraphArmResult,
    slot_rows: Sequence[tuple[int, int, int, int]],
) -> tuple[tuple[int, int, int, int, int], ...]:
    """Map independent h0/h1 arm readout matrices into 6 canonical pair rows WITHOUT forced closure."""
    assert arm.R_h0 is not None and arm.R_h1 is not None
    assert arm.R_valid_h0 is not None and arm.R_valid_h1 is not None
    r0_np = arm.R_h0[0].detach().cpu().numpy()
    r1_np = arm.R_h1[0].detach().cpu().numpy()
    v0_np = arm.R_valid_h0[0].detach().cpu().numpy()
    v1_np = arm.R_valid_h1[0].detach().cpu().numpy()

    pair_rows: list[tuple[int, int, int, int, int]] = []
    for i, j in PAIR_INDICES_4:
        ends_ok = slot_rows[i][0] == 1 and slot_rows[j][0] == 1
        if ends_ok and bool(v0_np[i, j]) and bool(v1_np[i, j]):
            z0 = complex(r0_np[i, j])
            z1 = complex(r1_np[i, j])
            pair_rows.append(
                (
                    1,
                    _quant_unit(z0.real),
                    _quant_unit(z0.imag),
                    _quant_unit(z1.real),
                    _quant_unit(z1.imag),
                )
            )
        else:
            # Honest invalid/abstain row (preserves decoy/missing/non-closed abstention fidelity)
            pair_rows.append((0, 0, 0, 0, 0))
    return tuple(pair_rows)


def _assemble_canonical_state(
    *,
    mode: ControlMode,
    detection_status: str,
    slot_rows: tuple[tuple[int, int, int, int], ...],
    pair_rows: tuple[tuple[int, int, int, int, int], ...],
) -> QuantizedOperatorState:
    n_det = sum(1 for r in slot_rows if r[0] == 1)
    raw_st = QuantizedOperatorState(
        mode=mode,  # type: ignore[arg-type]
        detection_status=detection_status,  # type: ignore[arg-type]
        num_detected=n_det,
        slot_rows=slot_rows,
        pair_rows=pair_rows,
        state_sha256=_hash_state_rows(slot_rows, pair_rows),
    )
    canon_st, _, _ = canonicalize_state_and_aliases(raw_st)
    verify_lossless_24_to_307(canon_st)
    return canon_st


# =============================================================================
# 2. Runtime-Isolated Prompt-Blind 1B-T Physical Frontend
# =============================================================================


class PromptBlindPhysicalFrontend1BT:
    """Runtime-isolated physical frontend sealing 352-token canonical B-Struct tables BEFORE late queries.

    Guarantees:
    - `extract_and_seal(measured_iq, permitted_metadata)` rejects ANY query/label/truth argument.
    - `table_sha256` is sealed strictly prior to late-query creation.
    - All 5 frontends (`T_EM2`, `T_B0_PHYS`, `T_SINGER`, `T_EDGE`, diagnostic-only `T_ORACLE`)
      emit canonical `QuantizedOperatorState` objects rendering to the exact `352`-token
      Stage 20/22A `B-Struct` schema while preserving independent `h0`/`h1` and anomaly fidelity.
    """

    def __init__(self) -> None:
        self._seal_counter: int = 0

    def extract_and_seal(
        self,
        measured_iq: np.ndarray | torch.Tensor,
        permitted_metadata: PermittedPhysicalMetadata | Mapping[str, Any],
    ) -> SealedFrontendTable1BT:
        """Extract canonical physical state & seal `table_sha256` from `(measured_iq, permitted_metadata)` ONLY."""
        if isinstance(permitted_metadata, Mapping):
            meta = PermittedPhysicalMetadata.from_mapping(permitted_metadata)
        elif isinstance(permitted_metadata, PermittedPhysicalMetadata):
            meta = permitted_metadata
        else:
            raise PromptBlindIsolationError(
                f"permitted_metadata must be PermittedPhysicalMetadata or whitelisted Mapping, "
                f"got {type(permitted_metadata).__name__}"
            )

        c64, c128, maybe_i16 = _normalize_iq_input(measured_iq)
        iq_sha = hashlib.sha256(c64.tobytes()).hexdigest()
        fname = meta.frontend_name
        mode = meta.mode
        is_deployable = fname in DEPLOYABLE_FRONTENDS

        diag: dict[str, Any] = {
            "frontend_name": fname,
            "mode": mode,
            "is_deployable": is_deployable,
            "preserves_independent_h0_h1": True,
            "forces_rank1_graph_closure": bool(fname == "T_SINGER"),
        }

        if mode == "null_68":
            state = _null_operator_state()
            diag["derotator"] = "NONE_NULL"
            diag["graph_arm"] = "NONE_NULL"
        elif fname == "T_B0_PHYS":
            state = extract_s20_operator_state(
                c64,
                mode=mode,
                energy_threshold=meta.energy_threshold,
            )
            state, _, _ = canonicalize_state_and_aliases(state)
            verify_lossless_24_to_307(state)
            diag["derotator"] = "RAW_B0_HARD_ENERGY"
            diag["graph_arm"] = "EDGE_B0"
            diag["detection_status"] = state.detection_status
        elif fname in ("T_EM2", "T_SINGER", "T_EDGE"):
            arm_name: Literal["EM2", "SINGER", "EDGE"] = (
                "EM2" if fname == "T_EM2" else ("SINGER" if fname == "T_SINGER" else "EDGE")
            )
            if mode in ("power_68", "text_struct"):
                # Strictly depends ONLY on canonical pointwise power P = |I+jQ|^2!
                p0_wave = make_power0_page(c64)
                loc = localize_full_page(p0_wave, window_len=meta.window_len, hop_len=meta.hop_len, eps=EPS)
                slot_rows, n_det = _slot_rows_from_loc_and_power(loc, c64, zero_powers=(mode == "text_struct"))
                pair_rows = tuple(
                    (1 if (slot_rows[i][0] == 1 and slot_rows[j][0] == 1) else 0, 0, 0, 0, 0)
                    for i, j in PAIR_INDICES_4
                )
                status = "OK" if n_det > 0 else "MISSING_OR_OVERFLOW"
                state = _assemble_canonical_state(
                    mode=mode,
                    detection_status=status,
                    slot_rows=slot_rows,
                    pair_rows=pair_rows,
                )
                diag["derotator"] = "POWER0_ONLY"
                diag["graph_arm"] = f"{arm_name}_ZEROED"
            else:
                loc = localize_full_page(c128, window_len=meta.window_len, hop_len=meta.hop_len, eps=EPS)
                derot_mf = run_derotator("MF", loc.pooled, loc.slot_valid, eps=EPS)
                arm_res = run_graph_arm(
                    arm_name,
                    derot_mf,
                    window_len=meta.window_len,
                    eps=EPS,
                    compute_full_and_C=False,
                )
                slot_rows, n_det = _slot_rows_from_loc_and_power(loc, c64, zero_powers=False)
                pair_rows = _pair_rows_from_graph_arm(arm_res, slot_rows)
                status = "OK" if n_det > 0 else "MISSING_OR_OVERFLOW"
                state = _assemble_canonical_state(
                    mode="full",
                    detection_status=status,
                    slot_rows=slot_rows,
                    pair_rows=pair_rows,
                )
                diag["derotator"] = "MF"
                diag["graph_arm"] = arm_name
                diag["support_valid_edges"] = int(derot_mf.support_M.sum().item()) // 2
                diag["detected_starts"] = [int(r[1]) for r in state.slot_rows if r[0] == 1]
        elif fname == "T_ORACLE":
            assert meta.oracle_diagnostics is not None
            starts = meta.oracle_diagnostics.starts
            omegas = meta.oracle_diagnostics.omegas
            pwr = canonical_power_f64(c64)
            s_rows_l: list[tuple[int, int, int, int]] = []
            for s_idx in range(MAX_SLOTS):
                if s_idx < len(starts):
                    sb = int(starts[s_idx])
                    off = sb * HOP_LEN
                    if mode == "text_struct":
                        s_rows_l.append((1, sb, 0, 0))
                    else:
                        p0 = float(np.mean(pwr[off : off + HALF_BURST_LEN], dtype=np.float64))
                        p1 = float(np.mean(pwr[off + HALF_BURST_LEN : off + BURST_LEN], dtype=np.float64))
                        s_rows_l.append((1, sb, _quant_power(p0), _quant_power(p1)))
                else:
                    s_rows_l.append((0, -1, 0, 0))
            slot_rows = tuple(s_rows_l)
            if mode in ("power_68", "text_struct"):
                pair_rows = tuple(
                    (1 if (slot_rows[i][0] == 1 and slot_rows[j][0] == 1) else 0, 0, 0, 0, 0)
                    for i, j in PAIR_INDICES_4
                )
            else:
                if maybe_i16 is not None:
                    or_arm = run_oracle_exact_timing_cfo(maybe_i16, starts, omegas, eps=EPS)
                else:
                    # Direct FP64 known-window exact-CFO derotation on complex128 input
                    from research.stage20_pairformer_cpu.operators_s20c import (
                        _build_derotation_from_nu,
                        slice_known_windows,
                        wrap_neg_pi_to_pi_np,
                    )

                    loc_k = slice_known_windows(c128, starts, window_len=meta.window_len, hop_len=meta.hop_len)
                    c_pairs, d0, d1, df = _compute_pair_cross_and_dens(loc_k.pooled)
                    nu_p = torch.zeros((1, 6), dtype=torch.float64)
                    ok_p = torch.zeros((1, 6), dtype=torch.bool)
                    for p_idx, (i, j) in enumerate(PAIR_INDICES_4):
                        if i < len(starts) and j < len(starts):
                            ok_p[0, p_idx] = True
                            nu_p[0, p_idx] = float(wrap_neg_pi_to_pi_np(float(omegas[j]) - float(omegas[i])))
                    dr_o = _build_derotation_from_nu(
                        "RAW", c_pairs, nu_p, ok_p, d0, d1, df, loc_k.slot_valid, eps=EPS, apply_derot=True
                    )
                    or_arm = run_graph_arm("EDGE", dr_o, window_len=meta.window_len, eps=EPS, compute_full_and_C=False)
                pair_rows = _pair_rows_from_graph_arm(or_arm, slot_rows)
            state = _assemble_canonical_state(
                mode=mode,
                detection_status="KNOWN_WINDOW_CEILING",
                slot_rows=slot_rows,
                pair_rows=pair_rows,
            )
            diag["derotator"] = "ORACLE_EXACT_TIMING_CFO_DIAGNOSTIC_ONLY"
            diag["graph_arm"] = "ORACLE_EDGE"
        else:
            raise ValueError(f"Unsupported frontend_name={fname!r}")

        table_text = render_s20_struct_table(state)
        table_sha256 = hashlib.sha256(table_text.encode("utf-8")).hexdigest()
        self._seal_counter += 1
        return SealedFrontendTable1BT(
            frontend_name=fname,
            mode=mode,
            is_deployable=is_deployable,
            state=state,
            table_text=table_text,
            table_sha256=table_sha256,
            state_sha256=state.state_sha256,
            input_iq_sha256=iq_sha,
            sealed_before_query=True,
            seal_sequence_id=self._seal_counter,
            diagnostics=diag,
        )


def attach_late_query(
    sealed_table: SealedFrontendTable1BT,
    late_query_suffix: str,
) -> SealedQueryEnvelope1BT:
    """Attach a late query ONLY AFTER verifying the physical table cryptographic seal."""
    if not sealed_table.sealed_before_query or not sealed_table.verify_seal():
        raise PromptBlindIsolationError("Refusing to attach late query to unsealed or tampered table")
    env_hash = hashlib.sha256(
        (sealed_table.table_sha256 + "|" + late_query_suffix).encode("utf-8")
    ).hexdigest()
    return SealedQueryEnvelope1BT(
        sealed_table=sealed_table,
        late_query_suffix=str(late_query_suffix),
        envelope_sha256=env_hash,
    )


def assert_prompt_blind_invariance(
    frontend: PromptBlindPhysicalFrontend1BT,
    measured_iq: np.ndarray | torch.Tensor,
    permitted_metadata: PermittedPhysicalMetadata,
    *,
    query_suffix_1: str,
    query_suffix_2: str,
    tokenizer: Any | None = None,
) -> dict[str, Any]:
    """Programmatically certify F_phys(X, q1) == F_phys(X, q2) == F_phys(X) AND forbidden-key rejection."""
    assert query_suffix_1 != query_suffix_2, "Invariance check requires two distinct late queries q1 != q2"

    # 1. Seal strictly before any query exists: F_phys(X)
    s0 = frontend.extract_and_seal(measured_iq, permitted_metadata)
    # 2. Extract independently in the presence of late query q1 and q2 (never passed to frontend!)
    s1 = frontend.extract_and_seal(measured_iq, permitted_metadata)
    env1 = attach_late_query(s1, query_suffix_1)
    s2 = frontend.extract_and_seal(measured_iq, permitted_metadata)
    env2 = attach_late_query(s2, query_suffix_2)

    if not (s0.table_sha256 == s1.table_sha256 == s2.table_sha256):
        raise PromptBlindIsolationError("Prompt-blind table_sha256 invariance violated!")
    if not (s0.table_text == s1.table_text == s2.table_text):
        raise PromptBlindIsolationError("Prompt-blind table_text invariance violated!")
    if not (s0.state_sha256 == s1.state_sha256 == s2.state_sha256):
        raise PromptBlindIsolationError("Prompt-blind state_sha256 invariance violated!")
    if env1.envelope_sha256 == env2.envelope_sha256:
        raise PromptBlindIsolationError("Distinct late queries collapsed to identical envelope hash")

    # 3. Verify fail-closed rejection when forbidden query keys are injected
    forbidden_rejected = False
    try:
        frontend.extract_and_seal(
            measured_iq,
            {
                "frontend_name": permitted_metadata.frontend_name,
                "mode": permitted_metadata.mode,
                "question": query_suffix_1,
            },
        )
    except PromptBlindIsolationError:
        forbidden_rejected = True
    if not forbidden_rejected:
        raise PromptBlindIsolationError("Frontend failed to reject forbidden 'question' metadata key")

    token_len_checked: int | None = None
    if tokenizer is not None:
        from research.stage20_rcg_rnd.lora_cache_s20 import render_s20_chat_segments

        _, sig1, _ = render_s20_chat_segments(tokenizer, user_suffix=query_suffix_1, signal_text=s1.table_text)
        _, sig2, _ = render_s20_chat_segments(tokenizer, user_suffix=query_suffix_2, signal_text=s2.table_text)
        assert sig1 is not None and sig2 is not None
        if sig1 != sig2:
            raise PromptBlindIsolationError("Tokenized signal segment changed across late queries q1 vs q2!")
        token_len_checked = len(sig1)

    return {
        "frontend_name": permitted_metadata.frontend_name,
        "table_sha256": s0.table_sha256,
        "state_sha256": s0.state_sha256,
        "hash_invariant_across_q1_q2_qnone": True,
        "forbidden_key_rejected": forbidden_rejected,
        "signal_token_len": token_len_checked,
        "passed": True,
    }


def extract_all_five_frontends_shared_pass(
    measured_iq: np.ndarray | torch.Tensor,
    *,
    oracle_starts: Sequence[int],
    oracle_omegas: Sequence[float],
    mode: ControlMode = "full",
) -> dict[FrontendName, SealedFrontendTable1BT]:
    """Compute all 5 sealed frontends for one page, sharing the single F+MF pass across EM2/SINGER/EDGE.

    Bit-for-bit identical to calling `PromptBlindPhysicalFrontend1BT().extract_and_seal(...)`
    separately for each frontend (verified by unit tests).
    """
    fe = PromptBlindPhysicalFrontend1BT()
    if mode != "full":
        out: dict[FrontendName, SealedFrontendTable1BT] = {}
        for fn in ALL_FRONTENDS:
            meta = PermittedPhysicalMetadata(
                frontend_name=fn,  # type: ignore[arg-type]
                mode=mode,
                allow_diagnostic_oracle=(fn == "T_ORACLE"),
                oracle_diagnostics=(
                    OracleDiagnosticMetadata(
                        starts=tuple(int(s) for s in oracle_starts),
                        omegas=tuple(float(w) for w in oracle_omegas),
                    )
                    if (fn == "T_ORACLE" and mode != "null_68")
                    else None
                ),
            )
            out[fn] = fe.extract_and_seal(measured_iq, meta)  # type: ignore[index]
        return out

    c64, c128, _ = _normalize_iq_input(measured_iq)
    iq_sha = hashlib.sha256(c64.tobytes()).hexdigest()

    # 1. Shared full-page F localization + MF derotation ONCE for T_EM2, T_SINGER, T_EDGE
    loc = localize_full_page(c128, window_len=BURST_LEN, hop_len=HOP_LEN, eps=EPS)
    derot_mf = run_derotator("MF", loc.pooled, loc.slot_valid, eps=EPS)
    slot_rows_f, n_det_f = _slot_rows_from_loc_and_power(loc, c64, zero_powers=False)
    status_f = "OK" if n_det_f > 0 else "MISSING_OR_OVERFLOW"
    supp_edges = int(derot_mf.support_M.sum().item()) // 2

    out_map: dict[FrontendName, SealedFrontendTable1BT] = {}
    for fn, arm_name in (("T_EM2", "EM2"), ("T_SINGER", "SINGER"), ("T_EDGE", "EDGE")):
        arm_res = run_graph_arm(
            arm_name,  # type: ignore[arg-type]
            derot_mf,
            window_len=BURST_LEN,
            eps=EPS,
            compute_full_and_C=False,
        )
        pair_rows = _pair_rows_from_graph_arm(arm_res, slot_rows_f)
        state = _assemble_canonical_state(
            mode="full",
            detection_status=status_f,
            slot_rows=slot_rows_f,
            pair_rows=pair_rows,
        )
        tbl = render_s20_struct_table(state)
        t_sha = hashlib.sha256(tbl.encode("utf-8")).hexdigest()
        out_map[fn] = SealedFrontendTable1BT(  # type: ignore[index]
            frontend_name=fn,  # type: ignore[arg-type]
            mode="full",
            is_deployable=True,
            state=state,
            table_text=tbl,
            table_sha256=t_sha,
            state_sha256=state.state_sha256,
            input_iq_sha256=iq_sha,
            sealed_before_query=True,
            seal_sequence_id=0,
            diagnostics={
                "frontend_name": fn,
                "mode": "full",
                "is_deployable": True,
                "preserves_independent_h0_h1": True,
                "forces_rank1_graph_closure": bool(fn == "T_SINGER"),
                "derotator": "MF",
                "graph_arm": arm_name,
                "support_valid_edges": supp_edges,
                "detected_starts": [int(r[1]) for r in state.slot_rows if r[0] == 1],
            },
        )

    # 2. T_B0_PHYS and diagnostic T_ORACLE
    out_map["T_B0_PHYS"] = fe.extract_and_seal(
        measured_iq,
        PermittedPhysicalMetadata(frontend_name="T_B0_PHYS", mode="full"),
    )
    out_map["T_ORACLE"] = fe.extract_and_seal(
        measured_iq,
        PermittedPhysicalMetadata(
            frontend_name="T_ORACLE",
            mode="full",
            allow_diagnostic_oracle=True,
            oracle_diagnostics=OracleDiagnosticMetadata(
                starts=tuple(int(s) for s in oracle_starts),
                omegas=tuple(float(w) for w in oracle_omegas),
            ),
        ),
    )
    return out_map


# =============================================================================
# 3. Discrete Semantic State, Exact Token-Equivalence & Rule-Host Helpers
# =============================================================================


def extract_discrete_physical_state(state: QuantizedOperatorState) -> dict[str, Any]:
    """Extract canonical discrete physical state (masks, starts, Z4 axes, SIGN/AXIS, JUMP star)."""
    slot_valid = tuple(int(r[0]) for r in state.slot_rows)
    slot_starts = tuple(int(r[1]) for r in state.slot_rows)
    pair_valid = tuple(int(r[0]) for r in state.pair_rows)

    z4_h0: list[int | None] = []
    z4_h1: list[int | None] = []
    sign_h01: list[str] = []
    axis_h01: list[str] = []
    neg_deg = [0, 0, 0, 0]
    all6_valid_and_nonzero_dot = True

    for (i, j), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, state.pair_rows):
        if not v:
            z4_h0.append(None)
            z4_h1.append(None)
            sign_h01.append("ABSTAIN")
            axis_h01.append("ABSTAIN")
            all6_valid_and_nonzero_dot = False
            continue

        z4_h0.append(_z4_digit_from_complex(complex(r0, m0)))
        z4_h1.append(_z4_digit_from_complex(complex(r1, m1)))

        im_s = int(m0) + int(m1)
        re_s = int(r0) + int(r1)
        if im_s > 0:
            sign_h01.append("POS")
        elif im_s < 0:
            sign_h01.append("NEG")
        else:
            sign_h01.append("ABSTAIN")

        if abs(im_s) > abs(re_s):
            axis_h01.append("POS" if im_s > 0 else "NEG")
        elif abs(im_s) < abs(re_s) or (re_s != 0):
            axis_h01.append("NON_ORTHO")
        else:
            axis_h01.append("ABSTAIN")

        dot = int(r0) * int(r1) + int(m0) * int(m1)
        if dot == 0:
            all6_valid_and_nonzero_dot = False
        elif dot < 0:
            neg_deg[i] += 1
            neg_deg[j] += 1

    if sum(slot_valid) < 4:
        jump_star = "N_A"
    elif not all6_valid_and_nonzero_dot:
        jump_star = "ABSTAIN"
    elif sum(neg_deg) == 0:
        jump_star = "CLEAN"
    else:
        centers = [idx for idx, d in enumerate(neg_deg) if d == 3]
        if len(centers) == 1 and sorted(neg_deg) == [1, 1, 1, 3]:
            jump_star = f"S{centers[0]}"
        else:
            jump_star = "ABSTAIN"

    return {
        "slot_valid_mask": slot_valid,
        "slot_starts": slot_starts,
        "pair_valid_mask": pair_valid,
        "pair_z4_h0": tuple(z4_h0),
        "pair_z4_h1": tuple(z4_h1),
        "pair_sign_h01": tuple(sign_h01),
        "pair_axis_h01": tuple(axis_h01),
        "jump_star": jump_star,
    }


def compare_sealed_tables(
    cand: SealedFrontendTable1BT,
    ref: SealedFrontendTable1BT,
    *,
    cand_tokens: Sequence[int] | None = None,
    ref_tokens: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Compare candidate sealed table against reference (`T_ORACLE`) at both semantic and exact-token levels.

    `state_exact_match` certifies exact semantic equivalence of the full discrete physical state:
    `(slot_valid_mask, slot_starts, pair_valid_mask, pair_z4_h0, pair_z4_h1, jump_star)`.
    Note: raw `sign(im0 + im1)` is NOT compared on real-axis (`k in {0, 2}`) or pi-jumped
    (`h0 + h1 = 0`) edges where the true imaginary sum is identically zero.
    """
    dc = extract_discrete_physical_state(cand.state)
    dr = extract_discrete_physical_state(ref.state)

    mask_match = (dc["slot_valid_mask"] == dr["slot_valid_mask"]) and (dc["pair_valid_mask"] == dr["pair_valid_mask"])
    pos_starts_match = dc["slot_starts"] == dr["slot_starts"]
    z4_h0_match = mask_match and pos_starts_match and (dc["pair_z4_h0"] == dr["pair_z4_h0"])
    z4_h1_match = mask_match and pos_starts_match and (dc["pair_z4_h1"] == dr["pair_z4_h1"])
    state_match = (
        mask_match
        and pos_starts_match
        and z4_h0_match
        and z4_h1_match
        and dc["jump_star"] == dr["jump_star"]
    )

    text_match = cand.table_sha256 == ref.table_sha256
    if cand_tokens is not None and ref_tokens is not None:
        tok_match = list(cand_tokens) == list(ref_tokens)
        width_352 = (len(cand_tokens) == STAGE22_1B_TABLE_TOKEN_LEN) and (
            len(ref_tokens) == STAGE22_1B_TABLE_TOKEN_LEN
        )
    else:
        tok_match = text_match
        width_352 = True

    if mask_match and pos_starts_match:
        max_linf = 0
        sum_l1 = 0
        n_coords = 0
        for (_, r0c, m0c, r1c, m1c), (vr, r0r, m0r, r1r, m1r) in zip(cand.state.pair_rows, ref.state.pair_rows):
            if vr == 1:
                for a, b in ((r0c, r0r), (m0c, m0r), (r1c, r1r), (m1c, m1r)):
                    d = abs(int(a) - int(b))
                    if d > max_linf:
                        max_linf = d
                    sum_l1 += d
                    n_coords += 1
        mean_l1 = float(sum_l1 / max(1, n_coords))
    else:
        max_linf = 255
        mean_l1 = 255.0

    return {
        "state_exact_match": bool(state_match),
        "z4_h0_axes_exact_match": bool(z4_h0_match),
        "serialized_text_exact_match": bool(text_match),
        "serialized_token_exact_match": bool(tok_match),
        "mask_exact_match": bool(mask_match),
        "slot_start_position_exact_match": bool(pos_starts_match),
        "token_width_exact_352": bool(width_352),
        "max_coord_l_inf_diff": int(max_linf),
        "mean_coord_l1_diff": float(mean_l1),
        "within_1lsb_coord_match": bool(mask_match and pos_starts_match and max_linf <= 1),
        "within_2lsb_coord_match": bool(mask_match and pos_starts_match and max_linf <= 2),
    }


def solve_sealed_table_rule_host(
    state: QuantizedOperatorState,
    query: S20QuerySpec,
    aliases_by_slot: Sequence[str],
) -> tuple[str | None, bool]:
    """Deterministic Stage 20 O2 rule host evaluated strictly on `QuantizedOperatorState` (abstain -> None)."""
    try:
        pred_out, _ = oracle_o2_state_solve(
            state,
            task_type=query.task_type,
            expr_spec=query.expr_spec,
            option_map=query.option_map,
            aliases_by_slot=aliases_by_slot,
        )
        return pred_out, bool(pred_out == query.truth_output)
    except Exception:
        return None, False


__all__ = [
    "ControlMode",
    "FORBIDDEN_QUERY_KEYS",
    "FrontendName",
    "NonDeployableOracleError",
    "OracleDiagnosticMetadata",
    "PERMITTED_METADATA_KEYS",
    "PermittedPhysicalMetadata",
    "PromptBlindIsolationError",
    "PromptBlindPhysicalFrontend1BT",
    "SealedFrontendTable1BT",
    "SealedQueryEnvelope1BT",
    "assert_prompt_blind_invariance",
    "attach_late_query",
    "compare_sealed_tables",
    "extract_all_five_frontends_shared_pass",
    "extract_discrete_physical_state",
    "solve_sealed_table_rule_host",
]
