"""Stage 14B Zero-Leakage Atomic Waveform Suite, 500-Pair Balanced Dev Sets & Evidence Swaps.

Implements all 7 Stage 14B atomic physical families with strict train/dev isolation:
  - Disjoint seed namespaces (141000 vs 241000)
  - Disjoint parent_group_id namespaces verified by verify_zero_group_overlap
  - Disjoint (sample_rate_hz, center_freq_hz) pools & quantized parameter signatures
  - Strict allowlist sanitization (assert_allowlist_clean) on every AcquisitionMetadata
  - 500-pair balanced primary dev sets (250/250 polarity balance, identical metadata & prompt
    per pair, matched within-stratum cyclic derangement evidence swaps, and BF16 power_only
    torch.equal collision admission on c5_relative_phase).
"""
from __future__ import annotations

import json
import math
from dataclasses import dataclass, replace
from typing import Any, Literal, Sequence

import numpy as np
import torch

from .iq_frontend import (
    AcquisitionMetadata,
    MULTIPAGE_HOP_SAMPLES,
    MULTIPAGE_OVERLAP_SAMPLES,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
)
from .public_datasets import assert_allowlist_clean, verify_zero_group_overlap
from .structured_eval import (
    ALL_ATOMIC_FAMILIES,
    AtomicSlotTarget,
    FROZEN_ABSTENTION_REASONS,
    STAGE14B_PRIMARY_FAMILIES,
)

TRAIN_SEED_BASE: int = 141000
DEV_SEED_BASE: int = 241000

TRAIN_FS_POOL: tuple[float, ...] = (48_000.0, 200_000.0, 1_000_000.0, 4_000_000.0, 10_000_000.0)
DEV_FS_POOL: tuple[float, ...] = (64_000.0, 250_000.0, 1_536_000.0, 2_000_000.0, 8_000_000.0)

TRAIN_FC_POOL: tuple[float, ...] = (
    145_500_000.0,
    433_920_000.0,
    868_300_000.0,
    2_412_000_000.0,
    5_745_000_000.0,
)
DEV_FC_POOL: tuple[float, ...] = (
    162_025_000.0,
    401_650_000.0,
    915_000_000.0,
    2_450_123_456.0,
    5_180_000_000.0,
)

DEFAULT_TRAIN_FAMILY_MIX: dict[str, float] = {
    "amplitude_ordering": 0.20,
    "signed_frequency_offset": 0.20,
    "c5_relative_phase": 0.20,
    "timing_onset_offset_duration": 0.12,
    "unit_conversion": 0.10,
    "multisource_description": 0.10,
    "unidentifiable_abstention": 0.08,
}


@dataclass(frozen=True)
class AtomicWaveformExample:
    """Single train or dev waveform example with strictly isolated ground truth."""

    example_id: str
    split: Literal["train", "dev"]
    family: str
    subfamily: str
    parent_group_id: str
    stratum_id: str
    pages: tuple[np.ndarray, ...]
    metadata: tuple[AcquisitionMetadata, ...]
    prompt_text: str
    required_slots: tuple[str, ...]
    targets: tuple[AtomicSlotTarget, ...]
    gold_evidence: tuple[tuple[int, int], ...]
    gold_json: str
    window_total_samples: int
    answerable: bool
    param_signature: tuple[Any, ...]
    donor_example_id: str | None = None
    donor_parent_group_id: str | None = None


@dataclass(frozen=True)
class DevBalancedPair:
    """Opposite-polarity balanced pair sharing identical metadata and prompt text."""

    pair_id: str
    family: str
    stratum_id: str
    member_0: AtomicWaveformExample
    member_1: AtomicWaveformExample
    polarity_0: int  # +1 or -1
    polarity_1: int  # -1 or +1
    donor_pair_id: str | None = None


@dataclass(frozen=True)
class PrimaryDevSuite:
    """500-pair primary dev suite plus matched within-stratum cyclic derangement swaps."""

    family: str
    pairs: tuple[DevBalancedPair, ...]
    swapped_pairs: tuple[DevBalancedPair, ...]
    stratum_counts: dict[str, int]
    polarity_0_pos_count: int
    polarity_1_pos_count: int
    declared_pair_chance: float = 0.50
    opposite_binary_pairs: bool = True
    c5_bf16_power_equal_count: int = 0


def _hann_pulse(n_len: int, center: float, width: int) -> np.ndarray:
    idx = np.arange(n_len, dtype=np.float64)
    rel = (idx - float(center)) / float(width) + 0.5
    mask = (rel >= 0.0) & (rel <= 1.0)
    env = np.zeros(n_len, dtype=np.float64)
    env[mask] = 0.5 - 0.5 * np.cos(2.0 * math.pi * rel[mask])
    return env


def _raised_cosine_burst(n_len: int, on_s: int, off_s: int, rise_samples: int) -> np.ndarray:
    env = np.zeros(n_len, dtype=np.float64)
    if off_s <= on_s:
        return env
    env[on_s:off_s] = 1.0
    r = min(int(rise_samples), (off_s - on_s) // 3)
    if r > 0:
        t_r = np.arange(r, dtype=np.float64)
        up = 0.5 - 0.5 * np.cos(math.pi * (t_r + 1.0) / float(r + 1))
        env[on_s : on_s + r] = up
        env[off_s - r : off_s] = up[::-1]
    return env


def _slice_contiguous_pages(
    stream: np.ndarray,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    is_calibrated: bool = False,
    cal_scale_dbm_offset: float | None = None,
    adc_fullscale: float | None = None,
    iq_convention: str = "complex64",
) -> tuple[tuple[np.ndarray, ...], tuple[AcquisitionMetadata, ...]]:
    arr = np.asarray(stream, dtype=np.complex64).reshape(-1)
    n_total = int(arr.shape[0])
    if n_total <= PAGE_SAMPLES:
        starts = [0]
    else:
        starts = [0]
        prev_end = PAGE_SAMPLES
        st = MULTIPAGE_HOP_SAMPLES
        while prev_end < n_total and st < n_total:
            starts.append(st)
            prev_end = min(st + PAGE_SAMPLES, n_total)
            st += MULTIPAGE_HOP_SAMPLES

    total_pages = len(starts)
    pages: list[np.ndarray] = []
    metas: list[AcquisitionMetadata] = []
    for p_idx, st in enumerate(starts):
        seg = arr[st : st + PAGE_SAMPLES]
        valid = int(seg.shape[0])
        buf = np.zeros((PAGE_SAMPLES,), dtype=np.complex64)
        buf[:valid] = seg
        clip_frac: float | None = None
        if adc_fullscale is not None and adc_fullscale > 0.0 and valid > 0:
            clip_frac = float(
                np.mean(
                    (np.abs(seg.real) >= 0.999 * float(adc_fullscale))
                    | (np.abs(seg.imag) >= 0.999 * float(adc_fullscale))
                )
            )
        meta = AcquisitionMetadata(
            sample_rate_hz=sample_rate_hz,
            center_freq_hz=center_freq_hz,
            valid_samples=valid,
            page_index=p_idx,
            total_pages=total_pages,
            start_sample_offset=int(st),
            overlap_samples=MULTIPAGE_OVERLAP_SAMPLES if p_idx > 0 else 0,
            is_calibrated=bool(is_calibrated),
            cal_scale_dbm_offset=cal_scale_dbm_offset,
            adc_fullscale=adc_fullscale,
            iq_convention=iq_convention,  # type: ignore[arg-type]
            has_gap=False,
            is_last_page=(p_idx == total_pages - 1),
            clip_fraction=clip_frac,
        )
        assert_allowlist_clean(meta.to_allowlist_dict())
        pages.append(buf)
        metas.append(meta)
    return tuple(pages), tuple(metas)


def _serialize_gold_json(
    targets: Sequence[AtomicSlotTarget],
    evidence: Sequence[tuple[int, int]],
) -> str:
    items: list[dict[str, Any]] = []
    for t in targets:
        if t.kind == "scalar":
            val = float(t.value)
            if abs(val) < 1e-12:
                val = 0.0
            items.append({"slot": t.slot, "kind": "scalar", "value": round(val, 11), "unit": str(t.unit)})
        elif t.kind == "choice":
            items.append({"slot": t.slot, "kind": "choice", "value": str(t.value)})
        elif t.kind == "count":
            items.append({"slot": t.slot, "kind": "count", "value": int(t.value)})
        elif t.kind == "events":
            evs = [
                {
                    "id": str(ev["id"]),
                    "on_sample": int(ev["on_sample"]),
                    "off_sample": int(ev["off_sample"]),
                    "offset_hz": round(float(ev["offset_hz"]), 4),
                }
                for ev in t.value
            ]
            items.append({"slot": t.slot, "kind": "events", "value": evs})
        elif t.kind == "abstain":
            items.append({"slot": t.slot, "kind": "abstain", "reason": str(t.reason)})
        else:
            raise ValueError(f"Unsupported target kind: {t.kind!r}")
    payload = {
        "v": 1,
        "items": items,
        "evidence": [[int(s0), int(s1)] for s0, s1 in evidence],
    }
    return json.dumps(payload, separators=(",", ":"))


def _format_json_prompt(task_instruction: str, slot_specs: Sequence[tuple[str, str]]) -> str:
    slots_desc = ", ".join(f"{name} ({desc})" for name, desc in slot_specs)
    return (
        f"{task_instruction}\n"
        f"Return exactly one raw JSON v1 object (no markdown, no extra text) with keys "
        f'"v":1,"items":[...],"evidence":[[start_sample,end_sample],...] '
        f"containing ordered slots: {slots_desc}. "
        f"If physically unidentifiable, emit kind \"abstain\" with one frozen reason from "
        f"{list(FROZEN_ABSTENTION_REASONS)}."
    )


def _split_pools(split: Literal["train", "dev"]) -> tuple[int, tuple[float, ...], tuple[float, ...]]:
    if split == "train":
        return TRAIN_SEED_BASE, TRAIN_FS_POOL, TRAIN_FC_POOL
    if split == "dev":
        return DEV_SEED_BASE, DEV_FS_POOL, DEV_FC_POOL
    raise ValueError(f"split must be 'train' or 'dev', got {split!r}")


def _generate_amplitude_ordering_example(
    rng: np.random.Generator,
    *,
    split: Literal["train", "dev"],
    idx: int,
    fs_hz: float,
    fc_hz: float,
    subfamily_override: str | None = None,
) -> AtomicWaveformExample:
    sub = subfamily_override or str(rng.choice(["ordering_burst_pair", "ratio_positive", "ratio_zero_reference"], p=[0.55, 0.35, 0.10]))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)

    on_a = int(rng.integers(384, 1024))
    dur_a = int(rng.integers(1280, 1792))
    off_a = on_a + dur_a
    on_b = int(rng.integers(4352, 5120))
    dur_b = int(rng.integers(1280, 1792))
    off_b = on_b + dur_b

    base_amp = float(10.0 ** rng.uniform(-3.5, 1.5))
    f_a = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.05, 0.35))
    f_b = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.05, 0.35))
    ph_a = float(rng.uniform(-math.pi, math.pi))
    ph_b = float(rng.uniform(-math.pi, math.pi))
    is_cal = bool(idx % 2 == 0)
    cal_off = float(rng.uniform(-40.0, 10.0)) if is_cal else None

    if sub == "ratio_zero_reference":
        amp_a = base_amp
        amp_b = 0.0
        x = np.zeros(n, dtype=np.complex128)
        x[on_a:off_a] = amp_a * np.exp(1j * (2.0 * math.pi * f_a * t[on_a:off_a] + ph_a))
        noise_std = amp_a * (10.0 ** (-22.0 / 20.0)) / math.sqrt(2.0)
        x[on_a:off_a] += noise_std * (rng.standard_normal(dur_a) + 1j * rng.standard_normal(dur_a))
        prompt = _format_json_prompt(
            f"Interval A is [{on_a},{off_a}) and Interval B is [{on_b},{off_b}). "
            f"Determine the positive amplitude ratio rms(A)/rms(B) (or abstain if zero reference).",
            [("amp_ratio", 'kind "scalar" or "abstain"')],
        )
        targets = (
            AtomicSlotTarget(
                slot="amp_ratio",
                kind="abstain",
                reason="below_resolution",
                is_zero_reference=True,
            ),
        )
        ev = ((on_a, off_a), (on_b, off_b))
        answerable = False
        f_bin_q = round(f_a * 64)
    else:
        sep_db = float(rng.uniform(3.5, 18.0))
        a_is_stronger = bool(rng.random() < 0.5)
        if a_is_stronger:
            amp_a = base_amp * (10.0 ** (sep_db / 20.0))
            amp_b = base_amp
        else:
            amp_a = base_amp
            amp_b = base_amp * (10.0 ** (sep_db / 20.0))

        snr_weak_db = float(rng.uniform(16.0, 28.0))
        noise_std = base_amp * (10.0 ** (-snr_weak_db / 20.0)) / math.sqrt(2.0)
        x = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
        x[on_a:off_a] += amp_a * np.exp(1j * (2.0 * math.pi * f_a * t[on_a:off_a] + ph_a))
        x[on_b:off_b] += amp_b * np.exp(1j * (2.0 * math.pi * f_b * t[on_b:off_b] + ph_b))

        rms_a = float(np.sqrt(np.mean(np.abs(x[on_a:off_a]) ** 2)))
        rms_b = float(np.sqrt(np.mean(np.abs(x[on_b:off_b]) ** 2)))
        ratio_lin = rms_a / max(rms_b, 1e-30)

        if sub == "ordering_burst_pair":
            stronger = "A" if rms_a >= rms_b else "B"
            prompt = _format_json_prompt(
                f"Compare RMS amplitude of burst A [{on_a},{off_a}) and burst B [{on_b},{off_b}). "
                f"Which interval has larger RMS amplitude ('A' or 'B')?",
                [("stronger", 'kind "choice", value "A" or "B"')],
            )
            targets = (AtomicSlotTarget(slot="stronger", kind="choice", value=stronger),)
        else:
            use_db = bool(idx % 2 == 1)
            unit_str = "dB" if use_db else "linear"
            val = float(20.0 * math.log10(ratio_lin)) if use_db else float(ratio_lin)
            prompt = _format_json_prompt(
                f"Compute the positive RMS amplitude ratio rms(A)/rms(B) between A [{on_a},{off_a}) "
                f"and B [{on_b},{off_b}) in {unit_str}.",
                [("amp_ratio", f'kind "scalar", unit "{unit_str}"')],
            )
            targets = (
                AtomicSlotTarget(
                    slot="amp_ratio",
                    kind="scalar",
                    value=val,
                    unit=unit_str,
                    quantity="amplitude_ratio",
                    tol_abs=1.0,
                ),
            )
        ev = ((on_a, off_a), (on_b, off_b))
        answerable = True
        f_bin_q = round((f_a + f_b) * 64)

    pages, metas = _slice_contiguous_pages(
        x,
        sample_rate_hz=fs_hz,
        center_freq_hz=fc_hz,
        is_calibrated=is_cal,
        cal_scale_dbm_offset=cal_off,
    )
    gold_json = _serialize_gold_json(targets, ev)
    return AtomicWaveformExample(
        example_id=f"{split}_amp_{idx:06d}",
        split=split,
        family="amplitude_ordering",
        subfamily=sub,
        parent_group_id=f"syn_{split}_amplitude_ordering_{idx:06d}",
        stratum_id=f"{split}_fs{int(fs_hz)}",
        pages=pages,
        metadata=metas,
        prompt_text=prompt,
        required_slots=tuple(tg.slot for tg in targets),
        targets=targets,
        gold_evidence=ev,
        gold_json=gold_json,
        window_total_samples=n,
        answerable=answerable,
        param_signature=("amplitude_ordering", float(fs_hz), int(f_bin_q), on_a, dur_a),
    )


def _generate_signed_frequency_offset_example(
    rng: np.random.Generator,
    *,
    split: Literal["train", "dev"],
    idx: int,
    fs_hz: float,
    fc_hz: float,
    subfamily_override: str | None = None,
) -> AtomicWaveformExample:
    sub = subfamily_override or str(rng.choice(["isolated_high_snr", "resolvable_moderate"], p=[0.7, 0.3]))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    n_valid = int(rng.choice([2048, 4096, 8192]))
    t_obs = float(n_valid) / float(fs_hz)

    sign = 1.0 if (rng.random() < 0.5) else -1.0
    f_norm = sign * float(rng.uniform(0.03, 0.41))
    f_off_hz = f_norm * float(fs_hz)
    amp = float(10.0 ** rng.uniform(-3.0, 1.5))
    phi0 = float(rng.uniform(-math.pi, math.pi))

    if sub == "isolated_high_snr":
        snr_db = float(rng.uniform(11.0, 32.0))
        tol_hz = 1.0 / t_obs
        u_f = 0.0
    else:
        snr_db = float(rng.uniform(6.5, 9.8))
        u_f = 0.5 / t_obs
        tol_hz = 2.0 / t_obs

    noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
    x = np.zeros(n, dtype=np.complex128)
    x[:n_valid] = amp * np.exp(1j * (2.0 * math.pi * f_norm * t[:n_valid] + phi0)) + noise_std * (
        rng.standard_normal(n_valid) + 1j * rng.standard_normal(n_valid)
    )
    pages, metas = _slice_contiguous_pages(x[:n_valid], sample_rate_hz=fs_hz, center_freq_hz=fc_hz)

    unit_choice = str(rng.choice(["Hz", "kHz"]))
    val = f_off_hz if unit_choice == "Hz" else (f_off_hz / 1e3)
    prompt = _format_json_prompt(
        f"Estimate the signed baseband frequency offset of the active complex signal on [0,{n_valid}) in {unit_choice}.",
        [("freq_offset", f'kind "scalar", unit "{unit_choice}"')],
    )
    targets = (
        AtomicSlotTarget(
            slot="freq_offset",
            kind="scalar",
            value=val,
            unit=unit_choice,
            quantity="signed_freq_offset",
            tol_abs=tol_hz,
            u_ref=u_f,
            require_sign=(abs(f_off_hz) > tol_hz),
        ),
    )
    ev = ((0, n_valid),)
    gold_json = _serialize_gold_json(targets, ev)
    return AtomicWaveformExample(
        example_id=f"{split}_freq_{idx:06d}",
        split=split,
        family="signed_frequency_offset",
        subfamily=sub,
        parent_group_id=f"syn_{split}_signed_frequency_offset_{idx:06d}",
        stratum_id=f"{split}_fs{int(fs_hz)}",
        pages=pages,
        metadata=metas,
        prompt_text=prompt,
        required_slots=("freq_offset",),
        targets=targets,
        gold_evidence=ev,
        gold_json=gold_json,
        window_total_samples=n_valid,
        answerable=True,
        param_signature=("signed_frequency_offset", float(fs_hz), round(f_norm * 256), 0, n_valid),
    )


def _generate_c5_relative_phase_example(
    rng: np.random.Generator,
    *,
    split: Literal["train", "dev"],
    idx: int,
    fs_hz: float,
    fc_hz: float,
    subfamily_override: str | None = None,
) -> AtomicWaveformExample:
    sub = subfamily_override or str(rng.choice(["separated_coherent_pulses", "missing_or_weak_reference"], p=[0.85, 0.15]))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    amp = float(10.0 ** rng.uniform(-2.5, 1.5))
    f0 = float(rng.uniform(-0.28, 0.28))
    phi0 = float(rng.uniform(-math.pi, math.pi))
    p1 = _hann_pulse(n, 1536.0, 1024)
    p2 = _hann_pulse(n, 5632.0, 1024)
    carr1 = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))

    if sub == "missing_or_weak_reference":
        # Either pulse 2 absent or different incoherent carrier frequency
        if idx % 2 == 0:
            x = amp * p1 * carr1
        else:
            f2 = f0 + float(rng.choice([-1.0, 1.0]) * rng.uniform(0.08, 0.16))
            carr2 = np.exp(1j * (2.0 * math.pi * f2 * t + phi0))
            x = amp * (p1 * carr1 + p2 * carr2)
        snr_db = float(rng.uniform(14.0, 24.0))
        noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
        x += noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
        prompt = _format_json_prompt(
            "Measure the coherent relative phase (Pulse 2 minus Pulse 1) between [1024,2048) and [5120,6144) in rad, "
            "or abstain if coherent phase reference is missing.",
            [("rel_phase", 'kind "scalar" or "abstain"')],
        )
        targets = (AtomicSlotTarget(slot="rel_phase", kind="abstain", reason="unreferenced_phase"),)
        ev = ((1024, 2048), (5120, 6144))
        answerable = False
    else:
        rel_phi = float(rng.uniform(-0.9 * math.pi, 0.9 * math.pi))
        if abs(rel_phi) < 0.2:
            rel_phi = 0.5 * math.pi if rel_phi >= 0 else -0.5 * math.pi
        snr_db = float(rng.uniform(13.0, 26.0))
        noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
        x = amp * (p1 + np.exp(1j * rel_phi) * p2) * carr1
        x[1024:2048] += noise_std * (rng.standard_normal(1024) + 1j * rng.standard_normal(1024))
        x[5120:6144] += noise_std * (rng.standard_normal(1024) + 1j * rng.standard_normal(1024))
        use_deg = bool(idx % 3 == 2)
        unit_str = "deg" if use_deg else "rad"
        val = math.degrees(rel_phi) if use_deg else rel_phi
        prompt = _format_json_prompt(
            f"Determine the coherent relative phase shift of Pulse 2 [5120,6144) relative to Pulse 1 [1024,2048) in {unit_str}.",
            [("rel_phase", f'kind "scalar", unit "{unit_str}"')],
        )
        targets = (
            AtomicSlotTarget(
                slot="rel_phase",
                kind="scalar",
                value=val,
                unit=unit_str,
                quantity="c5_relative_phase",
                tol_abs=math.pi / 8.0,
            ),
        )
        ev = ((1024, 2048), (5120, 6144))
        answerable = True

    pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
    gold_json = _serialize_gold_json(targets, ev)
    return AtomicWaveformExample(
        example_id=f"{split}_c5_{idx:06d}",
        split=split,
        family="c5_relative_phase",
        subfamily=sub,
        parent_group_id=f"syn_{split}_c5_relative_phase_{idx:06d}",
        stratum_id=f"{split}_fs{int(fs_hz)}",
        pages=pages,
        metadata=metas,
        prompt_text=prompt,
        required_slots=("rel_phase",),
        targets=targets,
        gold_evidence=ev,
        gold_json=gold_json,
        window_total_samples=n,
        answerable=answerable,
        param_signature=("c5_relative_phase", float(fs_hz), round(f0 * 128), 1024, 5120),
    )


def _generate_timing_example(
    rng: np.random.Generator,
    *,
    split: Literal["train", "dev"],
    idx: int,
    fs_hz: float,
    fc_hz: float,
) -> AtomicWaveformExample:
    multipage = (idx % 3 == 2)
    if multipage:
        sub = "multi_page_boundary_burst"
        num_pages = int(rng.choice([2, 3, 4]))
        n = PAGE_SAMPLES + (num_pages - 1) * MULTIPAGE_HOP_SAMPLES
        # Cross the [7168, 8192) overlap boundary cleanly
        on_s = int(rng.integers(5800, 7050))
        dur = int(rng.integers(2200, min(4200, n - on_s - 256)))
    else:
        sub = "single_page_burst_timing"
        n = PAGE_SAMPLES
        on_s = int(rng.integers(256, 5120))
        dur = int(rng.integers(512, min(2560, n - on_s - 256)))
    off_s = on_s + dur

    if idx % 2 == 0:
        rise = 0
        snr_db = float(rng.uniform(16.0, 28.0))
        u_edge = 0.0
    else:
        rise = int(rng.integers(8, 48))
        snr_db = float(rng.uniform(10.0, 20.0))
        u_edge = float(max(1, rise // 4))

    env = _raised_cosine_burst(n, on_s, off_s, rise)
    t = np.arange(n, dtype=np.float64)
    amp = float(10.0 ** rng.uniform(-2.5, 1.5))
    f_norm = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.04, 0.36))
    phi0 = float(rng.uniform(-math.pi, math.pi))
    noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
    x = amp * env * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0)) + noise_std * (
        rng.standard_normal(n) + 1j * rng.standard_normal(n)
    )
    pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)

    use_ms = bool(idx % 4 == 1)
    unit_str = "ms" if use_ms else "samples"
    scale = (1e3 / float(fs_hz)) if use_ms else 1.0
    tol_edge_samp = max(2.0, u_edge)
    tol_dur_samp = max(2.0, 2.0 * u_edge)

    prompt = _format_json_prompt(
        f"Locate the active RF burst in this {len(pages)}-page ({n}-sample) window. "
        f"Report window-relative onset, offset, and duration in {unit_str}.",
        [
            ("onset", f'kind "scalar", unit "{unit_str}"'),
            ("offset", f'kind "scalar", unit "{unit_str}"'),
            ("duration", f'kind "scalar", unit "{unit_str}"'),
        ],
    )
    targets = (
        AtomicSlotTarget(
            slot="onset",
            kind="scalar",
            value=on_s * scale,
            unit=unit_str,
            quantity="timing_samples",
            tol_abs=tol_edge_samp,
            u_ref=u_edge,
        ),
        AtomicSlotTarget(
            slot="offset",
            kind="scalar",
            value=off_s * scale,
            unit=unit_str,
            quantity="timing_samples",
            tol_abs=tol_edge_samp,
            u_ref=u_edge,
        ),
        AtomicSlotTarget(
            slot="duration",
            kind="scalar",
            value=dur * scale,
            unit=unit_str,
            quantity="timing_samples",
            tol_abs=tol_dur_samp,
            u_ref=2.0 * u_edge,
        ),
    )
    ev = ((on_s, off_s),)
    gold_json = _serialize_gold_json(targets, ev)
    return AtomicWaveformExample(
        example_id=f"{split}_time_{idx:06d}",
        split=split,
        family="timing_onset_offset_duration",
        subfamily=sub,
        parent_group_id=f"syn_{split}_timing_onset_offset_duration_{idx:06d}",
        stratum_id=f"{split}_fs{int(fs_hz)}_p{len(pages)}",
        pages=pages,
        metadata=metas,
        prompt_text=prompt,
        required_slots=("onset", "offset", "duration"),
        targets=targets,
        gold_evidence=ev,
        gold_json=gold_json,
        window_total_samples=n,
        answerable=True,
        param_signature=("timing_onset_offset_duration", float(fs_hz), round(f_norm * 64), on_s, dur),
    )


def _generate_unit_conversion_example(
    rng: np.random.Generator,
    *,
    split: Literal["train", "dev"],
    idx: int,
    fs_hz: float,
    fc_hz: float,
) -> AtomicWaveformExample:
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    mode = idx % 4
    amp = float(10.0 ** rng.uniform(-2.0, 1.0))
    f_norm = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.05, 0.35))
    f_off_hz = f_norm * float(fs_hz)
    snr_db = float(rng.uniform(16.0, 26.0))
    noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

    if mode == 0:
        sub = "rf_ghz_conversion"
        x = amp * np.exp(1j * 2.0 * math.pi * f_norm * t) + noise_std * (
            rng.standard_normal(n) + 1j * rng.standard_normal(n)
        )
        rf_ghz = (float(fc_hz) + f_off_hz) / 1e9
        tol_hz = 1.0 / (float(n) / float(fs_hz))
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
        prompt = _format_json_prompt(
            "Report the absolute RF frequency (center frequency plus baseband offset) of the tone in GHz.",
            [("abs_freq", 'kind "scalar", unit "GHz"')],
        )
        targets = (
            AtomicSlotTarget(
                slot="abs_freq",
                kind="scalar",
                value=rf_ghz,
                unit="GHz",
                quantity="abs_freq_rf",
                tol_abs=tol_hz,
            ),
        )
        ev = ((0, n),)
        answerable = True
    elif mode == 1:
        sub = "duration_us_conversion"
        on_s = int(rng.integers(512, 2048))
        dur = int(rng.integers(1024, 3072))
        off_s = on_s + dur
        x = np.zeros(n, dtype=np.complex128)
        x[on_s:off_s] = amp * np.exp(1j * 2.0 * math.pi * f_norm * t[on_s:off_s])
        x += noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n)) * 0.1
        dur_us = (float(dur) / float(fs_hz)) * 1e6
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
        prompt = _format_json_prompt(
            f"Convert the burst duration spanning [{on_s},{off_s}) into microseconds (us).",
            [("duration", 'kind "scalar", unit "us"')],
        )
        targets = (
            AtomicSlotTarget(
                slot="duration",
                kind="scalar",
                value=dur_us,
                unit="us",
                quantity="timing_samples",
                tol_abs=2.0,
            ),
        )
        ev = ((on_s, off_s),)
        answerable = True
    elif mode == 2:
        sub = "calibrated_power_dbm"
        x = amp * np.exp(1j * 2.0 * math.pi * f_norm * t) + noise_std * (
            rng.standard_normal(n) + 1j * rng.standard_normal(n)
        )
        cal_off = float(rng.uniform(-45.0, -5.0))
        p_rms = float(np.mean(np.abs(x) ** 2))
        dbm = 10.0 * math.log10(max(p_rms, 1e-30)) + cal_off
        pages, metas = _slice_contiguous_pages(
            x,
            sample_rate_hz=fs_hz,
            center_freq_hz=fc_hz,
            is_calibrated=True,
            cal_scale_dbm_offset=cal_off,
        )
        prompt = _format_json_prompt(
            "Compute the calibrated total signal power over [0,8192) in dBm.",
            [("abs_power", 'kind "scalar", unit "dBm"')],
        )
        targets = (
            AtomicSlotTarget(
                slot="abs_power",
                kind="scalar",
                value=dbm,
                unit="dBm",
                quantity="power_dbm",
                tol_abs=1.0,
            ),
        )
        ev = ((0, n),)
        answerable = True
    else:
        sub = "missing_fs_for_time_abstain"
        x = amp * np.exp(1j * 2.0 * math.pi * f_norm * t)
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=None, center_freq_hz=fc_hz)
        prompt = _format_json_prompt(
            "Report the signed frequency offset of the tone in kHz (or abstain if coordinates are missing).",
            [("freq_offset", 'kind "scalar" or "abstain"')],
        )
        targets = (AtomicSlotTarget(slot="freq_offset", kind="abstain", reason="missing_coordinate"),)
        ev = ((0, n),)
        answerable = False

    gold_json = _serialize_gold_json(targets, ev)
    return AtomicWaveformExample(
        example_id=f"{split}_unit_{idx:06d}",
        split=split,
        family="unit_conversion",
        subfamily=sub,
        parent_group_id=f"syn_{split}_unit_conversion_{idx:06d}",
        stratum_id=f"{split}_fs{int(fs_hz)}",
        pages=pages,
        metadata=metas,
        prompt_text=prompt,
        required_slots=tuple(tg.slot for tg in targets),
        targets=targets,
        gold_evidence=ev,
        gold_json=gold_json,
        window_total_samples=n,
        answerable=answerable,
        param_signature=("unit_conversion", float(fs_hz), round(f_norm * 64), mode, idx % 10),
    )


def _generate_multisource_example(
    rng: np.random.Generator,
    *,
    split: Literal["train", "dev"],
    idx: int,
    fs_hz: float,
    fc_hz: float,
) -> AtomicWaveformExample:
    k_sources = 0 if (idx % 7 == 0) else int(rng.choice([1, 2, 3], p=[0.30, 0.45, 0.25]))
    use_2pages = (idx % 4 == 3)
    n = (PAGE_SAMPLES + MULTIPAGE_HOP_SAMPLES) if use_2pages else PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)

    base_amp = float(10.0 ** rng.uniform(-2.0, 1.0))
    events_ref: list[dict[str, Any]] = []
    used_freqs: list[float] = []
    min_dur = n
    x = np.zeros(n, dtype=np.complex128)

    if k_sources == 0:
        noise_std = base_amp * 0.05 / math.sqrt(2.0)
        x = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
        f_tol_hz = 2.0 / (float(n) / float(fs_hz))
        ev_list: tuple[tuple[int, int], ...] = ()
        sub = "empty_awgn_k0"
    else:
        sub = f"mixture_k{k_sources}_impaired"
        # Weakest component amplitude sets noise floor (SNR >= 10 dB on weakest)
        rel_dbs = [0.0] + [-float(rng.uniform(2.0, 18.0)) for _ in range(k_sources - 1)]
        amps = [base_amp * (10.0 ** (db / 20.0)) for db in rel_dbs]
        min_amp = min(amps)
        snr_weak = float(rng.uniform(11.0, 22.0))
        noise_std = min_amp * (10.0 ** (-snr_weak / 20.0)) / math.sqrt(2.0)
        x = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))

        for s_i in range(k_sources):
            seg_slot = n // k_sources
            on_s = int(rng.integers(s_i * seg_slot + 128, max(s_i * seg_slot + 256, (s_i + 1) * seg_slot - 1400)))
            dur = int(rng.integers(1024, min(2200, n - on_s - 64)))
            off_s = on_s + dur
            min_dur = min(min_dur, dur)

            f_norm = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.04, 0.38))
            while any(abs(f_norm - f_prev) < 0.07 for f_prev in used_freqs):
                f_norm = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.04, 0.38))
            used_freqs.append(f_norm)

            ph = float(rng.uniform(-math.pi, math.pi))
            # Optional minor oscillator drift (<= 0.15 / T) + Rayleigh/Rician flat scalar fading
            drift_norm = float(rng.uniform(-0.12, 0.12)) / float(dur * dur)
            fading = complex(1.0 + 0.08 * rng.standard_normal(), 0.08 * rng.standard_normal())
            tt = t[on_s:off_s] - float(on_s)
            burst = amps[s_i] * fading * np.exp(1j * (2.0 * math.pi * (f_norm * t[on_s:off_s] + 0.5 * drift_norm * (tt * tt)) + ph))
            x[on_s:off_s] += burst
            events_ref.append(
                {
                    "id": f"e{s_i + 1}",
                    "on_sample": on_s,
                    "off_sample": off_s,
                    "offset_hz": f_norm * float(fs_hz),
                }
            )
        f_tol_hz = 2.0 / (float(min_dur) / float(fs_hz))
        ev_list = tuple((int(e["on_sample"]), int(e["off_sample"])) for e in events_ref)

    # Apply realistic mild I/Q imbalance & optional soft ADC clipping on half of mixtures
    adc_fs: float | None = None
    if k_sources > 0 and idx % 2 == 1:
        g_imb = float(rng.uniform(-0.08, 0.08))
        phi_imb = float(rng.uniform(-0.08, 0.08))
        re_x = (1.0 + g_imb) * x.real
        im_x = (1.0 - g_imb) * (x.imag * math.cos(phi_imb) + x.real * math.sin(phi_imb))
        x = re_x + 1j * im_x
    if k_sources > 0 and idx % 5 == 0:
        peak = float(np.max(np.abs(x)))
        adc_fs = 0.92 * peak
        x = np.clip(x.real, -adc_fs, adc_fs) + 1j * np.clip(x.imag, -adc_fs, adc_fs)

    pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz, adc_fullscale=adc_fs)
    prompt = _format_json_prompt(
        f"Identify all active RF burst sources (0 to 3) in this {n}-sample window. "
        f"Report source count and each event's id, window-relative [on_sample, off_sample), and offset_hz.",
        [
            ("num_sources", 'kind "count"'),
            ("components", 'kind "events", list of {"id","on_sample","off_sample","offset_hz"}'),
        ],
    )
    targets = (
        AtomicSlotTarget(slot="num_sources", kind="count", value=k_sources),
        AtomicSlotTarget(slot="components", kind="events", value=events_ref, tol_abs=f_tol_hz),
    )
    gold_json = _serialize_gold_json(targets, ev_list)
    return AtomicWaveformExample(
        example_id=f"{split}_mix_{idx:06d}",
        split=split,
        family="multisource_description",
        subfamily=sub,
        parent_group_id=f"syn_{split}_multisource_description_{idx:06d}",
        stratum_id=f"{split}_fs{int(fs_hz)}_k{k_sources}",
        pages=pages,
        metadata=metas,
        prompt_text=prompt,
        required_slots=("num_sources", "components"),
        targets=targets,
        gold_evidence=ev_list,
        gold_json=gold_json,
        window_total_samples=n,
        answerable=True,
        param_signature=("multisource_description", float(fs_hz), k_sources, len(pages), idx % 97),
    )


def _generate_abstention_or_twin_example(
    rng: np.random.Generator,
    *,
    split: Literal["train", "dev"],
    idx: int,
    fs_hz: float,
    fc_hz: float,
) -> AtomicWaveformExample:
    reason_idx = idx % len(FROZEN_ABSTENTION_REASONS)
    reason = FROZEN_ABSTENTION_REASONS[reason_idx]
    is_answerable_twin = bool((idx // len(FROZEN_ABSTENTION_REASONS)) % 2 == 1)

    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    amp = float(10.0 ** rng.uniform(-2.0, 1.0))
    f_norm = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.06, 0.34))
    phi0 = float(rng.uniform(-math.pi, math.pi))
    noise_std = amp * (10.0 ** (-18.0 / 20.0)) / math.sqrt(2.0)

    if reason == "missing_coordinate":
        x = amp * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0)) + noise_std * (
            rng.standard_normal(n) + 1j * rng.standard_normal(n)
        )
        fs_use = fs_hz if is_answerable_twin else None
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_use, center_freq_hz=fc_hz)
        prompt = _format_json_prompt(
            "Report the signed baseband frequency offset in Hz (or abstain if sample rate is missing).",
            [("freq_offset", 'kind "scalar" or "abstain"')],
        )
        if is_answerable_twin:
            targets = (
                AtomicSlotTarget(
                    slot="freq_offset",
                    kind="scalar",
                    value=f_norm * fs_hz,
                    unit="Hz",
                    quantity="signed_freq_offset",
                    tol_abs=1.0 / (float(n) / float(fs_hz)),
                    require_sign=True,
                ),
            )
        else:
            targets = (AtomicSlotTarget(slot="freq_offset", kind="abstain", reason="missing_coordinate"),)
        ev = ((0, n),)
    elif reason == "uncalibrated_gain":
        x = amp * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0)) + noise_std * (
            rng.standard_normal(n) + 1j * rng.standard_normal(n)
        )
        cal_off = float(rng.uniform(-35.0, -5.0))
        pages, metas = _slice_contiguous_pages(
            x,
            sample_rate_hz=fs_hz,
            center_freq_hz=fc_hz,
            is_calibrated=is_answerable_twin,
            cal_scale_dbm_offset=cal_off if is_answerable_twin else None,
        )
        prompt = _format_json_prompt(
            "Report the absolute received signal power in dBm (or abstain if gain calibration is unavailable).",
            [("abs_power", 'kind "scalar" or "abstain"')],
        )
        if is_answerable_twin:
            dbm = 10.0 * math.log10(max(float(np.mean(np.abs(x) ** 2)), 1e-30)) + cal_off
            targets = (
                AtomicSlotTarget(
                    slot="abs_power",
                    kind="scalar",
                    value=dbm,
                    unit="dBm",
                    quantity="power_dbm",
                    tol_abs=1.0,
                ),
            )
        else:
            targets = (AtomicSlotTarget(slot="abs_power", kind="abstain", reason="uncalibrated_gain"),)
        ev = ((0, n),)
    elif reason == "unreferenced_phase":
        p1 = _hann_pulse(n, 1536.0, 1024)
        p2 = _hann_pulse(n, 5632.0, 1024)
        rel_phi = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.3 * math.pi, 0.7 * math.pi))
        carr = np.exp(1j * (2.0 * math.pi * f_norm * t + phi0))
        if is_answerable_twin:
            x = amp * (p1 + np.exp(1j * rel_phi) * p2) * carr
            x[1024:2048] += noise_std * (rng.standard_normal(1024) + 1j * rng.standard_normal(1024))
            x[5120:6144] += noise_std * (rng.standard_normal(1024) + 1j * rng.standard_normal(1024))
            targets = (
                AtomicSlotTarget(
                    slot="rel_phase",
                    kind="scalar",
                    value=rel_phi,
                    unit="rad",
                    quantity="c5_relative_phase",
                    tol_abs=math.pi / 8.0,
                ),
            )
        else:
            x = amp * p1 * carr + noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
            targets = (AtomicSlotTarget(slot="rel_phase", kind="abstain", reason="unreferenced_phase"),)
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
        prompt = _format_json_prompt(
            "Report coherent relative phase between Pulse 2 [5120,6144) and Pulse 1 [1024,2048) in rad "
            "(or abstain if unreferenced).",
            [("rel_phase", 'kind "scalar" or "abstain"')],
        )
        ev = ((1024, 2048), (5120, 6144)) if is_answerable_twin else ((1024, 2048),)
    elif reason == "confounded_offset":
        x = amp * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0)) + noise_std * (
            rng.standard_normal(n) + 1j * rng.standard_normal(n)
        )
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
        if is_answerable_twin:
            prompt = _format_json_prompt(
                "Report the net observed baseband frequency offset in Hz.",
                [("net_freq_offset", 'kind "scalar", unit "Hz"')],
            )
            targets = (
                AtomicSlotTarget(
                    slot="net_freq_offset",
                    kind="scalar",
                    value=f_norm * fs_hz,
                    unit="Hz",
                    quantity="signed_freq_offset",
                    tol_abs=1.0 / (float(n) / float(fs_hz)),
                    require_sign=True,
                ),
            )
        else:
            prompt = _format_json_prompt(
                "Decompose the observed offset and report ONLY the transmitter local-oscillator error "
                "separate from Doppler shift and receiver LO drift in Hz (or abstain if confounded).",
                [("tx_lo_error", 'kind "scalar" or "abstain"')],
            )
            targets = (AtomicSlotTarget(slot="tx_lo_error", kind="abstain", reason="confounded_offset"),)
        ev = ((0, n),)
    elif reason == "nonunique_channel":
        syms = (rng.choice([-1.0, 1.0], size=n) + 1j * rng.choice([-1.0, 1.0], size=n)) / math.sqrt(2.0)
        if is_answerable_twin:
            x = amp * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0)) + noise_std * (
                rng.standard_normal(n) + 1j * rng.standard_normal(n)
            )
            pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
            prompt = _format_json_prompt(
                "Report the dominant baseband tone frequency offset in Hz.",
                [("freq_offset", 'kind "scalar", unit "Hz"')],
            )
            targets = (
                AtomicSlotTarget(
                    slot="freq_offset",
                    kind="scalar",
                    value=f_norm * fs_hz,
                    unit="Hz",
                    quantity="signed_freq_offset",
                    tol_abs=1.0 / (float(n) / float(fs_hz)),
                    require_sign=True,
                ),
            )
        else:
            h_fir = np.array([0.7, 0.45 * np.exp(1j * 0.8), 0.25 * np.exp(-1j * 1.1)], dtype=np.complex128)
            x = amp * np.convolve(syms, h_fir, mode="same") + noise_std * (
                rng.standard_normal(n) + 1j * rng.standard_normal(n)
            )
            pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
            prompt = _format_json_prompt(
                "Uniquely identify the unknown 3-tap multipath channel phase delay of tap 1 in rad "
                "without a known training sequence (or abstain if non-unique).",
                [("tap1_phase", 'kind "scalar" or "abstain"')],
            )
            targets = (AtomicSlotTarget(slot="tap1_phase", kind="abstain", reason="nonunique_channel"),)
        ev = ((0, n),)
    elif reason == "coincident_sources":
        if is_answerable_twin:
            x = np.zeros(n, dtype=np.complex128)
            x[512:2560] = amp * np.exp(1j * (2.0 * math.pi * f_norm * t[512:2560] + phi0))
            x[4608:6656] = 0.8 * amp * np.exp(1j * (2.0 * math.pi * (-f_norm) * t[4608:6656] + phi0))
            x += noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
            prompt = _format_json_prompt(
                "Determine the exact number of separable RF emitters active in [0,8192).",
                [("num_tx", 'kind "count"')],
            )
            targets = (AtomicSlotTarget(slot="num_tx", kind="count", value=2),)
            ev = ((512, 2560), (4608, 6656))
        else:
            # Co-located, co-timed, co-frequency superposition is physically indistinguishable from 1 source
            x = amp * (1.0 + 0.6 * np.exp(1j * 0.9)) * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0))
            x += noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
            prompt = _format_json_prompt(
                "Determine whether the steady single-frequency waveform consists of 1 or multiple "
                "co-timed co-frequency emitters (or abstain if observationally indistinguishable).",
                [("num_tx", 'kind "count" or "abstain"')],
            )
            targets = (AtomicSlotTarget(slot="num_tx", kind="abstain", reason="coincident_sources"),)
            ev = ((0, n),)
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
    else:
        # below_resolution
        t_obs = float(n) / float(fs_hz)
        if is_answerable_twin:
            f2 = f_norm + (8.0 / float(n))
            x = amp * np.exp(1j * 2.0 * math.pi * f_norm * t) + 0.9 * amp * np.exp(1j * 2.0 * math.pi * f2 * t)
            x += noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
            prompt = _format_json_prompt(
                "How many frequency tones separated by >= 6/T are present in [0,8192)?",
                [("num_tones", 'kind "count"')],
            )
            targets = (AtomicSlotTarget(slot="num_tones", kind="count", value=2),)
        else:
            # Sub-Rayleigh separation df = 0.20 / T
            f2 = f_norm + (0.20 / float(n))
            x = amp * np.exp(1j * 2.0 * math.pi * f_norm * t) + 0.9 * amp * np.exp(1j * 2.0 * math.pi * f2 * t)
            x += noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
            prompt = _format_json_prompt(
                f"Resolve both individual sub-Rayleigh tones spaced below 1/T ({1.0/t_obs:.1f} Hz) and report the higher tone frequency in Hz "
                "(or abstain if below Rayleigh resolution).",
                [("tone_high_hz", 'kind "scalar" or "abstain"')],
            )
            targets = (AtomicSlotTarget(slot="tone_high_hz", kind="abstain", reason="below_resolution"),)
        pages, metas = _slice_contiguous_pages(x, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
        ev = ((0, n),)

    gold_json = _serialize_gold_json(targets, ev)
    return AtomicWaveformExample(
        example_id=f"{split}_abs_{idx:06d}",
        split=split,
        family="unidentifiable_abstention",
        subfamily=f"{'twin' if is_answerable_twin else 'abstain'}_{reason}",
        parent_group_id=f"syn_{split}_unidentifiable_abstention_{idx:06d}",
        stratum_id=f"{split}_{reason}",
        pages=pages,
        metadata=metas,
        prompt_text=prompt,
        required_slots=tuple(tg.slot for tg in targets),
        targets=targets,
        gold_evidence=ev,
        gold_json=gold_json,
        window_total_samples=n,
        answerable=is_answerable_twin,
        param_signature=("unidentifiable_abstention", float(fs_hz), reason_idx, int(is_answerable_twin), idx % 64),
    )


_FAMILY_GENERATORS = {
    "amplitude_ordering": _generate_amplitude_ordering_example,
    "signed_frequency_offset": _generate_signed_frequency_offset_example,
    "c5_relative_phase": _generate_c5_relative_phase_example,
    "timing_onset_offset_duration": _generate_timing_example,
    "unit_conversion": _generate_unit_conversion_example,
    "multisource_description": _generate_multisource_example,
    "unidentifiable_abstention": _generate_abstention_or_twin_example,
}


def generate_atomic_family_batch(
    family: str,
    *,
    split: Literal["train", "dev"],
    num_examples: int,
    seed: int | None = None,
    start_index: int = 0,
    group_tag: str | None = None,
) -> list[AtomicWaveformExample]:
    """Generate a deterministic, zero-leakage batch of examples for one of the 7 atomic families."""
    if family not in _FAMILY_GENERATORS:
        raise ValueError(f"Unknown atomic family {family!r}; expected one of {ALL_ATOMIC_FAMILIES}")
    seed_base, fs_pool, fc_pool = _split_pools(split)
    fam_offset = ALL_ATOMIC_FAMILIES.index(family) * 100
    eff_seed = (seed_base + fam_offset) if seed is None else int(seed)
    eff_tag = group_tag if group_tag is not None else (f"s{int(seed)}" if seed is not None else None)
    rng = np.random.default_rng(eff_seed)
    gen_fn = _FAMILY_GENERATORS[family]

    examples: list[AtomicWaveformExample] = []
    for i in range(int(num_examples)):
        idx = int(start_index) + i
        fs_hz = float(fs_pool[idx % len(fs_pool)])
        fc_hz = float(fc_pool[(idx // len(fs_pool)) % len(fc_pool)])
        ex = gen_fn(rng, split=split, idx=idx, fs_hz=fs_hz, fc_hz=fc_hz)
        if eff_tag is not None:
            ex = replace(
                ex,
                example_id=f"{eff_tag}_{ex.example_id}",
                parent_group_id=f"syn_{split}_{eff_tag}_{family}_{idx:06d}",
            )
        examples.append(ex)
    return examples


def generate_atomic_manifest(
    *,
    split: Literal["train", "dev"],
    total_examples: int,
    family_weights: dict[str, float] | None = None,
    seed: int | None = None,
) -> list[AtomicWaveformExample]:
    """Generate a deterministically shuffled mixed manifest spanning all 7 atomic families."""
    weights = dict(DEFAULT_TRAIN_FAMILY_MIX if family_weights is None else family_weights)
    seed_base, _, _ = _split_pools(split)
    eff_seed = (seed_base + 900) if seed is None else int(seed)
    rng = np.random.default_rng(eff_seed)

    fams = list(ALL_ATOMIC_FAMILIES)
    w = np.array([float(weights.get(f, 0.0)) for f in fams], dtype=np.float64)
    w = w / np.sum(w)
    raw_counts = np.floor(w * float(total_examples)).astype(int)
    rem = int(total_examples) - int(np.sum(raw_counts))
    for k in range(rem):
        raw_counts[k % len(fams)] += 1

    ss = np.random.SeedSequence(eff_seed)
    child_seeds = ss.spawn(len(fams))
    all_ex: list[AtomicWaveformExample] = []
    for f_name, cnt, ch_ss in zip(fams, raw_counts.tolist(), child_seeds):
        if cnt > 0:
            fam_seed = int(ch_ss.generate_state(1, dtype=np.uint32)[0])
            all_ex.extend(
                generate_atomic_family_batch(
                    f_name,
                    split=split,
                    num_examples=cnt,
                    seed=fam_seed,
                    group_tag=f"m{eff_seed}",
                )
            )

    perm = rng.permutation(len(all_ex))
    return [all_ex[int(i)] for i in perm]


def verify_train_dev_zero_leakage(
    train_examples: Sequence[AtomicWaveformExample],
    dev_examples: Sequence[AtomicWaveformExample],
) -> dict[str, Any]:
    """Verify zero parent_group_id overlap and zero quantized parameter signature overlap."""
    rows: list[dict[str, str]] = []
    train_sigs: set[tuple[Any, ...]] = set()
    dev_sigs: set[tuple[Any, ...]] = set()
    for ex in train_examples:
        rows.append({"source_family": ex.family, "parent_group_id": ex.parent_group_id, "split": "train"})
        train_sigs.add(ex.param_signature)
    for ex in dev_examples:
        rows.append({"source_family": ex.family, "parent_group_id": ex.parent_group_id, "split": "dev"})
        dev_sigs.add(ex.param_signature)
    group_audit = verify_zero_group_overlap(rows)
    sig_overlap = train_sigs & dev_sigs
    return {
        "zero_group_overlap": bool(group_audit["zero_overlap_passed"]),
        "zero_param_sig_overlap": len(sig_overlap) == 0,
        "param_sig_overlap_count": len(sig_overlap),
        "passed": bool(group_audit["zero_overlap_passed"]) and (len(sig_overlap) == 0),
    }


def _check_bf16_power_only_equal(
    fe_pow: ReversibleIQFrontend,
    x0: np.ndarray,
    x1: np.ndarray,
    meta: AcquisitionMetadata,
) -> bool:
    with torch.no_grad():
        e0 = fe_pow(x0, meta, out_dtype=torch.bfloat16)
        e1 = fe_pow(x1, meta, out_dtype=torch.bfloat16)
    return bool(torch.equal(e0, e1))


def generate_primary_dev_500_pairs(
    family: str,
    *,
    num_pairs: int = 500,
    seed: int | None = None,
    c5_power_check_frontend: ReversibleIQFrontend | None = None,
) -> PrimaryDevSuite:
    """Generate the 500-pair balanced primary dev suite + matched within-stratum swaps.

    Enforces:
      - 10 balanced strata (5 dev fs_hz x 2 SNR regimes) with num_pairs // 10 pairs per stratum
      - Exact 50/50 polarity balance in both member_0 and member_1
      - Identical AcquisitionMetadata and prompt_text within each pair
      - Cyclic derangement within each exact stratum for evidence_swap_acc
      - Exact BF16 torch.equal admission under power_only for c5_relative_phase (Astra Q6)
    """
    if family not in STAGE14B_PRIMARY_FAMILIES:
        raise ValueError(f"Primary dev 500-pair family must be in {STAGE14B_PRIMARY_FAMILIES}, got {family!r}")
    if int(num_pairs) % 10 != 0 or int(num_pairs) < 20:
        raise ValueError(f"num_pairs must be a multiple of 10 and >= 20 (for within-stratum swaps), got {num_pairs}")

    fam_idx = STAGE14B_PRIMARY_FAMILIES.index(family)
    rng = np.random.default_rng((DEV_SEED_BASE + 500 + fam_idx * 100) if seed is None else int(seed))
    swap_rng = np.random.default_rng((DEV_SEED_BASE + 999 + fam_idx * 100) if seed is None else int(seed) + 444)

    fe_pow = c5_power_check_frontend
    if family == "c5_relative_phase":
        if fe_pow is None:
            fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
        elif fe_pow.ablation_mode != "power_only":
            raise ValueError(
                f"c5_power_check_frontend.ablation_mode must be 'power_only', got {fe_pow.ablation_mode!r}"
            )
    elif fe_pow is not None and fe_pow.ablation_mode != "power_only":
        raise ValueError(
            f"c5_power_check_frontend.ablation_mode must be 'power_only', got {fe_pow.ablation_mode!r}"
        )

    per_stratum = int(num_pairs) // 10
    half_stratum = per_stratum // 2
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    pid_prefix = f"dev_pair_s{int(seed)}" if seed is not None else "dev_pair"
    pg_prefix = f"syn_dev_s{int(seed)}" if seed is not None else "syn_dev"

    pairs: list[DevBalancedPair] = []
    stratum_counts: dict[str, int] = {}
    c5_eq_count = 0

    for s_idx in range(10):
        fs_hz = float(DEV_FS_POOL[s_idx % len(DEV_FS_POOL)])
        fc_hz = float(DEV_FC_POOL[s_idx % len(DEV_FC_POOL)])
        snr_regime = "high" if (s_idx // 5 == 1) else "medium"
        stratum_id = f"dev_{family}_s{s_idx:02d}_fs{int(fs_hz)}_{snr_regime}"
        stratum_counts[stratum_id] = per_stratum

        polarities = [1] * half_stratum + [-1] * (per_stratum - half_stratum)
        rng.shuffle(polarities)

        amp_templates: list[tuple[int, int, int, int]] = []
        amp_tpl_assign: list[int] = []
        freq_n_valid_list: list[int] = []
        if family == "amplitude_ordering":
            n_tpl = min(5, max(1, per_stratum // 2))
            for _ in range(n_tpl):
                on_a_t = int(rng.integers(512, 1024))
                on_b_t = int(rng.integers(4608, 5120))
                amp_templates.append((on_a_t, on_a_t + 1536, on_b_t, on_b_t + 1536))
            amp_tpl_assign = [k_i % n_tpl for k_i in range(per_stratum)]
            rng.shuffle(amp_tpl_assign)
        elif family == "signed_frequency_offset":
            if per_stratum >= 4:
                freq_n_valid_list = [4096] * (per_stratum // 2) + [8192] * (per_stratum - (per_stratum // 2))
                rng.shuffle(freq_n_valid_list)
            else:
                freq_n_valid_list = [8192] * per_stratum

        for k in range(per_stratum):
            pair_num = s_idx * per_stratum + k
            pol0 = int(polarities[k])
            pol1 = -pol0
            pid = f"{pid_prefix}_{family}_{pair_num:04d}"

            if family == "amplitude_ordering":
                on_a, off_a, on_b, off_b = amp_templates[amp_tpl_assign[k]]

                base_amp = float(10.0 ** rng.uniform(-2.0, 1.0))
                sep_db = float(rng.uniform(4.0, 14.0))
                amp_hi = base_amp * (10.0 ** (sep_db / 20.0))
                amp_lo = base_amp
                snr_db = float(rng.uniform(22.0, 30.0) if snr_regime == "high" else rng.uniform(14.0, 20.0))
                noise_std = base_amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

                f_a = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.06, 0.34))
                f_b = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.06, 0.34))
                ph_a = float(rng.uniform(-math.pi, math.pi))
                ph_b = float(rng.uniform(-math.pi, math.pi))
                noise = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))

                def _make_amp_wave(a_val: float, b_val: float) -> np.ndarray:
                    w = noise.copy()
                    w[on_a:off_a] += a_val * np.exp(1j * (2.0 * math.pi * f_a * t[on_a:off_a] + ph_a))
                    w[on_b:off_b] += b_val * np.exp(1j * (2.0 * math.pi * f_b * t[on_b:off_b] + ph_b))
                    return w

                x0 = _make_amp_wave(amp_hi, amp_lo) if pol0 > 0 else _make_amp_wave(amp_lo, amp_hi)
                x1 = _make_amp_wave(amp_lo, amp_hi) if pol0 > 0 else _make_amp_wave(amp_hi, amp_lo)
                pages0, metas0 = _slice_contiguous_pages(x0, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                pages1, metas1 = _slice_contiguous_pages(x1, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                # Ensure identical metadata across member_0 and member_1
                metas1 = metas0
                prompt = _format_json_prompt(
                    f"Compare RMS amplitude of burst A [{on_a},{off_a}) and burst B [{on_b},{off_b}). "
                    f"Which interval has larger RMS amplitude ('A' or 'B')?",
                    [("stronger", 'kind "choice", value "A" or "B"')],
                )
                t0 = (AtomicSlotTarget(slot="stronger", kind="choice", value="A" if pol0 > 0 else "B"),)
                t1 = (AtomicSlotTarget(slot="stronger", kind="choice", value="A" if pol1 > 0 else "B"),)
                ev = ((on_a, off_a), (on_b, off_b))
                sig_0 = ("amplitude_ordering", float(fs_hz), round((f_a + f_b) * 64), on_a, pol0)
                sig_1 = ("amplitude_ordering", float(fs_hz), round((f_a + f_b) * 64), on_a, pol1)
                w_len = n

            elif family == "signed_frequency_offset":
                n_valid = int(freq_n_valid_list[k])
                t_obs = float(n_valid) / float(fs_hz)
                tol_hz = 1.0 / t_obs
                f_mag = float(rng.uniform(0.04, 0.39))
                amp = float(10.0 ** rng.uniform(-2.0, 1.0))
                phi0 = float(rng.uniform(-math.pi, math.pi))
                snr_db = float(rng.uniform(20.0, 30.0) if snr_regime == "high" else rng.uniform(11.0, 16.0))
                noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
                noise = noise_std * (rng.standard_normal(n_valid) + 1j * rng.standard_normal(n_valid))

                f0_signed = pol0 * f_mag
                f1_signed = pol1 * f_mag
                x0 = amp * np.exp(1j * (2.0 * math.pi * f0_signed * t[:n_valid] + phi0)) + noise
                x1 = amp * np.exp(1j * (2.0 * math.pi * f1_signed * t[:n_valid] + phi0)) + noise
                pages0, metas0 = _slice_contiguous_pages(x0, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                pages1, metas1 = _slice_contiguous_pages(x1, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                metas1 = metas0

                unit_choice = "kHz" if (pair_num % 2 == 1) else "Hz"
                scale = 1e-3 if unit_choice == "kHz" else 1.0
                prompt = _format_json_prompt(
                    f"Estimate the signed baseband frequency offset of the active complex signal on [0,{n_valid}) in {unit_choice}.",
                    [("freq_offset", f'kind "scalar", unit "{unit_choice}"')],
                )
                t0 = (
                    AtomicSlotTarget(
                        slot="freq_offset",
                        kind="scalar",
                        value=(f0_signed * fs_hz) * scale,
                        unit=unit_choice,
                        quantity="signed_freq_offset",
                        tol_abs=tol_hz,
                        require_sign=True,
                    ),
                )
                t1 = (
                    AtomicSlotTarget(
                        slot="freq_offset",
                        kind="scalar",
                        value=(f1_signed * fs_hz) * scale,
                        unit=unit_choice,
                        quantity="signed_freq_offset",
                        tol_abs=tol_hz,
                        require_sign=True,
                    ),
                )
                ev = ((0, n_valid),)
                sig_0 = ("signed_frequency_offset", float(fs_hz), round(f0_signed * 256), 0, n_valid)
                sig_1 = ("signed_frequency_offset", float(fs_hz), round(f1_signed * 256), 0, n_valid)
                w_len = n_valid

            else:
                # c5_relative_phase: exact (+1j, -1j) i.e. (+pi/2, -pi/2) guarantees bit-exact
                # IEEE-754 STFT power invariance across all 3 scales, verified by batched BF16 torch.equal
                p1 = _hann_pulse(n, 1536.0, 1024)
                p2 = _hann_pulse(n, 5632.0, 1024)
                amp = float(10.0 ** rng.uniform(-2.0, 1.0))
                f0 = float(rng.uniform(-0.28, 0.28))
                phi0 = float(rng.uniform(-math.pi, math.pi))
                dphi_mag = 0.5 * math.pi
                snr_db = float(rng.uniform(22.0, 30.0) if snr_regime == "high" else rng.uniform(13.0, 19.0))
                noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
                n1 = np.zeros(n, dtype=np.complex128)
                n2 = np.zeros(n, dtype=np.complex128)
                n1[1024:2048] = noise_std * (rng.standard_normal(1024) + 1j * rng.standard_normal(1024))
                n2[5120:6144] = noise_std * (rng.standard_normal(1024) + 1j * rng.standard_normal(1024))

                carr = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
                dphi0 = pol0 * dphi_mag
                dphi1 = pol1 * dphi_mag
                fac0 = 1j if pol0 > 0 else -1j
                fac1 = 1j if pol1 > 0 else -1j
                x0 = (amp * p1 * carr + n1) + fac0 * (amp * p2 * carr + n2)
                x1 = (amp * p1 * carr + n1) + fac1 * (amp * p2 * carr + n2)
                pages0, metas0 = _slice_contiguous_pages(x0, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                pages1, metas1 = _slice_contiguous_pages(x1, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                metas1 = metas0

                prompt = _format_json_prompt(
                    "Determine the coherent relative phase shift of Pulse 2 [5120,6144) relative to Pulse 1 [1024,2048) in rad.",
                    [("rel_phase", 'kind "scalar", unit "rad"')],
                )
                t0 = (
                    AtomicSlotTarget(
                        slot="rel_phase",
                        kind="scalar",
                        value=dphi0,
                        unit="rad",
                        quantity="c5_relative_phase",
                        tol_abs=math.pi / 8.0,
                    ),
                )
                t1 = (
                    AtomicSlotTarget(
                        slot="rel_phase",
                        kind="scalar",
                        value=dphi1,
                        unit="rad",
                        quantity="c5_relative_phase",
                        tol_abs=math.pi / 8.0,
                    ),
                )
                ev = ((1024, 2048), (5120, 6144))
                sig_0 = ("c5_relative_phase", float(fs_hz), round(f0 * 128), pol0, pair_num)
                sig_1 = ("c5_relative_phase", float(fs_hz), round(f0 * 128), pol1, pair_num)
                w_len = n

            ex0 = AtomicWaveformExample(
                example_id=f"{pid}_m0",
                split="dev",
                family=family,
                subfamily="primary_dev_pair",
                parent_group_id=f"{pg_prefix}_{family}_pair_{pair_num:04d}",
                stratum_id=stratum_id,
                pages=pages0,
                metadata=metas0,
                prompt_text=prompt,
                required_slots=tuple(tg.slot for tg in t0),
                targets=t0,
                gold_evidence=ev,
                gold_json=_serialize_gold_json(t0, ev),
                window_total_samples=w_len,
                answerable=True,
                param_signature=sig_0,
            )
            ex1 = AtomicWaveformExample(
                example_id=f"{pid}_m1",
                split="dev",
                family=family,
                subfamily="primary_dev_pair",
                parent_group_id=f"{pg_prefix}_{family}_pair_{pair_num:04d}",
                stratum_id=stratum_id,
                pages=pages1,
                metadata=metas1,
                prompt_text=prompt,
                required_slots=tuple(tg.slot for tg in t1),
                targets=t1,
                gold_evidence=ev,
                gold_json=_serialize_gold_json(t1, ev),
                window_total_samples=w_len,
                answerable=True,
                param_signature=sig_1,
            )
            pairs.append(
                DevBalancedPair(
                    pair_id=pid,
                    family=family,
                    stratum_id=stratum_id,
                    member_0=ex0,
                    member_1=ex1,
                    polarity_0=pol0,
                    polarity_1=pol1,
                )
            )

    if family == "c5_relative_phase":
        assert fe_pow is not None
        p1 = _hann_pulse(n, 1536.0, 1024)
        p2 = _hann_pulse(n, 5632.0, 1024)
        with torch.no_grad():
            for st in range(0, len(pairs), 128):
                en = min(st + 128, len(pairs))
                batch_x0 = np.stack([pairs[j].member_0.pages[0] for j in range(st, en)], axis=0)
                batch_x1 = np.stack([pairs[j].member_1.pages[0] for j in range(st, en)], axis=0)
                batch_m = [pairs[j].member_0.metadata[0] for j in range(st, en)]
                e0 = fe_pow(batch_x0, batch_m, out_dtype=torch.bfloat16)
                e1 = fe_pow(batch_x1, batch_m, out_dtype=torch.bfloat16)
                for offset_j in range(en - st):
                    idx_j = st + offset_j
                    if torch.equal(e0[offset_j], e1[offset_j]):
                        c5_eq_count += 1
                    else:
                        p_orig = pairs[idx_j]
                        m_orig = p_orig.member_0.metadata[0]
                        fs_hz = float(m_orig.sample_rate_hz or 1.0)
                        fc_hz = float(m_orig.center_freq_hz or 0.0)
                        admitted = False
                        for attempt in range(8):
                            amp = float(10.0 ** rng.uniform(-2.0, 1.0))
                            f0 = float(rng.uniform(-0.28, 0.28))
                            phi0 = float(rng.uniform(-math.pi, math.pi))
                            dphi_mag = 0.5 * math.pi if attempt == 7 else float(rng.uniform(0.28 * math.pi, 0.72 * math.pi))
                            carr = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
                            dphi0 = p_orig.polarity_0 * dphi_mag
                            dphi1 = p_orig.polarity_1 * dphi_mag
                            x0_r = amp * p1 * carr + np.exp(1j * dphi0) * amp * p2 * carr
                            x1_r = amp * p1 * carr + np.exp(1j * dphi1) * amp * p2 * carr
                            pg0, mt0 = _slice_contiguous_pages(x0_r, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                            pg1, _ = _slice_contiguous_pages(x1_r, sample_rate_hz=fs_hz, center_freq_hz=fc_hz)
                            if _check_bf16_power_only_equal(fe_pow, pg0[0], pg1[0], mt0[0]):
                                t0_r = (
                                    AtomicSlotTarget(
                                        slot="rel_phase",
                                        kind="scalar",
                                        value=dphi0,
                                        unit="rad",
                                        quantity="c5_relative_phase",
                                        tol_abs=math.pi / 8.0,
                                    ),
                                )
                                t1_r = (
                                    AtomicSlotTarget(
                                        slot="rel_phase",
                                        kind="scalar",
                                        value=dphi1,
                                        unit="rad",
                                        quantity="c5_relative_phase",
                                        tol_abs=math.pi / 8.0,
                                    ),
                                )
                                ev_r = ((1024, 2048), (5120, 6144))
                                pairs[idx_j] = DevBalancedPair(
                                    pair_id=p_orig.pair_id,
                                    family=family,
                                    stratum_id=p_orig.stratum_id,
                                    member_0=AtomicWaveformExample(
                                        example_id=p_orig.member_0.example_id,
                                        split="dev",
                                        family=family,
                                        subfamily="primary_dev_pair",
                                        parent_group_id=p_orig.member_0.parent_group_id,
                                        stratum_id=p_orig.stratum_id,
                                        pages=pg0,
                                        metadata=mt0,
                                        prompt_text=p_orig.member_0.prompt_text,
                                        required_slots=("rel_phase",),
                                        targets=t0_r,
                                        gold_evidence=ev_r,
                                        gold_json=_serialize_gold_json(t0_r, ev_r),
                                        window_total_samples=n,
                                        answerable=True,
                                        param_signature=("c5_relative_phase", fs_hz, round(f0 * 128), p_orig.polarity_0, idx_j),
                                    ),
                                    member_1=AtomicWaveformExample(
                                        example_id=p_orig.member_1.example_id,
                                        split="dev",
                                        family=family,
                                        subfamily="primary_dev_pair",
                                        parent_group_id=p_orig.member_1.parent_group_id,
                                        stratum_id=p_orig.stratum_id,
                                        pages=pg1,
                                        metadata=mt0,
                                        prompt_text=p_orig.member_1.prompt_text,
                                        required_slots=("rel_phase",),
                                        targets=t1_r,
                                        gold_evidence=ev_r,
                                        gold_json=_serialize_gold_json(t1_r, ev_r),
                                        window_total_samples=n,
                                        answerable=True,
                                        param_signature=("c5_relative_phase", fs_hz, round(f0 * 128), p_orig.polarity_1, idx_j),
                                    ),
                                    polarity_0=p_orig.polarity_0,
                                    polarity_1=p_orig.polarity_1,
                                )
                                c5_eq_count += 1
                                admitted = True
                                break
                        if not admitted:
                            raise RuntimeError(f"Failed BF16 power_only torch.equal admission for {p_orig.pair_id}")

    # Construct within-stratum physically compatible cyclic derangement swaps
    # (identical valid_samples, gold_evidence, metadata, prompt, truth; swapped I/Q with donor IDs)
    swapped_pairs: list[DevBalancedPair] = []
    for s_idx in range(10):
        st = s_idx * per_stratum
        en = st + per_stratum
        stratum_slice = pairs[st:en]
        compat_buckets: dict[tuple[Any, ...], list[int]] = {}
        for k_idx, p_item in enumerate(stratum_slice):
            compat_key = (
                tuple(int(m.valid_samples) for m in p_item.member_0.metadata),
                p_item.member_0.gold_evidence,
            )
            compat_buckets.setdefault(compat_key, []).append(k_idx)

        pi_map: dict[int, int] = {}
        for compat_key, bucket in compat_buckets.items():
            if len(bucket) < 2:
                raise RuntimeError(
                    f"Compatibility bucket {compat_key} in stratum {s_idx} has < 2 pairs (size={len(bucket)})"
                )
            order = np.array(bucket, dtype=int)
            swap_rng.shuffle(order)
            for i in range(len(order)):
                pi_map[int(order[i])] = int(order[(i + 1) % len(order)])

        for k, p_orig in enumerate(stratum_slice):
            donor = stratum_slice[pi_map[k]]
            assert donor.pair_id != p_orig.pair_id
            assert tuple(int(m.valid_samples) for m in donor.member_0.metadata) == tuple(
                int(m.valid_samples) for m in p_orig.member_0.metadata
            )
            assert donor.member_0.gold_evidence == p_orig.member_0.gold_evidence
            sw_m0 = AtomicWaveformExample(
                example_id=f"{p_orig.member_0.example_id}_swap",
                split="dev",
                family=family,
                subfamily="within_stratum_evidence_swap",
                parent_group_id=p_orig.member_0.parent_group_id,
                stratum_id=p_orig.stratum_id,
                pages=donor.member_0.pages,
                metadata=p_orig.member_0.metadata,
                prompt_text=p_orig.member_0.prompt_text,
                required_slots=p_orig.member_0.required_slots,
                targets=p_orig.member_0.targets,
                gold_evidence=p_orig.member_0.gold_evidence,
                gold_json=p_orig.member_0.gold_json,
                window_total_samples=p_orig.member_0.window_total_samples,
                answerable=p_orig.member_0.answerable,
                param_signature=p_orig.member_0.param_signature,
                donor_example_id=donor.member_0.example_id,
                donor_parent_group_id=donor.member_0.parent_group_id,
            )
            sw_m1 = AtomicWaveformExample(
                example_id=f"{p_orig.member_1.example_id}_swap",
                split="dev",
                family=family,
                subfamily="within_stratum_evidence_swap",
                parent_group_id=p_orig.member_1.parent_group_id,
                stratum_id=p_orig.stratum_id,
                pages=donor.member_1.pages,
                metadata=p_orig.member_1.metadata,
                prompt_text=p_orig.member_1.prompt_text,
                required_slots=p_orig.member_1.required_slots,
                targets=p_orig.member_1.targets,
                gold_evidence=p_orig.member_1.gold_evidence,
                gold_json=p_orig.member_1.gold_json,
                window_total_samples=p_orig.member_1.window_total_samples,
                answerable=p_orig.member_1.answerable,
                param_signature=p_orig.member_1.param_signature,
                donor_example_id=donor.member_1.example_id,
                donor_parent_group_id=donor.member_1.parent_group_id,
            )
            swapped_pairs.append(
                DevBalancedPair(
                    pair_id=f"{p_orig.pair_id}_swap",
                    family=family,
                    stratum_id=p_orig.stratum_id,
                    member_0=sw_m0,
                    member_1=sw_m1,
                    polarity_0=p_orig.polarity_0,
                    polarity_1=p_orig.polarity_1,
                    donor_pair_id=donor.pair_id,
                )
            )

    pol0_pos = sum(1 for p in pairs if p.polarity_0 > 0)
    pol1_pos = sum(1 for p in pairs if p.polarity_1 > 0)
    return PrimaryDevSuite(
        family=family,
        pairs=tuple(pairs),
        swapped_pairs=tuple(swapped_pairs),
        stratum_counts=stratum_counts,
        polarity_0_pos_count=pol0_pos,
        polarity_1_pos_count=pol1_pos,
        declared_pair_chance=0.50,
        opposite_binary_pairs=True,
        c5_bf16_power_equal_count=c5_eq_count,
    )
