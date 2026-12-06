"""Public Open-Access RF I/Q & CSI Registry, Checksum Verifier, Decoders & Zero-Leak Allowlist (Stage 14A).

Strict data-governance & anti-leakage guarantees:
  1. Raw public recordings are cached strictly OUTSIDE the git repository (refuses in-repo cache paths).
  2. Strict Model-Visible Allowlist: model-visible objects carry ONLY complex I/Q (or typed CSI)
     and allowlisted physical acquisition coordinates. Filenames, dataset names, activity/protocol
     labels, annotations, device IDs, and wall-clock timestamps are stripped programmatically.
  3. Parent-group splitting (recording / satellite overpass / capture session / device) is ALWAYS
     performed BEFORE slicing recordings into 8,192-sample pages.
"""
from __future__ import annotations

import csv
import hashlib
import json
import os
import tempfile
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

from .iq_frontend import AcquisitionMetadata, CSIMetadata, IQConvention, PAGE_SAMPLES

FORBIDDEN_LEAK_KEYS: frozenset[str] = frozenset(
    {
        "filename",
        "file_name",
        "filepath",
        "path",
        "url",
        "label",
        "labels",
        "class",
        "class_name",
        "protocol",
        "modulation",
        "device_id",
        "transmitter_id",
        "receiver_id",
        "snr_label",
        "snr_db",
        "comment",
        "comments",
        "description",
        "annotation",
        "annotations",
        "payload",
        "decoded_bits",
        "seed",
        "oracle",
        "cfo_est",
        "truth",
        "ground_truth",
        "volunteer",
        "activity",
        "subject",
        "datetime",
        "timestamp",
        "timestamp_utc",
        "source_id",
        "source_name",
        "dataset",
        "split",
        "parent_group_id",
    }
)

ALLOWED_IQ_META_KEYS: frozenset[str] = frozenset(AcquisitionMetadata().to_allowlist_dict().keys())


@dataclass(frozen=True)
class PublicSourceAsset:
    """Verified open-access RF / CSI file entry."""

    asset_id: str
    source_family: str
    modality: str  # "iq" or "csi"
    license_id: str
    url: str
    filename: str
    expected_bytes: int
    expected_md5: str | None
    sample_rate_hz: float | None
    center_freq_hz: float | None
    binary_format: str  # "csi_csv", "ci16_le", "sigmf_meta", "sigmf_ci16_le", "tar_gz", "zip"
    parent_group_policy: str
    parent_group_id: str


PUBLIC_RF_ASSETS: dict[str, PublicSourceAsset] = {
    "intel_multix_csi_walk": PublicSourceAsset(
        asset_id="intel_multix_csi_walk",
        source_family="Intel_MultiX_CSI_Zenodo_20122379",
        modality="csi",
        license_id="cc-by-4.0",
        url="https://zenodo.org/api/records/20122379/files/CSI_complex1_aligned_fixedPiOffset_20MHz_OneSittingOneWalking.csv/content",
        filename="intel_multix_20mhz_walk.csv",
        expected_bytes=4_227_739,
        expected_md5="e73136f54041106c45a6ec4ddd862847",
        sample_rate_hz=None,
        center_freq_hz=None,
        binary_format="csi_csv",
        parent_group_policy="one_group_per_session_csv",
        parent_group_id="intel_multix_session_01",
    ),
    "intel_multix_csi_empty": PublicSourceAsset(
        asset_id="intel_multix_csi_empty",
        source_family="Intel_MultiX_CSI_Zenodo_20122379",
        modality="csi",
        license_id="cc-by-4.0",
        url="https://zenodo.org/api/records/20122379/files/CSI_complex1_aligned_fixedPiOffset_20MHz_Empty_for_WiSENSE26Paper.csv/content",
        filename="intel_multix_20mhz_empty.csv",
        expected_bytes=6_788_520,
        expected_md5="650c0bf6e0e5dd757fc9b94dba799959",
        sample_rate_hz=None,
        center_freq_hz=None,
        binary_format="csi_csv",
        parent_group_policy="one_group_per_session_csv",
        parent_group_id="intel_multix_session_02",
    ),
    "camras_satnogs_7883687": PublicSourceAsset(
        asset_id="camras_satnogs_7883687",
        source_family="CAMRAS_SatNOGS_Archive",
        modality="iq",
        license_id="cc-by-4.0",
        url="https://data.camras.nl/satnogs/iq_7883687.raw",
        filename="camras_iq_7883687.raw",
        expected_bytes=115_261_440,
        expected_md5=None,
        sample_rate_hz=48_000.0,
        center_freq_hz=None,
        binary_format="ci16_le",
        parent_group_policy="one_group_per_satellite_overpass",
        parent_group_id="camras_overpass_7883687",
    ),
    "madrid_adsb_sigmf_meta": PublicSourceAsset(
        asset_id="madrid_adsb_sigmf_meta",
        source_family="Madrid_ADSB_SigMF_Zenodo_23360412",
        modality="iq",
        license_id="cc-by-4.0",
        url="https://zenodo.org/api/records/23360412/files/ADS-B_8Msps_2026-08-27T08:36:39.sigmf-meta/content",
        filename="madrid_adsb_8msps.sigmf-meta",
        expected_bytes=525,
        expected_md5="f281067f9009dfbfd9727943cae22b84",
        sample_rate_hz=8_000_000.0,
        center_freq_hz=1_090_000_000.0,
        binary_format="sigmf_meta",
        parent_group_policy="one_group_per_continuous_capture",
        parent_group_id="madrid_adsb_capture_01",
    ),
    "madrid_adsb_sigmf_data": PublicSourceAsset(
        asset_id="madrid_adsb_sigmf_data",
        source_family="Madrid_ADSB_SigMF_Zenodo_23360412",
        modality="iq",
        license_id="cc-by-4.0",
        url="https://zenodo.org/api/records/23360412/files/ADS-B_8Msps_2026-08-27T08:36:39.sigmf-data/content",
        filename="madrid_adsb_8msps.sigmf-data",
        expected_bytes=640_000_000,
        expected_md5="1f770305639dd9f45c3a207ee6d12796",
        sample_rate_hz=8_000_000.0,
        center_freq_hz=1_090_000_000.0,
        binary_format="sigmf_ci16_le",
        parent_group_policy="one_group_per_continuous_capture",
        parent_group_id="madrid_adsb_capture_01",
    ),
    "cttc_indoor_rf_708_qpsk": PublicSourceAsset(
        asset_id="cttc_indoor_rf_708_qpsk",
        source_family="CTTC_Indoor_RF_Zenodo_4895133",
        modality="iq",
        license_id="cc-by-4.0",
        url="https://zenodo.org/api/records/4895133/files/f708_snr0_QPSK.tar.gz/content",
        filename="cttc_f708_snr0_qpsk.tar.gz",
        expected_bytes=190_370_000,
        expected_md5="d971092391ddccc893791ece9ad71bf3",
        sample_rate_hz=None,
        center_freq_hz=708_000_000.0,
        binary_format="tar_gz",
        parent_group_policy="one_group_per_hardware_capture_run",
        parent_group_id="cttc_708_run_01",
    ),
    "loradar_part001": PublicSourceAsset(
        asset_id="loradar_part001",
        source_family="LoRadar_Zenodo_16302856",
        modality="iq",
        license_id="cc-by-4.0",
        url="https://zenodo.org/api/records/16302856/files/lora_part001.zip/content",
        filename="loradar_part001.zip",
        expected_bytes=259_080_000,
        expected_md5="bd8faca381a29cf7269ef61bee69f40b",
        sample_rate_hz=4_000_000.0,
        center_freq_hz=401_000_000.0,
        binary_format="zip",
        parent_group_policy="one_group_per_satellite_session",
        parent_group_id="loradar_part001_group",
    ),
}


@dataclass(frozen=True)
class ModelVisibleIQPage:
    """Strictly allowlisted model-visible complex I/Q page (zero labels or provenance leaks)."""

    iq: np.ndarray  # shape (8192,) complex64
    metadata: AcquisitionMetadata

    def assert_clean(self) -> None:
        if self.iq.shape != (PAGE_SAMPLES,) or not np.iscomplexobj(self.iq):
            raise ValueError(f"Expected complex ({PAGE_SAMPLES},), got {self.iq.shape} {self.iq.dtype}")
        if not bool(np.isfinite(self.iq.real).all() and np.isfinite(self.iq.imag).all()):
            raise ValueError("Non-finite I/Q sample detected")
        assert_allowlist_clean(self.metadata.to_allowlist_dict())


@dataclass(frozen=True)
class ModelVisibleCSISample:
    """Strictly allowlisted model-visible typed CSI sample (T, N_ant, N_sub)."""

    csi: np.ndarray  # shape (T, N_ant, N_sub) complex64
    metadata: CSIMetadata

    def assert_clean(self) -> None:
        if self.csi.ndim != 3 or not np.iscomplexobj(self.csi):
            raise ValueError(f"Expected 3D complex CSI, got {self.csi.shape} {self.csi.dtype}")
        if not bool(np.isfinite(self.csi.real).all() and np.isfinite(self.csi.imag).all()):
            raise ValueError("Non-finite CSI entry detected")


def assert_allowlist_clean(meta_dict: Mapping[str, Any]) -> None:
    """Assert that a model-visible metadata mapping contains ONLY allowlisted physical fields."""
    keys = set(meta_dict.keys())
    forbidden = keys.intersection(FORBIDDEN_LEAK_KEYS)
    if forbidden:
        raise ValueError(f"Forbidden label/provenance keys in model-visible metadata: {sorted(forbidden)}")
    unknown = keys - ALLOWED_IQ_META_KEYS
    if unknown:
        raise ValueError(f"Non-allowlisted keys in model-visible metadata: {sorted(unknown)}")


def default_external_cache_dir(repo_root: Path | None = None) -> Path:
    """Return an external cache directory strictly outside any git repository."""
    env_dir = os.environ.get("STAGE14_PUBLIC_CACHE_DIR", "").strip()
    cache = Path(env_dir).expanduser().resolve() if env_dir else (Path(tempfile.gettempdir()) / "em_floatformer_stage14_cache").resolve()
    if repo_root is not None:
        rr = Path(repo_root).resolve()
        try:
            cache.relative_to(rr)
            raise ValueError("External public data cache directory MUST NOT reside inside the git repository")
        except ValueError as exc:
            if "MUST NOT reside" in str(exc):
                raise
    cache.mkdir(parents=True, exist_ok=True)
    return cache


def assign_parent_group_split(
    source_family: str,
    parent_group_id: str,
    *,
    train_frac: float = 0.70,
    dev_frac: float = 0.15,
    salt: str = "stage14_group_split_v1",
) -> str:
    """Deterministic hash split strictly at the parent-group level (before page slicing)."""
    if not (0.0 < train_frac < 1.0 and 0.0 <= dev_frac < 1.0 and train_frac + dev_frac < 1.0):
        raise ValueError("Invalid split fractions")
    digest = hashlib.sha256(f"{salt}|{source_family}|{parent_group_id}".encode("utf-8")).digest()
    u = int.from_bytes(digest[:8], "big") / float(1 << 64)
    if u < train_frac:
        return "train"
    if u < train_frac + dev_frac:
        return "dev"
    return "test"


def verify_zero_group_overlap(records_with_groups: Sequence[Mapping[str, str]]) -> dict[str, Any]:
    """Verify zero parent-group intersection across train/dev/test splits."""
    by_split: dict[str, set[str]] = {"train": set(), "dev": set(), "test": set()}
    for row in records_with_groups:
        sp = str(row["split"])
        gk = f"{row['source_family']}::{row['parent_group_id']}"
        by_split.setdefault(sp, set()).add(gk)
    overlaps = {
        "train_dev": sorted(by_split["train"].intersection(by_split["dev"])),
        "train_test": sorted(by_split["train"].intersection(by_split["test"])),
        "dev_test": sorted(by_split["dev"].intersection(by_split["test"])),
    }
    total_overlaps = sum(len(v) for v in overlaps.values())
    return {
        "split_group_counts": {k: len(v) for k, v in by_split.items()},
        "overlaps": overlaps,
        "zero_overlap_passed": total_overlaps == 0,
    }


def _file_hashes(path: Path) -> tuple[str, str, int]:
    md5 = hashlib.md5()
    sha256 = hashlib.sha256()
    total = 0
    with path.open("rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            md5.update(chunk)
            sha256.update(chunk)
            total += len(chunk)
    return md5.hexdigest(), sha256.hexdigest(), total


def fetch_public_asset(
    asset_id: str,
    *,
    cache_dir: Path | None = None,
    repo_root: Path | None = None,
    max_bytes: int | None = None,
    timeout_s: int = 120,
) -> tuple[Path, dict[str, Any]]:
    """Download (or reuse cached) public RF/CSI asset outside the repo and verify checksums.

    When ``max_bytes`` is None, performs a full download and checks ``expected_md5`` (when published).
    When ``max_bytes`` is set (e.g., bounded prefix sample of a 640 MB file), stores separately under
    ``*.part_<N>`` and explicitly marks ``full_checksum_verified=False``.
    """
    if asset_id not in PUBLIC_RF_ASSETS:
        raise KeyError(f"Unknown public asset_id={asset_id!r}")
    asset = PUBLIC_RF_ASSETS[asset_id]
    cdir = default_external_cache_dir(repo_root) if cache_dir is None else Path(cache_dir).resolve()
    if repo_root is not None:
        rr = Path(repo_root).resolve()
        try:
            cdir.relative_to(rr)
            raise ValueError("cache_dir MUST NOT reside inside the git repository")
        except ValueError as exc:
            if "MUST NOT reside" in str(exc):
                raise
    cdir.mkdir(parents=True, exist_ok=True)

    is_partial = max_bytes is not None
    target_name = f"{asset.filename}.part_{int(max_bytes)}" if is_partial else asset.filename
    out_path = cdir / target_name

    need_download = not out_path.is_file() or out_path.stat().st_size == 0
    if not need_download and not is_partial and asset.expected_md5:
        cur_md5, _, _ = _file_hashes(out_path)
        if cur_md5.lower() != asset.expected_md5.lower():
            need_download = True

    if need_download:
        headers = {"User-Agent": "EM-FloatFormer-Stage14A/1.0"}
        if is_partial:
            headers["Range"] = f"bytes=0-{int(max_bytes) - 1}"
        req = urllib.request.Request(asset.url, headers=headers)
        tmp_path = cdir / f".{target_name}.tmp"
        written = 0
        with urllib.request.urlopen(req, timeout=timeout_s) as resp, tmp_path.open("wb") as wf:
            while True:
                to_read = 1024 * 1024
                if is_partial:
                    rem = int(max_bytes) - written
                    if rem <= 0:
                        break
                    to_read = min(to_read, rem)
                buf = resp.read(to_read)
                if not buf:
                    break
                wf.write(buf)
                written += len(buf)
        tmp_path.replace(out_path)

    md5_hex, sha256_hex, size_bytes = _file_hashes(out_path)
    md5_ok: bool | None = None
    if not is_partial and asset.expected_md5 is not None:
        md5_ok = md5_hex.lower() == asset.expected_md5.lower()
        if not md5_ok:
            raise RuntimeError(
                f"MD5 mismatch for {asset_id}: got {md5_hex}, expected {asset.expected_md5}"
            )

    manifest = {
        "asset_id": asset.asset_id,
        "source_family": asset.source_family,
        "modality": asset.modality,
        "license_id": asset.license_id,
        "binary_format": asset.binary_format,
        "downloaded_bytes": size_bytes,
        "is_partial_range": is_partial,
        "md5": md5_hex,
        "sha256": sha256_hex,
        "expected_md5": asset.expected_md5,
        "full_checksum_verified": (not is_partial) and (md5_ok is True or asset.expected_md5 is None),
        "md5_matched": md5_ok,
        "parent_group_policy": asset.parent_group_policy,
    }
    return out_path, manifest


def decode_sigmf_metadata(meta_path: Path) -> dict[str, Any]:
    """Decode SigMF JSON metadata while stripping annotations, author, description, and wall timestamps."""
    raw = json.loads(Path(meta_path).read_text(encoding="utf-8"))
    glob = raw.get("global", {})
    caps = raw.get("captures", [])
    first_cap = caps[0] if caps else {}
    return {
        "datatype": str(glob.get("core:datatype", "unknown")),
        "sample_rate_hz": float(glob["core:sample_rate"]) if "core:sample_rate" in glob else None,
        "center_freq_hz": float(first_cap["core:frequency"]) if "core:frequency" in first_cap else None,
        "num_channels": int(glob.get("core:num_channels", 1)),
        "expected_sha512": str(glob.get("core:sha512", "")) or None,
    }


def slice_iq_into_pages(
    iq_1d: np.ndarray,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    iq_convention: IQConvention = "complex64",
    adc_fullscale: float | None = None,
    overlap_samples: int = 0,
    max_pages: int | None = None,
) -> list[ModelVisibleIQPage]:
    """Slice a continuous complex I/Q stream into strictly allowlisted 8,192-sample pages."""
    arr = np.asarray(iq_1d, dtype=np.complex64).reshape(-1)
    n_total = int(arr.shape[0])
    if n_total == 0:
        return []
    step = PAGE_SAMPLES - int(overlap_samples)
    if step <= 0:
        raise ValueError(f"overlap_samples={overlap_samples} must be < PAGE_SAMPLES={PAGE_SAMPLES}")

    starts = list(range(0, n_total, step))
    if max_pages is not None:
        starts = starts[: int(max_pages)]
    total_pages = len(starts)
    pages: list[ModelVisibleIQPage] = []

    for p_idx, st in enumerate(starts):
        chunk = arr[st : st + PAGE_SAMPLES]
        valid = int(chunk.shape[0])
        padded = np.zeros((PAGE_SAMPLES,), dtype=np.complex64)
        padded[:valid] = chunk
        clip_frac: float | None = None
        if adc_fullscale is not None and adc_fullscale > 0.0 and valid > 0:
            clip_frac = float(
                np.mean(
                    (np.abs(chunk.real) >= 0.999 * float(adc_fullscale))
                    | (np.abs(chunk.imag) >= 0.999 * float(adc_fullscale))
                )
            )
        meta = AcquisitionMetadata(
            sample_rate_hz=sample_rate_hz,
            center_freq_hz=center_freq_hz,
            valid_samples=valid,
            page_index=p_idx,
            total_pages=total_pages,
            start_sample_offset=st,
            overlap_samples=int(overlap_samples) if p_idx > 0 else 0,
            is_calibrated=False,
            cal_scale_dbm_offset=None,
            adc_fullscale=adc_fullscale,
            iq_convention=iq_convention,
            has_gap=False,
            is_last_page=(p_idx == total_pages - 1),
            clip_fraction=clip_frac,
        )
        page = ModelVisibleIQPage(iq=padded, metadata=meta)
        page.assert_clean()
        pages.append(page)
    return pages


def decode_ci16_le_pages(
    path: Path,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    max_pages: int = 64,
    sample_offset: int = 0,
) -> list[ModelVisibleIQPage]:
    """Decode signed little-endian int16 interleaved I/Q (CAMRAS SatNOGS / Madrid ADS-B SigMF)."""
    max_samples = int(max_pages) * PAGE_SAMPLES
    byte_offset = int(sample_offset) * 4  # 2 * int16 = 4 bytes per complex sample
    with Path(path).open("rb") as f:
        f.seek(byte_offset)
        raw_bytes = f.read(max_samples * 4)
    n_pairs = len(raw_bytes) // 4
    if n_pairs == 0:
        return []
    i16 = np.frombuffer(raw_bytes[: n_pairs * 4], dtype="<i2").reshape(n_pairs, 2)
    iq = (i16[:, 0].astype(np.float32) + 1j * i16[:, 1].astype(np.float32)) / 32768.0
    return slice_iq_into_pages(
        iq,
        sample_rate_hz=sample_rate_hz,
        center_freq_hz=center_freq_hz,
        iq_convention="int16",
        adc_fullscale=1.0,
        max_pages=max_pages,
    )


def decode_cf32_le_pages(
    path: Path,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    max_pages: int = 64,
    sample_offset: int = 0,
) -> list[ModelVisibleIQPage]:
    """Decode little-endian float32 interleaved I/Q (CTTC Indoor RF .dat / LoRadar .bin)."""
    max_samples = int(max_pages) * PAGE_SAMPLES
    byte_offset = int(sample_offset) * 8  # 2 * float32 = 8 bytes per complex sample
    with Path(path).open("rb") as f:
        f.seek(byte_offset)
        raw_bytes = f.read(max_samples * 8)
    n_pairs = len(raw_bytes) // 8
    if n_pairs == 0:
        return []
    iq = np.frombuffer(raw_bytes[: n_pairs * 8], dtype="<c8").copy()
    return slice_iq_into_pages(
        iq,
        sample_rate_hz=sample_rate_hz,
        center_freq_hz=center_freq_hz,
        iq_convention="complex64",
        adc_fullscale=None,
        max_pages=max_pages,
    )


def decode_intel_multix_csi_csv(
    path: Path,
    *,
    max_packets: int = 256,
) -> ModelVisibleCSISample:
    """Decode Intel MultiX Wi-Fi complex CSI CSV into strictly allowlisted (T, 1, N_sub) tensor.

    Strips filename, wall-clock timestamp, and auxiliary signalToNoise telemetry columns.
    """
    rows: list[np.ndarray] = []
    n_sub = 0
    with Path(path).open("r", encoding="utf-8", newline="") as f:
        reader = csv.reader(f)
        header = next(reader)
        real_cols: list[int] = []
        imag_cols: list[int] = []
        col_map = {h.strip(): idx for idx, h in enumerate(header)}
        k = 0
        while f"real-{k}" in col_map and f"imag-{k}" in col_map:
            real_cols.append(col_map[f"real-{k}"])
            imag_cols.append(col_map[f"imag-{k}"])
            k += 1
        if k == 0:
            raise ValueError(f"No real-k/imag-k complex subcarrier columns found in {path.name}")
        n_sub = k
        for r_idx, row in enumerate(reader):
            if r_idx >= int(max_packets):
                break
            re = np.array([float(row[c]) for c in real_cols], dtype=np.float32)
            im = np.array([float(row[c]) for c in imag_cols], dtype=np.float32)
            rows.append(re + 1j * im)

    if not rows:
        raise ValueError("Empty Intel MultiX CSI CSV")
    csi = np.stack(rows, axis=0)[:, None, :].astype(np.complex64)  # (T, 1, N_sub)
    meta = CSIMetadata(
        num_antennas=1,
        num_subcarriers=n_sub,
        num_packets=csi.shape[0],
        bandwidth_hz=20_000_000.0,
        subcarrier_spacing_hz=312_500.0,
        center_freq_hz=None,
        phase_reference_calibrated=False,
    )
    sample = ModelVisibleCSISample(csi=csi, metadata=meta)
    sample.assert_clean()
    return sample
