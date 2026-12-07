"""Public Open-Access RF I/Q & CSI Registry, Checksum Verifier, Decoders & Zero-Leak Allowlist (Stage 14A/M1).

Strict data-governance & anti-leakage guarantees:
  1. Raw public recordings are cached strictly OUTSIDE the git repository (refuses in-repo cache paths).
  2. Strict Model-Visible Allowlist: model-visible objects carry ONLY complex I/Q (or typed CSI)
     and allowlisted physical acquisition coordinates. Filenames, dataset names, activity/protocol
     labels, annotations, device IDs, and wall-clock timestamps are stripped programmatically.
  3. Parent-group splitting (recording / satellite overpass / capture session / physical device unit)
     is ALWAYS performed BEFORE slicing recordings into 8,192-sample pages.
  4. Contiguous overlapping I/Q slicing preserves parent total length, absolute ``start_sample_offset``,
     true ``is_last_page`` against the parent stream, and emits a trailing page only when it adds >= 1
     new valid sample.
"""
from __future__ import annotations

import csv
import hashlib
import io
import json
import math
import os
import re
import tarfile
import tempfile
import urllib.request
import zipfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

from .iq_frontend import AcquisitionMetadata, CSIMetadata, IQConvention, PAGE_SAMPLES

DEFAULT_PAGE_OVERLAP_SAMPLES: int = 1024
DEFAULT_PAGE_HOP_SAMPLES: int = PAGE_SAMPLES - DEFAULT_PAGE_OVERLAP_SAMPLES  # 7168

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
        "satellite",
        "obs_id",
        "observation_id",
        "device_make",
        "device_model",
        "fcc_id",
        "wireless_type",
        "snr",
        "spreading_factor",
        "notes",
    }
)

ALLOWED_IQ_META_KEYS: frozenset[str] = frozenset(AcquisitionMetadata().to_allowlist_dict().keys())
ALLOWED_CSI_META_KEYS: frozenset[str] = frozenset(CSIMetadata(1, 1, 1).to_allowlist_dict().keys())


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
    binary_format: str  # "csi_csv", "ci16_le", "sigmf_meta", "sigmf_ci16_le", "tar_gz", "tar_auto", "zip"
    parent_group_policy: str
    parent_group_id: str


# Verified CTTC Indoor RF Zenodo 4895133 runs: (asset_id, filename, expected_bytes, md5, center_freq_hz, parent_group_id)
CTTC_RUN_CATALOG: tuple[tuple[str, str, int, str, float, str], ...] = (
    ("cttc_indoor_rf_433_snr0_qpsk", "f433_snr0_QPSK.tar.gz", 193_721_020, "9cc2a791ef1b07977b5c43760a06bda8", 433_000_000.0, "cttc_433_snr0_qpsk"),
    ("cttc_indoor_rf_433_snr10_qpsk", "f433_snr10_QPSK.tar.gz", 199_205_337, "8e8fa8e8822eab62320a0baebb87e7c5", 433_000_000.0, "cttc_433_snr10_qpsk"),
    ("cttc_indoor_rf_433_snr20_qpsk", "f433_snr20_QPSK.tar.gz", 211_968_737, "8dbb0ce9f09b683de8dbc9dc76997b74", 433_000_000.0, "cttc_433_snr20_qpsk"),
    ("cttc_indoor_rf_433_snr0_gaussian", "f433_snr0_Gaussian.tar.gz", 194_512_955, "c8e850d08ec8f93e666ef44874b92591", 433_000_000.0, "cttc_433_snr0_gaussian"),
    ("cttc_indoor_rf_433_snr10_gaussian", "f433_snr10_Gaussian.tar.gz", 200_902_462, "b60de79537a050d737d34a2754be74f8", 433_000_000.0, "cttc_433_snr10_gaussian"),
    ("cttc_indoor_rf_433_snr20_gaussian", "f433_snr20_Gaussian.tar.gz", 214_414_543, "04cd7df1110562b213b0147809e0307e", 433_000_000.0, "cttc_433_snr20_gaussian"),
    ("cttc_indoor_rf_708_qpsk", "f708_snr0_QPSK.tar.gz", 190_371_348, "d971092391ddccc893791ece9ad71bf3", 708_000_000.0, "cttc_708_run_01"),
    ("cttc_indoor_rf_708_snr10_qpsk", "f708_snr10_QPSK.tar.gz", 198_519_362, "fe9ceeb85392f1476289214736640b1c", 708_000_000.0, "cttc_708_snr10_qpsk"),
    ("cttc_indoor_rf_708_snr20_qpsk", "f708_snr20_QPSK.tar.gz", 212_954_092, "afbd783156079f3ab2b1a33690540bad", 708_000_000.0, "cttc_708_snr20_qpsk"),
    ("cttc_indoor_rf_708_snr0_gaussian", "f708_snr0_Gaussian.tar.gz", 190_483_237, "e82581ff8bca3e5cec9e661b8f866372", 708_000_000.0, "cttc_708_snr0_gaussian"),
    ("cttc_indoor_rf_708_snr10_gaussian", "f708_snr10_Gaussian.tar.gz", 199_251_717, "8af3e544ce9a4877e1337da2430e25bb", 708_000_000.0, "cttc_708_snr10_gaussian"),
    ("cttc_indoor_rf_708_snr20_gaussian", "f708_snr20_Gaussian.tar.gz", 227_471_471, "3a27af64c82282c8e4a665d43877d042", 708_000_000.0, "cttc_708_snr20_gaussian"),
    ("cttc_indoor_rf_2450_snr0_qpsk", "f2450_snr0_QPSK.tar.gz", 191_552_426, "8ef953dfadfb7363d70924f79f4755bc", 2_450_000_000.0, "cttc_2450_snr0_qpsk"),
    ("cttc_indoor_rf_2450_snr10_qpsk", "f2450_snr10_QPSK.tar.gz", 197_835_355, "545e2f96b666200da371bb51726bb336", 2_450_000_000.0, "cttc_2450_snr10_qpsk"),
    ("cttc_indoor_rf_2450_snr20_qpsk", "f2450_snr20_QPSK.tar.gz", 211_697_276, "1df69db08519d130faff0857347930de", 2_450_000_000.0, "cttc_2450_snr20_qpsk"),
    ("cttc_indoor_rf_2450_snr0_gaussian", "f2450_snr0_Gaussian.tar.gz", 191_891_294, "bec1e4b91e1d73b51c87c65305c77bd2", 2_450_000_000.0, "cttc_2450_snr0_gaussian"),
    ("cttc_indoor_rf_2450_snr10_gaussian", "f2450_snr10_Gaussian.tar.gz", 202_786_520, "995999973b92d011abdecd3d808d825c", 2_450_000_000.0, "cttc_2450_snr10_gaussian"),
    ("cttc_indoor_rf_2450_snr20_gaussian", "f2450_snr20_Gaussian.tar.gz", 215_684_252, "5baf8ea6efc45da74f5d27ac95761391", 2_450_000_000.0, "cttc_2450_snr20_gaussian"),
)

# Verified LoRadar Zenodo 16302856 archive parts: (asset_id, zip_filename, expected_bytes, md5)
# NOTE: Dual representation pending physical archive-member verification before M4 lock:
#   - PUBLIC_RF_ASSETS registers these 18 zip archive parts (16 train / 1 dev / 1 test).
#   - LORADAR_SESSION_IDS lists 181 nominal session IDs (121 train / 22 dev / 38 test).
# Physical archive-member-to-session/transmission mapping across zip parts is NOT yet verified
# on downloaded archives; do not assume unverified 1:1 or cross-part mappings before M4 lock.
LORADAR_PART_CATALOG: tuple[tuple[str, str, int, str], ...] = (
    ("loradar_part001", "lora_part001.zip", 259_075_952, "bd8faca381a29cf7269ef61bee69f40b"),
    ("loradar_part002", "lora_part002.zip", 491_745_518, "8f484a7a07d11c16309bf92b04539825"),
    ("loradar_part003", "lora_part003.zip", 377_067_158, "755e1710992c252655f8326595c52ba4"),
    ("loradar_part004", "lora_part004.zip", 656_724_438, "c8493be44c905a42daa9da0fce16b458"),
    ("loradar_part005", "lora_part005.zip", 909_475_879, "c4dcf198d44e2581a9eca0547a57a9c7"),
    ("loradar_part006", "lora_part006.zip", 1_101_617_968, "3733fd3eb5f24c5257f46b2726c5ffd8"),
    ("loradar_part007", "lora_part007.zip", 1_339_088_812, "f21480ff542eab21f7f026aa7db9ed3d"),
    ("loradar_part008", "lora_part008.zip", 1_416_252_972, "64e43b65f66ffd19f73883d85343bd25"),
    ("loradar_part009", "lora_part009.zip", 1_140_552_837, "d835973c613084b5040b05cb2e489b0b"),
    ("loradar_part010", "lora_part010.zip", 1_579_432_318, "e1a8ecd27d1237d59b218783fc5c17f9"),
    ("loradar_part011", "lora_part011.zip", 1_034_755_214, "1f4f3580419bafa83362ae7c1c218dd5"),
    ("loradar_part012", "lora_part012.zip", 1_920_257_068, "d7a92d8ada46a689b47b8ebce6c82198"),
    ("loradar_part013", "lora_part013.zip", 1_611_160_368, "3680b76abdaeba9e6f3fb83371d47791"),
    ("loradar_part014", "lora_part014.zip", 1_795_140_278, "c4b8b32eb616cc02f32491e5d67b895e"),
    ("loradar_part015", "lora_part015.zip", 1_286_677_651, "0dc4d87a8f58ad596dc02f404f7fb942"),
    ("loradar_part016", "lora_part016.zip", 1_999_244_884, "f8cd5d4574bd3d214ae0f4e8e8f4856e"),
    ("loradar_part017", "lora_part017.zip", 2_198_367_788, "1787fa8cdc5a294048207349355a0194"),
    ("loradar_part018", "lora_part018.zip", 1_964_757_492, "1aa6243bbc17ed42910ec396dc75de00"),
)
# Nominal 181 LoRadar session IDs (pending physical archive-member verification across the 18 zip parts before M4 lock).
LORADAR_SESSION_IDS: tuple[str, ...] = tuple(f"loradar_session_{k:03d}" for k in range(1, 182))

# All 417 verified 'good' .raw overpasses from https://data.camras.nl/satnogs/
# NOTE: obs_id and UTC timestamp stay strictly in this provenance catalog; never exposed to model-visible AcquisitionMetadata.
CAMRAS_OVERPASS_CATALOG: tuple[tuple[str, str], ...] = (
    ("5356058", "2022-01-24T21:20:06Z"),
    ("7883687", "2023-07-18T14:57:05Z"),
    ("9614528", "2024-05-30T12:32:21Z"),
    ("12511021", "2025-10-06T09:07:43Z"),
    ("5314522", "2022-01-17T15:16:24Z"),
    ("7911664", "2023-07-24T12:17:49Z"),
    ("6268445", "2022-07-27T18:20:39Z"),
    ("5959009", "2022-05-20T00:47:29Z"),
    ("5407285", "2022-02-03T17:26:17Z"),
    ("9614529", "2024-05-30T12:32:21Z"),
    ("6291503", "2022-08-03T09:55:00Z"),
    ("6216483", "2022-07-14T11:26:00Z"),
    ("13481416", "2026-02-26T11:47:59Z"),
    ("13357886", "2026-02-08T11:48:00Z"),
    ("5813870", "2022-04-19T15:28:31Z"),
    ("8589917", "2023-11-26T13:07:12Z"),
    ("4554491", "2021-08-11T10:13:15Z"),
    ("5331013", "2022-01-20T14:30:20Z"),
    ("5606045", "2022-03-11T14:43:30Z"),
    ("8490962", "2023-11-10T15:04:49Z"),
    ("13673447", "2026-03-27T09:22:09Z"),
    ("9850315", "2024-07-12T19:04:52Z"),
    ("9808940", "2024-07-07T07:32:18Z"),
    ("9053845", "2024-02-17T12:53:53Z"),
    ("8589916", "2023-11-26T11:31:08Z"),
    ("6284801", "2022-08-01T12:41:00Z"),
    ("4610240", "2021-08-21T09:59:51Z"),
    ("14369698", "2026-06-24T09:03:06Z"),
    ("10138296", "2024-08-29T14:35:24Z"),
    ("9305704", "2024-04-03T14:48:31Z"),
    ("5309816", "2022-01-18T10:13:35Z"),
    ("6180470", "2022-07-06T10:19:26Z"),
    ("7926000", "2023-07-27T14:54:00Z"),
    ("7958737", "2023-08-03T15:11:21Z"),
    ("12839477", "2025-11-30T12:02:38Z"),
    ("6357757", "2022-08-19T15:44:19Z"),
    ("8239309", "2023-09-27T11:02:57Z"),
    ("7916371", "2023-07-25T12:07:05Z"),
    ("12579358", "2025-10-17T10:38:34Z"),
    ("13261966", "2026-01-22T12:18:13Z"),
    ("6326475", "2022-08-12T13:46:52Z"),
    ("489235", "2019-02-22T12:31:29Z"),
    ("5417072", "2022-02-05T10:37:36Z"),
    ("12512778", "2025-10-06T15:32:30Z"),
    ("7974180", "2023-08-06T14:37:35Z"),
    ("8233284", "2023-09-26T07:09:08Z"),
    ("9849563", "2024-07-12T14:24:00Z"),
    ("9849564", "2024-07-12T14:24:00Z"),
    ("5417073", "2022-02-05T10:37:36Z"),
    ("544547", "2019-03-19T20:13:40Z"),
    ("6706114", "2022-11-06T10:13:49Z"),
    ("13261965", "2026-01-22T12:18:13Z"),
    ("8022233", "2023-08-16T14:18:42Z"),
    ("5540418", "2022-02-27T10:14:44Z"),
    ("12780583", "2025-11-21T14:52:49Z"),
    ("12780582", "2025-11-21T14:52:49Z"),
    ("13674637", "2026-03-27T13:05:28Z"),
    ("9054464", "2024-02-17T14:27:52Z"),
    ("13009023", "2025-12-19T09:03:53Z"),
    ("5316592", "2022-01-17T23:07:20Z"),
    ("13339371", "2026-02-05T07:08:49Z"),
    ("9908596", "2024-07-21T18:36:22Z"),
    ("5337808", "2022-01-21T21:39:00Z"),
    ("6040601", "2022-06-05T11:28:41Z"),
    ("7920847", "2023-07-26T11:56:21Z"),
    ("8018207", "2023-08-15T14:30:11Z"),
    ("10211042", "2024-09-09T13:18:57Z"),
    ("9054465", "2024-02-17T14:27:52Z"),
    ("8271524", "2023-10-03T14:06:40Z"),
    ("6365643", "2022-08-21T07:55:00Z"),
    ("4554304", "2021-08-10T19:37:34Z"),
    ("6621844", "2022-10-16T17:52:18Z"),
    ("6511229", "2022-09-22T15:16:23Z"),
    ("5425522", "2022-02-06T19:38:49Z"),
    ("12803483", "2025-11-25T12:26:15Z"),
    ("489123", "2019-02-22T12:13:57Z"),
    ("4554483", "2021-08-10T19:55:24Z"),
    ("10648017", "2024-11-24T13:23:45Z"),
    ("8413438", "2023-10-28T19:00:13Z"),
    ("5408034", "2022-02-03T15:39:01Z"),
    ("9142946", "2024-03-04T15:53:56Z"),
    ("13500061", "2026-03-01T12:29:30Z"),
    ("12512779", "2025-10-06T15:32:30Z"),
    ("5331615", "2022-01-21T09:42:56Z"),
    ("1452119", "2019-12-28T20:03:28Z"),
    ("14860326", "2026-08-23T10:23:10Z"),
    ("5403447", "2022-02-03T09:38:50Z"),
    ("9557266", "2024-05-19T13:50:49Z"),
    ("9888461", "2024-07-17T19:57:48Z"),
    ("14369705", "2026-06-24T09:03:06Z"),
    ("13406959", "2026-02-15T09:03:37Z"),
    ("8845554", "2024-01-08T09:16:28Z"),
    ("5414831", "2022-02-04T20:02:46Z"),
    ("5411868", "2022-02-04T10:48:42Z"),
    ("5624718", "2022-03-15T21:22:51Z"),
    ("9402443", "2024-04-21T10:31:28Z"),
    ("11022424", "2025-01-31T13:23:41Z"),
    ("7945432", "2023-07-31T14:09:45Z"),
    ("6197273", "2022-07-10T10:20:29Z"),
    ("9053844", "2024-02-17T12:53:53Z"),
    ("12879282", "2025-12-05T09:59:45Z"),
    ("5309210", "2022-01-16T14:14:02Z"),
    ("12620261", "2025-10-25T08:11:19Z"),
    ("1452120", "2019-12-28T20:26:13Z"),
    ("7937994", "2023-07-30T14:20:50Z"),
    ("5412239", "2022-02-04T10:48:42Z"),
    ("5119906", "2021-12-08T20:49:40Z"),
    ("10138297", "2024-08-29T14:35:24Z"),
    ("9402444", "2024-04-21T10:31:28Z"),
    ("6357042", "2022-08-19T15:23:18Z"),
    ("8496507", "2023-11-11T14:35:30Z"),
    ("13364516", "2026-02-09T07:05:25Z"),
    ("13365320", "2026-02-09T11:45:10Z"),
    ("8413437", "2023-10-28T19:00:13Z"),
    ("9315808", "2024-04-05T13:33:27Z"),
    ("9137202", "2024-03-03T14:35:36Z"),
    ("6291502", "2022-08-03T09:42:00Z"),
    ("489073", "2019-02-22T12:00:53Z"),
    ("14676726", "2026-08-02T12:17:12Z"),
    ("5119573", "2021-12-08T20:17:24Z"),
    ("5402784", "2022-02-02T17:57:01Z"),
    ("9850318", "2024-07-12T19:33:49Z"),
    ("7997846", "2023-08-11T09:17:54Z"),
    ("8007422", "2023-08-13T11:44:48Z"),
    ("14310914", "2026-06-15T12:35:11Z"),
    ("7881183", "2023-07-18T11:48:36Z"),
    ("5814635", "2022-04-19T11:18:25Z"),
    ("13015959", "2025-12-20T09:32:24Z"),
    ("9401838", "2024-04-21T08:54:47Z"),
    ("9888459", "2024-07-17T19:27:34Z"),
    ("8830268", "2024-01-05T12:52:09Z"),
    ("10301651", "2024-09-25T08:54:20Z"),
    ("10294873", "2024-09-24T08:07:30Z"),
    ("9557267", "2024-05-19T13:50:49Z"),
    ("8271523", "2023-10-03T14:06:40Z"),
    ("12511720", "2025-10-06T10:43:07Z"),
    ("6462388", "2022-09-12T12:10:06Z"),
    ("8239310", "2023-09-27T11:02:57Z"),
    ("14310915", "2026-06-15T12:35:11Z"),
    ("8589919", "2023-11-26T13:07:12Z"),
    ("1600136", "2020-01-26T19:44:38Z"),
    ("9136966", "2024-03-03T13:01:36Z"),
    ("13406961", "2026-02-15T09:03:37Z"),
    ("6365642", "2022-08-21T07:42:00Z"),
    ("5325782", "2022-01-19T11:36:23Z"),
    ("5816510", "2022-04-20T08:58:55Z"),
    ("13173314", "2026-01-09T18:25:24Z"),
    ("392786", "2019-01-03T08:53:59Z"),
    ("8589920", "2023-11-26T12:27:03Z"),
    ("6065401", "2022-06-10T15:59:11Z"),
    ("8490961", "2023-11-10T15:04:49Z"),
    ("7949395", "2023-08-01T12:24:28Z"),
    ("12803482", "2025-11-25T12:26:15Z"),
    ("12389866", "2025-09-16T15:00:06Z"),
    ("14622143", "2026-07-26T13:29:43Z"),
    ("9137201", "2024-03-03T14:35:36Z"),
    ("5551740", "2022-03-01T20:27:30Z"),
    ("9362547", "2024-04-14T14:14:01Z"),
    ("8255268", "2023-09-30T14:45:16Z"),
    ("13009022", "2025-12-19T09:03:53Z"),
    ("13015958", "2025-12-20T09:32:24Z"),
    ("9593353", "2024-05-26T12:36:16Z"),
    ("7978414", "2023-08-07T14:26:18Z"),
    ("14676725", "2026-08-02T12:17:12Z"),
    ("5335889", "2022-01-21T14:40:12Z"),
    ("7929790", "2023-07-28T07:03:50Z"),
    ("13168692", "2026-01-08T19:38:27Z"),
    ("9262533", "2024-03-26T14:39:29Z"),
    ("6215697", "2022-07-14T07:59:32Z"),
    ("7002403", "2023-01-09T06:29:31Z"),
    ("10883261", "2025-01-05T13:13:22Z"),
    ("12898583", "2025-12-07T09:27:43Z"),
    ("9669165", "2024-06-09T13:05:16Z"),
    ("8171841", "2023-09-14T11:46:52Z"),
    ("5347194", "2022-01-23T15:15:37Z"),
    ("12817180", "2025-11-27T11:58:23Z"),
    ("7698675", "2023-06-11T19:12:57Z"),
    ("5376644", "2022-01-29T04:03:28Z"),
    ("10211043", "2024-09-09T13:18:57Z"),
    ("8496508", "2023-11-11T14:15:55Z"),
    ("6455425", "2022-09-11T07:41:56Z"),
    ("9816125", "2024-07-08T07:14:58Z"),
    ("9808937", "2024-07-07T07:32:18Z"),
    ("7953324", "2023-08-02T12:13:30Z"),
    ("544541", "2019-03-19T18:43:11Z"),
    ("8080293", "2023-08-27T15:20:46Z"),
    ("8496509", "2023-11-11T14:35:30Z"),
    ("5351371", "2022-01-24T05:17:17Z"),
    ("12898582", "2025-12-07T09:27:43Z"),
    ("7998352", "2023-08-11T10:49:49Z"),
    ("8589918", "2023-11-26T11:31:08Z"),
    ("13196105", "2026-01-12T11:50:56Z"),
    ("4874636", "2021-10-17T15:13:37Z"),
    ("9850316", "2024-07-12T19:04:52Z"),
    ("14339864", "2026-06-20T10:37:27Z"),
    ("532774", "2019-03-12T23:24:08Z"),
    ("7877553", "2023-07-17T11:59:07Z"),
    ("7898000", "2023-07-21T12:50:05Z"),
    ("8080292", "2023-08-27T15:06:20Z"),
    ("9912757", "2024-07-22T12:58:54Z"),
    ("9362546", "2024-04-14T14:14:01Z"),
    ("1595349", "2020-01-25T19:36:34Z"),
    ("6490453", "2022-09-18T11:15:12Z"),
    ("5409715", "2022-02-03T21:34:31Z"),
    ("7997847", "2023-08-11T12:07:06Z"),
    ("12890310", "2025-12-06T12:29:01Z"),
    ("9362631", "2024-04-14T14:27:15Z"),
    ("9143247", "2024-03-05T12:15:36Z"),
    ("1600137", "2020-01-26T20:15:26Z"),
    ("8074426", "2023-08-26T12:23:22Z"),
    ("7492457", "2023-04-30T11:23:19Z"),
    ("12817181", "2025-11-27T11:58:23Z"),
    ("8589923", "2023-11-26T14:01:00Z"),
    ("13607474", "2026-03-17T16:48:30Z"),
    ("7698674", "2023-06-11T17:35:48Z"),
    ("8851069", "2024-01-09T11:24:55Z"),
    ("6406981", "2022-08-31T10:42:06Z"),
    ("7983179", "2023-08-08T12:40:39Z"),
    ("12879281", "2025-12-05T09:59:45Z"),
    ("9320024", "2024-04-06T12:33:28Z"),
    ("7985031", "2023-08-09T09:05:57Z"),
    ("9908595", "2024-07-21T18:36:22Z"),
    ("13500256", "2026-03-01T12:29:30Z"),
    ("6215698", "2022-07-14T08:12:02Z"),
    ("392832", "2019-01-03T09:16:38Z"),
    ("6215608", "2022-07-14T07:34:32Z"),
    ("9388632", "2024-04-19T05:47:09Z"),
    ("6389690", "2022-08-27T09:08:24Z"),
    ("6221405", "2022-07-15T18:10:14Z"),
    ("8074427", "2023-08-26T12:35:27Z"),
    ("8484599", "2023-11-09T15:04:56Z"),
    ("5982740", "2022-05-24T09:22:38Z"),
    ("13364515", "2026-02-09T07:05:25Z"),
    ("392785", "2019-01-03T08:36:19Z"),
    ("9861706", "2024-07-13T19:38:41Z"),
    ("9906884", "2024-07-21T13:36:27Z"),
    ("489075", "2019-02-22T11:55:52Z"),
    ("6125687", "2022-06-24T10:19:22Z"),
    ("4627444", "2021-08-24T10:35:26Z"),
    ("8413742", "2023-10-28T20:37:08Z"),
    ("8249143", "2023-09-29T07:59:34Z"),
    ("9512972", "2024-05-11T12:17:57Z"),
    ("7987541", "2023-08-09T12:29:27Z"),
    ("5858081", "2022-04-28T04:43:14Z"),
    ("6215607", "2022-07-14T07:21:32Z"),
    ("9305703", "2024-04-03T14:48:31Z"),
    ("8154103", "2023-09-11T09:28:34Z"),
    ("8107338", "2023-09-01T12:47:12Z"),
    ("6216482", "2022-07-14T11:13:00Z"),
    ("9389747", "2024-04-19T10:36:16Z"),
    ("6215696", "2022-07-14T07:47:02Z"),
    ("5833676", "2022-04-23T09:45:19Z"),
    ("5293127", "2022-01-14T10:20:46Z"),
    ("7513111", "2023-05-04T10:39:55Z"),
    ("6221403", "2022-07-15T17:45:14Z"),
    ("8349474", "2023-10-17T19:28:53Z"),
    ("9669164", "2024-06-09T13:05:16Z"),
    ("5420420", "2022-02-06T09:54:11Z"),
    ("8589922", "2023-11-26T12:27:03Z"),
    ("13415454", "2026-02-16T07:03:15Z"),
    ("6969073", "2023-01-03T08:39:08Z"),
    ("9906883", "2024-07-21T13:36:27Z"),
    ("6116819", "2022-06-22T11:08:07Z"),
    ("8426630", "2023-10-30T23:31:09Z"),
    ("13534521", "2026-03-06T11:56:37Z"),
    ("9389746", "2024-04-19T10:36:16Z"),
    ("9136956", "2024-03-03T13:01:36Z"),
    ("4554490", "2021-08-11T10:13:15Z"),
    ("11022423", "2025-01-31T13:23:41Z"),
    ("12511719", "2025-10-06T10:43:07Z"),
    ("5335890", "2022-01-21T11:03:45Z"),
    ("9655628", "2024-06-06T14:20:07Z"),
    ("6521183", "2022-09-25T08:15:52Z"),
    ("6278536", "2022-07-30T17:33:02Z"),
    ("9362630", "2024-04-14T14:27:15Z"),
    ("6221411", "2022-07-15T18:35:14Z"),
    ("14646449", "2026-07-29T12:18:11Z"),
    ("9841326", "2024-07-11T19:28:51Z"),
    ("13218955", "2026-01-15T17:11:56Z"),
    ("12774765", "2025-11-20T15:52:47Z"),
    ("5333619", "2022-01-21T07:33:15Z"),
    ("5748552", "2022-04-07T09:23:17Z"),
    ("7944806", "2023-07-31T12:35:26Z"),
    ("9816124", "2024-07-08T07:14:58Z"),
    ("9320025", "2024-04-06T12:33:28Z"),
    ("7988001", "2023-08-09T14:03:42Z"),
    ("14842283", "2026-08-21T11:11:38Z"),
    ("5389380", "2022-01-31T08:06:59Z"),
    ("5595980", "2022-03-09T15:28:20Z"),
    ("9841327", "2024-07-11T19:28:51Z"),
    ("7983500", "2023-08-08T14:15:01Z"),
    ("7949947", "2023-08-01T13:58:40Z"),
    ("10963519", "2025-01-21T13:46:05Z"),
    ("7492274", "2023-04-30T08:39:54Z"),
    ("12848679", "2025-12-01T11:31:14Z"),
    ("14646450", "2026-07-29T12:18:11Z"),
    ("9728110", "2024-06-21T12:41:22Z"),
    ("9555345", "2024-05-19T12:17:46Z"),
    ("5525352", "2022-02-24T06:18:46Z"),
    ("12774766", "2025-11-20T15:52:47Z"),
    ("10736394", "2024-12-09T07:57:05Z"),
    ("7893737", "2023-07-20T14:35:25Z"),
    ("12389865", "2025-09-16T15:00:06Z"),
    ("9555344", "2024-05-19T12:17:46Z"),
    ("12839474", "2025-11-30T11:46:08Z"),
    ("13391234", "2026-02-13T09:39:11Z"),
    ("7492307", "2023-04-30T09:19:39Z"),
    ("14860327", "2026-08-23T10:23:10Z"),
    ("9131748", "2024-03-02T14:54:59Z"),
    ("8574437", "2023-11-23T10:48:40Z"),
    ("14842282", "2026-08-21T11:11:38Z"),
    ("13173313", "2026-01-09T18:25:24Z"),
    ("5445992", "2022-02-10T12:20:33Z"),
    ("9850317", "2024-07-12T19:33:49Z"),
    ("7965421", "2023-08-04T19:21:20Z"),
    ("5425518", "2022-02-06T19:38:49Z"),
    ("8490963", "2023-11-10T14:50:14Z"),
    ("13365321", "2026-02-09T11:45:10Z"),
    ("12511022", "2025-10-06T09:07:43Z"),
    ("8574438", "2023-11-23T10:48:40Z"),
    ("6516966", "2022-09-23T19:51:12Z"),
    ("6357041", "2022-08-19T15:10:18Z"),
    ("4610348", "2021-08-21T09:59:51Z"),
    ("9512973", "2024-05-11T12:17:57Z"),
    ("13635374", "2026-03-21T15:19:32Z"),
    ("12512296", "2025-10-06T13:55:49Z"),
    ("7881204", "2023-07-18T10:21:24Z"),
    ("8349475", "2023-10-17T19:28:53Z"),
    ("8490964", "2023-11-10T14:50:14Z"),
    ("9141575", "2024-03-04T15:53:56Z"),
    ("6723288", "2022-11-10T11:39:16Z"),
    ("12729258", "2025-11-12T19:01:30Z"),
    ("7978237", "2023-08-07T12:51:49Z"),
    ("8153184", "2023-09-10T14:08:47Z"),
    ("9888462", "2024-07-17T19:57:48Z"),
    ("12848680", "2025-12-01T11:31:14Z"),
    ("13415455", "2026-02-16T07:03:15Z"),
    ("8740899", "2023-12-19T14:19:52Z"),
    ("13674636", "2026-03-27T13:05:28Z"),
    ("7958367", "2023-08-03T12:02:32Z"),
    ("9888458", "2024-07-17T19:27:34Z"),
    ("10736393", "2024-12-09T07:57:05Z"),
    ("12579357", "2025-10-17T10:38:34Z"),
    ("8610279", "2023-11-28T15:05:11Z"),
    ("5502396", "2022-02-20T14:45:39Z"),
    ("7936154", "2023-07-29T12:57:21Z"),
    ("13391235", "2026-02-13T09:39:11Z"),
    ("8496506", "2023-11-11T14:15:55Z"),
    ("12512297", "2025-10-06T13:55:49Z"),
    ("8845555", "2024-01-08T09:16:28Z"),
    ("12839478", "2025-11-30T12:02:38Z"),
    ("13168691", "2026-01-08T19:38:27Z"),
    ("5356012", "2022-01-24T20:55:13Z"),
    ("8233280", "2023-09-26T07:09:08Z"),
    ("8017411", "2023-08-15T12:55:40Z"),
    ("9148656", "2024-03-05T12:15:36Z"),
    ("5481804", "2022-02-16T11:04:55Z"),
    ("13357887", "2026-02-08T11:48:00Z"),
    ("7675908", "2023-06-06T14:14:13Z"),
    ("9778771", "2024-07-01T14:35:22Z"),
    ("5420419", "2022-02-06T09:54:11Z"),
    ("7954700", "2023-08-02T15:22:36Z"),
    ("1595348", "2020-01-25T19:58:15Z"),
    ("5310614", "2022-01-16T19:53:27Z"),
    ("12729259", "2025-11-12T19:01:30Z"),
    ("8851068", "2024-01-09T11:24:55Z"),
    ("7000706", "2023-01-08T14:28:17Z"),
    ("13262854", "2026-01-22T19:08:20Z"),
    ("8249144", "2023-09-29T07:59:34Z"),
    ("14622142", "2026-07-26T13:29:43Z"),
    ("8255267", "2023-09-30T14:45:16Z"),
    ("12620260", "2025-10-25T08:11:19Z"),
    ("1452356", "2019-12-28T21:15:47Z"),
    ("9861705", "2024-07-13T19:38:41Z"),
    ("14339865", "2026-06-20T10:37:27Z"),
    ("9131749", "2024-03-02T14:54:59Z"),
    ("9388631", "2024-04-19T05:47:09Z"),
    ("14167714", "2026-05-26T13:51:05Z"),
    ("7690376", "2023-06-09T18:49:56Z"),
    ("9728109", "2024-06-21T12:41:22Z"),
    ("6472852", "2022-09-15T09:16:19Z"),
    ("7931808", "2023-07-28T14:42:57Z"),
    ("13673448", "2026-03-27T09:22:09Z"),
    ("9778772", "2024-07-01T14:35:22Z"),
    ("9593352", "2024-05-26T12:36:16Z"),
    ("5414830", "2022-02-04T20:02:46Z"),
    ("13196106", "2026-01-12T11:50:56Z"),
    ("5156621", "2021-12-16T17:24:58Z"),
    ("13262853", "2026-01-22T19:08:20Z"),
    ("10963520", "2025-01-21T13:46:05Z"),
    ("9903460", "2024-07-20T16:51:18Z"),
    ("6346105", "2022-08-17T11:42:57Z"),
    ("13481417", "2026-02-26T11:47:59Z"),
    ("11346110", "2025-04-03T09:14:06Z"),
    ("6221410", "2022-07-15T18:22:44Z"),
    ("489241", "2019-02-22T12:44:44Z"),
    ("13534522", "2026-03-06T11:56:37Z"),
    ("9903459", "2024-07-20T16:51:18Z"),
    ("8426631", "2023-10-30T23:31:09Z"),
    ("7737449", "2023-06-19T19:05:44Z"),
    ("13218956", "2026-01-15T17:11:56Z"),
    ("9315809", "2024-04-05T13:33:27Z"),
    ("5321215", "2022-01-18T17:29:23Z"),
    ("8413741", "2023-10-28T20:37:08Z"),
    ("1567220", "2020-01-20T11:14:32Z"),
    ("6710153", "2022-11-07T11:22:42Z"),
    ("10883262", "2025-01-05T13:13:22Z"),
    ("8589921", "2023-11-26T14:01:00Z"),
    ("10301639", "2024-09-25T08:54:20Z"),
    ("9912758", "2024-07-22T12:58:54Z"),
    ("1452111", "2019-12-28T19:45:43Z"),
    ("7940653", "2023-07-30T12:46:24Z"),
    ("13339370", "2026-02-05T07:08:49Z"),
    ("13607473", "2026-03-17T16:48:30Z"),
    ("10648100", "2024-11-24T13:23:45Z"),
    ("9397817", "2024-04-21T08:54:48Z"),
    ("6042366", "2022-06-05T14:43:35Z"),
)


# Historical CAMRAS observation IDs touched in Stage 14A (7883687) and Stage 15 Pilot M3A anchor_data_audit.
# All UTC clusters containing any of these 16 obs IDs (15 UTC clusters / 21 obs IDs, including
# 2021-08-11T10:13:15Z containing exposed 4554491 and legacy-test 4554490) are pinned to "train"
# and strictly excluded from dev/test and confirmatory M4 field evaluation.
CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS: frozenset[str] = frozenset(
    {
        "4554491",
        "5331013",
        "5356058",
        "5407285",
        "5813870",
        "5959009",
        "6216483",
        "6268445",
        "6291503",
        "7883687",
        "8589917",
        "9614528",
        "9614529",
        "12511021",
        "13357886",
        "13481416",
    }
)


def _sha256_parent_group_split(
    source_family: str,
    parent_group_id: str,
    *,
    train_frac: float = 0.70,
    dev_frac: float = 0.15,
    salt: str = "stage14_group_split_v1",
) -> str:
    """Pure SHA-256 hash split strictly at the parent-group level (no policy overrides)."""
    if not (0.0 < train_frac < 1.0 and 0.0 <= dev_frac < 1.0 and train_frac + dev_frac < 1.0):
        raise ValueError("Invalid split fractions")
    digest = hashlib.sha256(f"{salt}|{source_family}|{parent_group_id}".encode("utf-8")).digest()
    u = int.from_bytes(digest[:8], "big") / float(1 << 64)
    if u < train_frac:
        return "train"
    if u < train_frac + dev_frac:
        return "dev"
    return "test"


def _build_camras_utc_cluster_index() -> dict[str, Any]:
    """Group CAMRAS_OVERPASS_CATALOG by UTC start timestamp and derive conservative cluster splits."""
    utc_to_members: dict[str, list[tuple[str, str]]] = {}
    all_obs_ids: set[str] = set()
    for obs_id, utc_str in CAMRAS_OVERPASS_CATALOG:
        all_obs_ids.add(obs_id)
        legacy_sp = _sha256_parent_group_split("CAMRAS_SatNOGS_Archive", f"camras_overpass_{obs_id}")
        utc_to_members.setdefault(utc_str, []).append((obs_id, legacy_sp))

    missing_exposed = sorted(CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS - all_obs_ids)
    if missing_exposed:
        raise RuntimeError(f"CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS missing from catalog: {missing_exposed}")

    utc_to_obs: dict[str, tuple[str, ...]] = {}
    utc_to_split: dict[str, str] = {}
    utc_to_legacy_splits: dict[str, frozenset[str]] = {}
    exposed_utcs: set[str] = set()
    test_conflict_utcs: set[str] = set()
    composition_counts: dict[str, int] = {
        "train_only": 0,
        "dev_only": 0,
        "test_only": 0,
        "test_train": 0,
        "test_dev": 0,
        "dev_train": 0,
        "test_train_dev": 0,
    }
    cluster_split_counts: dict[str, int] = {"train": 0, "dev": 0, "test": 0}
    obs_split_counts: dict[str, int] = {"train": 0, "dev": 0, "test": 0}

    for utc_str in sorted(utc_to_members):
        members = sorted(utc_to_members[utc_str], key=lambda item: (int(item[0]), item[0]))
        obs_tuple = tuple(oid for oid, _ in members)
        leg_set = frozenset(sp for _, sp in members)
        utc_to_obs[utc_str] = obs_tuple
        utc_to_legacy_splits[utc_str] = leg_set

        is_exposed = any(oid in CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS for oid in obs_tuple)
        if is_exposed:
            exposed_utcs.add(utc_str)

        if leg_set == frozenset({"train"}):
            composition_counts["train_only"] += 1
        elif leg_set == frozenset({"dev"}):
            composition_counts["dev_only"] += 1
        elif leg_set == frozenset({"test"}):
            composition_counts["test_only"] += 1
        elif leg_set == frozenset({"test", "train"}):
            composition_counts["test_train"] += 1
            test_conflict_utcs.add(utc_str)
        elif leg_set == frozenset({"test", "dev"}):
            composition_counts["test_dev"] += 1
            test_conflict_utcs.add(utc_str)
        elif leg_set == frozenset({"dev", "train"}):
            composition_counts["dev_train"] += 1
        else:
            composition_counts["test_train_dev"] += 1
            test_conflict_utcs.add(utc_str)

        # Conservative UTC cluster split rule:
        #   1. Exposed to Stage 14A/M3A OR any member legacy "train" -> "train"
        #   2. Else any member legacy "dev" -> "dev"
        #   3. Else (unanimous legacy "test" AND zero historical exposure) -> "test"
        if is_exposed or "train" in leg_set:
            sp = "train"
        elif "dev" in leg_set:
            sp = "dev"
        else:
            sp = "test"
        utc_to_split[utc_str] = sp
        cluster_split_counts[sp] += 1
        obs_split_counts[sp] += len(obs_tuple)

    singletons = sum(1 for obs_t in utc_to_obs.values() if len(obs_t) == 1)
    pairs = sum(1 for obs_t in utc_to_obs.values() if len(obs_t) == 2)
    other_sizes = sum(1 for obs_t in utc_to_obs.values() if len(obs_t) not in (1, 2))
    if other_sizes != 0:
        raise RuntimeError(f"Unexpected CAMRAS UTC cluster size distribution: other_sizes={other_sizes}")

    return {
        "utc_to_obs": utc_to_obs,
        "utc_to_split": utc_to_split,
        "utc_to_legacy_splits": utc_to_legacy_splits,
        "exposed_utcs": frozenset(exposed_utcs),
        "test_conflict_utcs": frozenset(test_conflict_utcs),
        "composition_counts": composition_counts,
        "cluster_split_counts": cluster_split_counts,
        "obs_split_counts": obs_split_counts,
        "singleton_utc_clusters": singletons,
        "pair_utc_clusters": pairs,
    }


_CAMRAS_UTC_INDEX: dict[str, Any] = _build_camras_utc_cluster_index()
_CAMRAS_UTC_TO_OBS: dict[str, tuple[str, ...]] = _CAMRAS_UTC_INDEX["utc_to_obs"]
_CAMRAS_UTC_CLUSTER_SPLITS: dict[str, str] = _CAMRAS_UTC_INDEX["utc_to_split"]
_CAMRAS_UTC_TO_LEGACY_SPLITS: dict[str, frozenset[str]] = _CAMRAS_UTC_INDEX["utc_to_legacy_splits"]

CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS: frozenset[str] = _CAMRAS_UTC_INDEX["exposed_utcs"]
CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS: frozenset[str] = _CAMRAS_UTC_INDEX["test_conflict_utcs"]


def _build_public_rf_assets() -> dict[str, PublicSourceAsset]:
    assets: dict[str, PublicSourceAsset] = {
        "intel_multix_csi_walk": PublicSourceAsset(
            asset_id="intel_multix_csi_walk",
            source_family="Intel_MultiX_CSI_Zenodo_20122379",
            modality="csi",
            license_id="cc-by-4.0",
            url="https://zenodo.org/api/records/20122379/files/CSI_complex1_aligned_fixedPiOffset_20MHz_OneSittingOneWalking.csv/content",
            filename="intel_multix_20mhz_walk.csv",
            expected_bytes=4_231_141,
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
            expected_bytes=6_789_165,
            expected_md5="650c0bf6e0e5dd757fc9b94dba799959",
            sample_rate_hz=None,
            center_freq_hz=None,
            binary_format="csi_csv",
            parent_group_policy="one_group_per_session_csv",
            parent_group_id="intel_multix_session_02",
        ),
        "madrid_adsb_sigmf_meta": PublicSourceAsset(
            asset_id="madrid_adsb_sigmf_meta",
            source_family="Madrid_ADSB_SigMF_Zenodo_23360412",
            modality="iq",
            license_id="cc-by-4.0",
            url="https://zenodo.org/api/records/23360412/files/ADS-B_8Msps_2026-08-27T08:36:39.sigmf-meta/content",
            filename="madrid_adsb_8msps.sigmf-meta",
            expected_bytes=557,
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
        "wideft_corpus": PublicSourceAsset(
            asset_id="wideft_corpus",
            source_family="WIDEFT_Zenodo_4116383",
            modality="iq",
            license_id="cc-by-4.0",
            url="https://zenodo.org/api/records/4116383/files/WIDEFT.zip/content",
            filename="WIDEFT.zip",
            expected_bytes=2_053_215_491,
            expected_md5="985702f80e97d5631bca519f56a0eec1",
            sample_rate_hz=56_000_000.0,
            center_freq_hz=None,
            binary_format="zip",
            parent_group_policy="one_group_per_physical_device_unit",
            parent_group_id="wideft_corpus_multi_unit",
        ),
        "caez_wifi_indoor_lshape": PublicSourceAsset(
            asset_id="caez_wifi_indoor_lshape",
            source_family="ETH_CAEZ_WiFi_CSI",
            modality="csi",
            license_id="caez-dataset-license-v1.0",
            url="https://iis-people.ee.ethz.ch/~iisdatasets/iip/caez/wifi/caez-wifi-indoor-Lshape.tar.gz",
            filename="caez-wifi-indoor-Lshape.tar.gz",
            expected_bytes=1_933_783_040,
            expected_md5=None,
            sample_rate_hz=None,
            center_freq_hz=5_000_000_000.0,
            binary_format="tar_auto",
            parent_group_policy="one_group_per_sniffer_or_campaign",
            parent_group_id="caez_wifi_indoor_lshape",
        ),
    }

    for aid, zname, sz, md5_hex, fc_hz, gid in CTTC_RUN_CATALOG:
        assets[aid] = PublicSourceAsset(
            asset_id=aid,
            source_family="CTTC_Indoor_RF_Zenodo_4895133",
            modality="iq",
            license_id="cc-by-4.0",
            url=f"https://zenodo.org/api/records/4895133/files/{zname}/content",
            filename=f"cttc_{zname.lower()}",
            expected_bytes=sz,
            expected_md5=md5_hex,
            sample_rate_hz=2_000_000.0,
            center_freq_hz=fc_hz,
            binary_format="tar_gz",
            parent_group_policy="one_group_per_hardware_capture_run",
            parent_group_id=gid,
        )

    for aid, zname, sz, md5_hex in LORADAR_PART_CATALOG:
        part_tag = aid.replace("loradar_", "")
        assets[aid] = PublicSourceAsset(
            asset_id=aid,
            source_family="LoRadar_Zenodo_16302856",
            modality="iq",
            license_id="cc-by-4.0",
            url=f"https://zenodo.org/api/records/16302856/files/{zname}/content",
            filename=f"loradar_{part_tag}.zip",
            expected_bytes=sz,
            expected_md5=md5_hex,
            sample_rate_hz=4_000_000.0,
            center_freq_hz=401_000_000.0,
            binary_format="zip",
            parent_group_policy="one_group_per_archive_part_pending_physical_member_verification",
            parent_group_id=f"{aid}_archive",
        )

    for obs_id, dt_str in CAMRAS_OVERPASS_CATALOG:
        aid = f"camras_satnogs_{obs_id}"
        assets[aid] = PublicSourceAsset(
            asset_id=aid,
            source_family="CAMRAS_SatNOGS_Archive",
            modality="iq",
            license_id="cc-by-4.0",
            url=f"https://data.camras.nl/satnogs/iq_{obs_id}.raw",
            filename=f"camras_iq_{obs_id}.raw",
            expected_bytes=115_264_508 if obs_id == "7883687" else 0,
            expected_md5=None,
            sample_rate_hz=48_000.0,
            center_freq_hz=None,
            binary_format="ci16_le",
            parent_group_policy="one_group_per_utc_start_cluster",
            parent_group_id=f"camras_utc_{dt_str}",
        )

    return assets


PUBLIC_RF_ASSETS: dict[str, PublicSourceAsset] = _build_public_rf_assets()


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
        assert_csi_allowlist_clean(self.metadata.to_allowlist_dict())
        if self.metadata.relative_packet_times_s is not None:
            rt = self.metadata.relative_packet_times_s
            if len(rt) != self.csi.shape[0]:
                raise ValueError(
                    f"relative_packet_times_s length {len(rt)} != T={self.csi.shape[0]}"
                )
            if not all(math.isfinite(float(x)) and float(x) >= 0.0 for x in rt):
                raise ValueError("Non-finite or negative relative_packet_times_s detected")
        if self.metadata.antenna_indices is not None:
            ai = self.metadata.antenna_indices
            if len(ai) != self.csi.shape[1]:
                raise ValueError(f"antenna_indices length {len(ai)} != N_ant={self.csi.shape[1]}")


def assert_allowlist_clean(meta_dict: Mapping[str, Any]) -> None:
    """Assert that a model-visible I/Q metadata mapping contains ONLY allowlisted physical fields."""
    keys = set(meta_dict.keys())
    forbidden = keys.intersection(FORBIDDEN_LEAK_KEYS)
    if forbidden:
        raise ValueError(f"Forbidden label/provenance keys in model-visible metadata: {sorted(forbidden)}")
    unknown = keys - ALLOWED_IQ_META_KEYS
    if unknown:
        raise ValueError(f"Non-allowlisted keys in model-visible metadata: {sorted(unknown)}")


def assert_csi_allowlist_clean(meta_dict: Mapping[str, Any]) -> None:
    """Assert that a model-visible CSI metadata mapping contains ONLY allowlisted physical fields."""
    keys = set(meta_dict.keys())
    forbidden = keys.intersection(FORBIDDEN_LEAK_KEYS)
    if forbidden:
        raise ValueError(f"Forbidden label/provenance keys in model-visible CSI metadata: {sorted(forbidden)}")
    unknown = keys - ALLOWED_CSI_META_KEYS
    if unknown:
        raise ValueError(f"Non-allowlisted keys in model-visible CSI metadata: {sorted(unknown)}")


def default_external_cache_dir(repo_root: Path | None = None) -> Path:
    """Return an external cache directory strictly outside any git repository."""
    env_dir = os.environ.get("STAGE14_PUBLIC_CACHE_DIR", "").strip()
    cache = (
        Path(env_dir).expanduser().resolve()
        if env_dir
        else (Path(tempfile.gettempdir()) / "em_floatformer_stage14_cache").resolve()
    )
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


def resolve_camras_utc_split(utc_str: str) -> str:
    """Resolve the conservative UTC cluster split for a CAMRAS UTC timestamp (or ``camras_utc_<utc>`` ID).

    Rule:
      - If the UTC cluster touches ``CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS`` OR any member obs ID
        hashed to ``"train"`` under legacy ``camras_overpass_<obs_id>`` -> ``"train"``.
      - Else if any member obs ID hashed to ``"dev"`` -> ``"dev"``.
      - Else (unanimous legacy ``"test"`` AND zero historical exposure) -> ``"test"``.
    """
    utc_key = utc_str[len("camras_utc_") :] if utc_str.startswith("camras_utc_") else utc_str
    if utc_key not in _CAMRAS_UTC_CLUSTER_SPLITS:
        raise KeyError(f"Unknown CAMRAS UTC cluster: {utc_str!r}")
    return _CAMRAS_UTC_CLUSTER_SPLITS[utc_key]


def assign_parent_group_split(
    source_family: str,
    parent_group_id: str,
    *,
    train_frac: float = 0.70,
    dev_frac: float = 0.15,
    salt: str = "stage14_group_split_v1",
) -> str:
    """Deterministic hash split strictly at the parent-group level (before page slicing).

    For registered ``CAMRAS_SatNOGS_Archive`` UTC cluster IDs (``camras_utc_*``) under the
    default Stage 14 split configuration, routes through ``resolve_camras_utc_split`` so that
    historically exposed Stage 14A/M3A clusters and cross-split clusters never leak into
    ``dev``/``test``. All other inputs (legacy ``camras_overpass_*``, synthetic tests, and
    custom fractions/salts) use pure SHA-256 hashing.
    """
    if (
        source_family == "CAMRAS_SatNOGS_Archive"
        and parent_group_id.startswith("camras_utc_")
        and train_frac == 0.70
        and dev_frac == 0.15
        and salt == "stage14_group_split_v1"
    ):
        utc_key = parent_group_id[len("camras_utc_") :]
        if utc_key in _CAMRAS_UTC_CLUSTER_SPLITS:
            return _CAMRAS_UTC_CLUSTER_SPLITS[utc_key]
    return _sha256_parent_group_split(
        source_family,
        parent_group_id,
        train_frac=train_frac,
        dev_frac=dev_frac,
        salt=salt,
    )


def assign_public_asset_split(
    asset: PublicSourceAsset | str,
    *,
    train_frac: float = 0.70,
    dev_frac: float = 0.15,
    salt: str = "stage14_group_split_v1",
) -> str:
    """Assign split for a registered PublicSourceAsset (or asset_id string)."""
    if isinstance(asset, str):
        if asset not in PUBLIC_RF_ASSETS:
            raise KeyError(f"Unknown public asset_id={asset!r}")
        resolved = PUBLIC_RF_ASSETS[asset]
    else:
        resolved = asset
    return assign_parent_group_split(
        resolved.source_family,
        resolved.parent_group_id,
        train_frac=train_frac,
        dev_frac=dev_frac,
        salt=salt,
    )


def get_camras_confirmatory_test_clusters() -> tuple[str, ...]:
    """Return sorted UTC timestamps of the clean, historically unexposed test-only CAMRAS clusters."""
    return tuple(
        sorted(
            utc_str
            for utc_str, sp in _CAMRAS_UTC_CLUSTER_SPLITS.items()
            if sp == "test"
            and utc_str not in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS
            and utc_str not in CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS
        )
    )


def get_camras_confirmatory_test_assets() -> tuple[str, ...]:
    """Return sorted ``camras_satnogs_<obs_id>`` asset IDs in confirmatory test UTC clusters."""
    out: list[str] = []
    for utc_str in get_camras_confirmatory_test_clusters():
        for obs_id in _CAMRAS_UTC_TO_OBS[utc_str]:
            out.append(f"camras_satnogs_{obs_id}")
    return tuple(sorted(out))


def get_clean_camras_train_assets(
    *,
    exclude_historical_exposed: bool = True,
    require_raw_utc_hash_train: bool = True,
    one_per_utc_cluster: bool = True,
) -> tuple[str, ...]:
    """Return deterministic sorted ``camras_satnogs_<obs_id>`` IDs from clean ``train``-only UTC clusters.

    Restricts strictly to UTC clusters whose legacy members were unanimously ``"train"`` (never
    touching any cluster containing legacy ``dev`` or ``test`` observations). When
    ``exclude_historical_exposed=True`` (default), excludes all 15 Stage 14A/M3A UTC clusters.
    When ``require_raw_utc_hash_train=True`` (default), additionally requires the raw
    ``camras_utc_<utc>`` SHA-256 hash to resolve to ``"train"`` (yielding 133 clean assets, or 179
    when ``False``). When ``one_per_utc_cluster=True`` (default), emits strictly one deterministic
    representative observation per UTC cluster.
    """
    selected: list[str] = []
    for utc_str in sorted(_CAMRAS_UTC_TO_OBS):
        if _CAMRAS_UTC_CLUSTER_SPLITS[utc_str] != "train":
            continue
        if _CAMRAS_UTC_TO_LEGACY_SPLITS[utc_str] != frozenset({"train"}):
            continue
        if exclude_historical_exposed and utc_str in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS:
            continue
        if require_raw_utc_hash_train:
            raw_sp = _sha256_parent_group_split("CAMRAS_SatNOGS_Archive", f"camras_utc_{utc_str}")
            if raw_sp != "train":
                continue
        obs_tuple = _CAMRAS_UTC_TO_OBS[utc_str]
        chosen = (obs_tuple[0],) if one_per_utc_cluster else obs_tuple
        for obs_id in chosen:
            selected.append(f"camras_satnogs_{obs_id}")
    return tuple(sorted(selected))


def get_camras_utc_cluster_audit() -> dict[str, Any]:
    """Return structured audit metrics for CAMRAS UTC cluster grouping and historical exclusions."""
    conf_utcs = get_camras_confirmatory_test_clusters()
    conf_assets = get_camras_confirmatory_test_assets()
    clean_train_133 = get_clean_camras_train_assets(
        exclude_historical_exposed=True,
        require_raw_utc_hash_train=True,
        one_per_utc_cluster=True,
    )
    clean_train_179 = get_clean_camras_train_assets(
        exclude_historical_exposed=True,
        require_raw_utc_hash_train=False,
        one_per_utc_cluster=True,
    )
    exposed_obs_total = sum(len(_CAMRAS_UTC_TO_OBS[u]) for u in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS)
    return {
        "total_obs_ids": len(CAMRAS_OVERPASS_CATALOG),
        "total_utc_clusters": len(_CAMRAS_UTC_TO_OBS),
        "singleton_utc_clusters": _CAMRAS_UTC_INDEX["singleton_utc_clusters"],
        "pair_utc_clusters": _CAMRAS_UTC_INDEX["pair_utc_clusters"],
        "cluster_split_counts": dict(_CAMRAS_UTC_INDEX["cluster_split_counts"]),
        "obs_split_counts": dict(_CAMRAS_UTC_INDEX["obs_split_counts"]),
        "historically_exposed_obs_ids_count": len(CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS),
        "historically_exposed_utc_clusters_count": len(CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS),
        "historically_exposed_cluster_obs_count": exposed_obs_total,
        "legacy_cluster_composition_counts": dict(_CAMRAS_UTC_INDEX["composition_counts"]),
        "historical_test_conflict_utc_clusters_count": len(CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS),
        "confirmatory_test_utc_clusters_count": len(conf_utcs),
        "confirmatory_test_obs_ids_count": len(conf_assets),
        "clean_unexposed_train_only_clusters_count": len(clean_train_179),
        "clean_unexposed_train_both_clusters_count": len(clean_train_133),
        "confirmatory_test_utc_clusters": conf_utcs,
        "confirmatory_test_parent_group_ids": tuple(f"camras_utc_{u}" for u in conf_utcs),
        "confirmatory_test_asset_ids": conf_assets,
        "clean_unexposed_train_both_assets": clean_train_133,
    }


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


def build_registry_split_manifest(
    assets: Mapping[str, PublicSourceAsset] | None = None,
    *,
    train_frac: float = 0.70,
    dev_frac: float = 0.15,
    salt: str = "stage14_group_split_v1",
    include_loradar_sessions: bool = True,
) -> dict[str, Any]:
    """Compute deterministic parent-group splits across registered assets and verify zero overlap.

    Note on LoRadar dual representation:
      ``PUBLIC_RF_ASSETS`` registers 18 zip archive parts (``loradar_part001..018`` -> 16/1/1),
      while ``LORADAR_SESSION_IDS`` tracks 181 nominal session IDs (121/22/38). Both remain
      marked ``pending_physical_archive_member_verification_before_m4_lock`` until actual zip
      archive-member layouts and cross-part transmission boundaries are verified before M4 lock.
    """
    reg = PUBLIC_RF_ASSETS if assets is None else assets
    rows: list[dict[str, str]] = []
    seen_groups: set[tuple[str, str]] = set()
    by_family: dict[str, dict[str, int]] = {}

    for asset in reg.values():
        key = (asset.source_family, asset.parent_group_id)
        if key in seen_groups:
            continue
        seen_groups.add(key)
        sp = assign_public_asset_split(
            asset,
            train_frac=train_frac,
            dev_frac=dev_frac,
            salt=salt,
        )
        rows.append(
            {
                "source_family": asset.source_family,
                "parent_group_id": asset.parent_group_id,
                "split": sp,
            }
        )
        fam_counts = by_family.setdefault(asset.source_family, {"train": 0, "dev": 0, "test": 0})
        fam_counts[sp] = fam_counts.get(sp, 0) + 1

    loradar_archive_part_splits = dict(
        by_family.get("LoRadar_Zenodo_16302856", {"train": 0, "dev": 0, "test": 0})
    )

    loradar_session_splits: dict[str, int] = {"train": 0, "dev": 0, "test": 0}
    if include_loradar_sessions:
        for sess_id in LORADAR_SESSION_IDS:
            sp = assign_parent_group_split(
                "LoRadar_Zenodo_16302856",
                sess_id,
                train_frac=train_frac,
                dev_frac=dev_frac,
                salt=salt,
            )
            rows.append(
                {
                    "source_family": "LoRadar_Zenodo_16302856",
                    "parent_group_id": sess_id,
                    "split": sp,
                }
            )
            loradar_session_splits[sp] += 1

    overlap_audit = verify_zero_group_overlap(rows)
    return {
        "total_assets": len(reg),
        "total_unique_groups": len(rows),
        "by_source_family": by_family,
        "camras_utc_audit": get_camras_utc_cluster_audit(),
        "loradar_181_sessions_split_counts": loradar_session_splits,
        "loradar_split_audit": {
            "verification_status": "pending_physical_archive_member_verification_before_m4_lock",
            "archive_parts_count": len(LORADAR_PART_CATALOG),
            "archive_parts_split_counts": loradar_archive_part_splits,
            "nominal_session_ids_count": len(LORADAR_SESSION_IDS),
            "nominal_session_split_counts": dict(loradar_session_splits),
            "physical_session_mapping_verified": False,
            "note": (
                "PUBLIC_RF_ASSETS registers 18 Zenodo archive parts while LORADAR_SESSION_IDS "
                "tracks 181 nominal session IDs; physical archive-member-to-session/transmission "
                "mapping across zip parts must be verified before M4 confirmatory lock."
            ),
        },
        "overlap_audit": overlap_audit,
        "zero_overlap_passed": overlap_audit["zero_overlap_passed"],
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

    When ``max_bytes`` is None, performs a full download and checks ``expected_md5`` (when published)
    and ``expected_bytes`` (when > 0). When ``max_bytes`` is set (e.g., bounded prefix sample of a
    640 MB file), stores separately under ``*.part_<N>`` and explicitly marks ``full_checksum_verified=False``.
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
    if not need_download and not is_partial:
        if asset.expected_bytes > 0 and out_path.stat().st_size != asset.expected_bytes:
            need_download = True
        elif asset.expected_md5:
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
    if not is_partial and asset.expected_bytes > 0 and size_bytes != asset.expected_bytes:
        raise RuntimeError(
            f"Byte-length mismatch for {asset_id}: got {size_bytes}, expected {asset.expected_bytes}"
        )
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
    base_sample_offset: int = 0,
    parent_total_samples: int | None = None,
    anchor_to_base: bool = False,
) -> list[ModelVisibleIQPage]:
    """Slice a complex I/Q stream into strictly allowlisted 8,192-sample pages.

    Invariants (Astra Q5):
      - Emits a subsequent page ONLY when it adds >= 1 new valid sample beyond prior coverage.
      - Preserves absolute ``start_sample_offset = base_sample_offset + local_start``.
      - Preserves ``total_pages`` and ``is_last_page`` relative to ``parent_total_samples``
        (never falsely marking a truncated prefix crop as ``is_last_page=True``).
    """
    arr = np.asarray(iq_1d, dtype=np.complex64).reshape(-1)
    n_total = int(arr.shape[0])
    if n_total == 0:
        return []
    overlap = int(overlap_samples)
    if overlap < 0 or overlap >= PAGE_SAMPLES:
        raise ValueError(f"overlap_samples={overlap_samples} must be in [0, PAGE_SAMPLES={PAGE_SAMPLES})")
    step = PAGE_SAMPLES - overlap
    base_off = int(base_sample_offset)
    if base_off < 0:
        raise ValueError(f"base_sample_offset must be non-negative, got {base_off}")

    parent_len = int(parent_total_samples) if parent_total_samples is not None else (base_off + n_total)
    if parent_len < base_off + n_total:
        parent_len = base_off + n_total

    use_base_grid = bool(anchor_to_base) or (base_off > 0 and base_off % step != 0)
    if use_base_grid:
        rem_len = max(n_total, parent_len - base_off)
        if rem_len <= PAGE_SAMPLES:
            parent_total_pages = 1
        else:
            parent_total_pages = 1 + math.ceil((rem_len - PAGE_SAMPLES) / step)
        start_page_idx = 0
    else:
        if parent_len <= PAGE_SAMPLES:
            parent_total_pages = 1
        else:
            parent_total_pages = 1 + math.ceil((parent_len - PAGE_SAMPLES) / step)
        start_page_idx = base_off // step if base_off > 0 else 0

    starts: list[int] = [0]
    prev_end = min(PAGE_SAMPLES, n_total)
    st = step
    while prev_end < n_total and st < n_total:
        starts.append(st)
        prev_end = min(st + PAGE_SAMPLES, n_total)
        st += step

    if max_pages is not None:
        starts = starts[: max(0, int(max_pages))]
    if not starts:
        return []

    pages: list[ModelVisibleIQPage] = []
    eff_total_pages = max(parent_total_pages, start_page_idx + len(starts))

    for local_idx, st in enumerate(starts):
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
        abs_start = base_off + int(st)
        abs_end = abs_start + valid
        page_idx = start_page_idx + local_idx
        meta = AcquisitionMetadata(
            sample_rate_hz=sample_rate_hz,
            center_freq_hz=center_freq_hz,
            valid_samples=valid,
            page_index=page_idx,
            total_pages=eff_total_pages,
            start_sample_offset=abs_start,
            overlap_samples=overlap if (local_idx > 0 or (base_off > 0 and not use_base_grid)) else 0,
            is_calibrated=False,
            cal_scale_dbm_offset=None,
            adc_fullscale=adc_fullscale,
            iq_convention=iq_convention,
            has_gap=False,
            is_last_page=bool(abs_end >= parent_len),
            clip_fraction=clip_frac,
        )
        page = ModelVisibleIQPage(iq=padded, metadata=meta)
        page.assert_clean()
        pages.append(page)
    return pages


def compute_page_coverage(pages: Sequence[ModelVisibleIQPage]) -> dict[str, Any]:
    """Compute half-open parent sample coverage with earliest-page ownership for duplicate samples."""
    if not pages:
        return {
            "num_pages": 0,
            "parent_start_sample": 0,
            "parent_end_sample": 0,
            "unique_valid_samples": 0,
            "earliest_page_intervals": [],
        }
    covered_until = -1
    intervals: list[dict[str, int]] = []
    unique_total = 0
    parent_start = int(pages[0].metadata.start_sample_offset)
    parent_end = parent_start
    for idx, p in enumerate(pages):
        s0 = int(p.metadata.start_sample_offset)
        s1 = s0 + int(p.metadata.valid_samples)
        parent_start = min(parent_start, s0)
        parent_end = max(parent_end, s1)
        owned_start = max(s0, covered_until) if covered_until >= 0 else s0
        owned_end = max(owned_start, s1)
        unique_total += owned_end - owned_start
        covered_until = max(covered_until, s1)
        intervals.append(
            {
                "page_list_index": idx,
                "page_index": int(p.metadata.page_index),
                "page_start": s0,
                "page_end": s1,
                "owned_start": owned_start,
                "owned_end": owned_end,
            }
        )
    return {
        "num_pages": len(pages),
        "parent_start_sample": parent_start,
        "parent_end_sample": parent_end,
        "unique_valid_samples": unique_total,
        "earliest_page_intervals": intervals,
    }


def window_interval_to_parent(
    start_sample: int,
    end_sample: int,
    window_start_sample: int,
    *,
    window_total_samples: int | None = None,
) -> tuple[int, int]:
    """Map a window-relative half-open interval [start_sample, end_sample) to parent sample coordinates."""
    s0 = int(start_sample)
    s1 = int(end_sample)
    w0 = int(window_start_sample)
    if w0 < 0:
        raise ValueError(f"window_start_sample must be non-negative, got {w0}")
    if s0 < 0 or s1 <= s0:
        raise ValueError(f"Invalid window-relative half-open interval [{s0}, {s1})")
    if window_total_samples is not None and s1 > int(window_total_samples):
        raise ValueError(f"Window interval [{s0}, {s1}) exceeds window_total_samples={window_total_samples}")
    return w0 + s0, w0 + s1


def parent_interval_to_window(
    parent_start: int,
    parent_end: int,
    window_start_sample: int,
    *,
    window_total_samples: int | None = None,
) -> tuple[int, int]:
    """Map a parent-coordinate half-open interval [parent_start, parent_end) to window-relative coordinates."""
    p0 = int(parent_start)
    p1 = int(parent_end)
    w0 = int(window_start_sample)
    if w0 < 0:
        raise ValueError(f"window_start_sample must be non-negative, got {w0}")
    if p0 < w0 or p1 <= p0:
        raise ValueError(f"Parent interval [{p0}, {p1}) invalid relative to window_start_sample={w0}")
    s0 = p0 - w0
    s1 = p1 - w0
    if window_total_samples is not None and s1 > int(window_total_samples):
        raise ValueError(f"Mapped window interval [{s0}, {s1}) exceeds window_total_samples={window_total_samples}")
    return s0, s1


def _max_samples_for_pages(max_pages: int | None, overlap_samples: int) -> int | None:
    if max_pages is None:
        return None
    mp = int(max_pages)
    if mp <= 0:
        return 0
    step = PAGE_SAMPLES - int(overlap_samples)
    if step <= 0:
        raise ValueError(f"overlap_samples={overlap_samples} must be < PAGE_SAMPLES={PAGE_SAMPLES}")
    return PAGE_SAMPLES + (mp - 1) * step


def decode_ci16_le_bytes(
    raw_bytes: bytes,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    overlap_samples: int = 0,
    max_pages: int | None = 64,
    base_sample_offset: int = 0,
    parent_total_samples: int | None = None,
    anchor_to_base: bool = False,
) -> list[ModelVisibleIQPage]:
    """Decode signed little-endian int16 interleaved I/Q buffer into allowlisted pages."""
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
        overlap_samples=overlap_samples,
        max_pages=max_pages,
        base_sample_offset=base_sample_offset,
        parent_total_samples=parent_total_samples,
        anchor_to_base=anchor_to_base,
    )


def decode_cf32_le_bytes(
    raw_bytes: bytes,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    overlap_samples: int = 0,
    max_pages: int | None = 64,
    base_sample_offset: int = 0,
    parent_total_samples: int | None = None,
    anchor_to_base: bool = False,
) -> list[ModelVisibleIQPage]:
    """Decode little-endian float32 interleaved complex64 buffer into allowlisted pages."""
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
        overlap_samples=overlap_samples,
        max_pages=max_pages,
        base_sample_offset=base_sample_offset,
        parent_total_samples=parent_total_samples,
        anchor_to_base=anchor_to_base,
    )


def decode_ci16_le_pages(
    path: Path,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    max_pages: int | None = 64,
    sample_offset: int = 0,
    overlap_samples: int = 0,
) -> list[ModelVisibleIQPage]:
    """Decode signed little-endian int16 interleaved I/Q (CAMRAS / Madrid ADS-B / WIDEFT)."""
    if int(sample_offset) < 0:
        raise ValueError(f"sample_offset must be non-negative, got {sample_offset}")
    p = Path(path)
    file_total_samples = p.stat().st_size // 4
    max_samples = _max_samples_for_pages(max_pages, overlap_samples)
    byte_offset = int(sample_offset) * 4  # 2 * int16 = 4 bytes per complex sample
    with p.open("rb") as f:
        f.seek(byte_offset)
        raw_bytes = f.read() if max_samples is None else f.read(max_samples * 4)
    return decode_ci16_le_bytes(
        raw_bytes,
        sample_rate_hz=sample_rate_hz,
        center_freq_hz=center_freq_hz,
        overlap_samples=overlap_samples,
        max_pages=max_pages,
        base_sample_offset=int(sample_offset),
        parent_total_samples=file_total_samples,
    )


def decode_cf32_le_pages(
    path: Path,
    *,
    sample_rate_hz: float | None,
    center_freq_hz: float | None,
    max_pages: int | None = 64,
    sample_offset: int = 0,
    overlap_samples: int = 0,
) -> list[ModelVisibleIQPage]:
    """Decode little-endian float32 interleaved I/Q (CTTC Indoor RF .dat / LoRadar .bin)."""
    if int(sample_offset) < 0:
        raise ValueError(f"sample_offset must be non-negative, got {sample_offset}")
    p = Path(path)
    file_total_samples = p.stat().st_size // 8
    max_samples = _max_samples_for_pages(max_pages, overlap_samples)
    byte_offset = int(sample_offset) * 8  # 2 * float32 = 8 bytes per complex sample
    with p.open("rb") as f:
        f.seek(byte_offset)
        raw_bytes = f.read() if max_samples is None else f.read(max_samples * 8)
    return decode_cf32_le_bytes(
        raw_bytes,
        sample_rate_hz=sample_rate_hz,
        center_freq_hz=center_freq_hz,
        overlap_samples=overlap_samples,
        max_pages=max_pages,
        base_sample_offset=int(sample_offset),
        parent_total_samples=file_total_samples,
    )


# ---------------------------------------------------------------------------
# Safe Archive Extractors (.tar / .tar.gz / .zip) + Group-Preserving Loaders
# ---------------------------------------------------------------------------
def _validate_archive_member_relpath(raw_name: str) -> Path:
    norm = raw_name.replace("\\", "/")
    if not norm or norm.startswith("/") or re.match(r"^[A-Za-z]:", norm):
        raise ValueError(f"Unsafe absolute or drive-prefixed archive path rejected: {raw_name!r}")
    rel = Path(norm)
    if ".." in rel.parts:
        raise ValueError(f"Unsafe path traversal archive member rejected: {raw_name!r}")
    return rel


def safe_extract_tar(
    tar_path: Path,
    dest_dir: Path,
    *,
    members: Sequence[str] | None = None,
) -> list[Path]:
    """Safely extract regular files from .tar or .tar.gz (auto-detecting compression)."""
    dest_root = Path(dest_dir).resolve()
    dest_root.mkdir(parents=True, exist_ok=True)
    wanted = None if members is None else {m.replace("\\", "/") for m in members}
    extracted: list[Path] = []

    with tarfile.open(tar_path, "r:*") as tf:
        for member in tf.getmembers():
            rel = _validate_archive_member_relpath(member.name)
            if member.issym() or member.islnk():
                raise ValueError(f"Unsafe symlink/hardlink archive member rejected: {member.name!r}")
            if wanted is not None and member.name.replace("\\", "/") not in wanted:
                continue
            target = (dest_root / rel).resolve()
            target.relative_to(dest_root)
            if member.isdir():
                target.mkdir(parents=True, exist_ok=True)
                continue
            if member.isfile():
                target.parent.mkdir(parents=True, exist_ok=True)
                fobj = tf.extractfile(member)
                if fobj is None:
                    continue
                with fobj, target.open("wb") as wf:
                    while True:
                        buf = fobj.read(1024 * 1024)
                        if not buf:
                            break
                        wf.write(buf)
                extracted.append(target)
    return extracted


def extract_tar_member_bytes(tar_path: Path, member_name: str) -> bytes:
    """Safely read a single archive member from .tar / .tar.gz without path traversal."""
    target_norm = member_name.replace("\\", "/")
    _validate_archive_member_relpath(target_norm)
    with tarfile.open(tar_path, "r:*") as tf:
        for member in tf.getmembers():
            _validate_archive_member_relpath(member.name)
            if member.issym() or member.islnk():
                raise ValueError(f"Unsafe symlink/hardlink archive member rejected: {member.name!r}")
            if member.isfile() and member.name.replace("\\", "/") == target_norm:
                fobj = tf.extractfile(member)
                if fobj is None:
                    break
                with fobj:
                    return fobj.read()
    raise FileNotFoundError(f"Archive member {member_name!r} not found in {Path(tar_path).name}")


def safe_extract_zip(
    zip_path: Path,
    dest_dir: Path,
    *,
    members: Sequence[str] | None = None,
) -> list[Path]:
    """Safely extract files from a .zip archive while rejecting zip-slip traversal."""
    dest_root = Path(dest_dir).resolve()
    dest_root.mkdir(parents=True, exist_ok=True)
    wanted = None if members is None else {m.replace("\\", "/") for m in members}
    extracted: list[Path] = []

    with zipfile.ZipFile(zip_path, "r") as zf:
        for info in zf.infolist():
            rel = _validate_archive_member_relpath(info.filename)
            if wanted is not None and info.filename.replace("\\", "/") not in wanted:
                continue
            target = (dest_root / rel).resolve()
            target.relative_to(dest_root)
            if info.is_dir():
                target.mkdir(parents=True, exist_ok=True)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            with zf.open(info, "r") as src, target.open("wb") as dst:
                while True:
                    buf = src.read(1024 * 1024)
                    if not buf:
                        break
                    dst.write(buf)
            extracted.append(target)
    return extracted


def extract_zip_member_bytes(zip_path: Path, member_name: str) -> bytes:
    """Safely read a single member from a .zip archive while rejecting zip-slip paths."""
    target_norm = member_name.replace("\\", "/")
    _validate_archive_member_relpath(target_norm)
    with zipfile.ZipFile(zip_path, "r") as zf:
        for info in zf.infolist():
            _validate_archive_member_relpath(info.filename)
            if not info.is_dir() and info.filename.replace("\\", "/") == target_norm:
                with zf.open(info, "r") as src:
                    return src.read()
    raise FileNotFoundError(f"Zip member {member_name!r} not found in {Path(zip_path).name}")


def parse_cttc_config(config_text: str) -> dict[str, float]:
    """Parse CTTC config.txt strictly for physical RF parameters, dropping modulation/time/source."""
    raw: dict[str, float] = {}
    allowed_cfg = {"frx", "rx_samp_rate", "rx_decim", "silence_per"}
    for line in config_text.splitlines():
        parts = [p.strip() for p in line.split(",", 1)]
        if len(parts) != 2:
            continue
        k, v = parts
        if k in allowed_cfg:
            raw[k] = float(v)
    if "rx_samp_rate" not in raw:
        raise ValueError("CTTC config.txt missing required 'rx_samp_rate'")
    if "frx" not in raw:
        raise ValueError("CTTC config.txt missing required 'frx'")
    return {
        "center_freq_hz": float(raw["frx"]),
        "rx_samp_rate_hz": float(raw["rx_samp_rate"]),
        "rx_decim": float(raw.get("rx_decim", 1.0)),
        "silence_per_s": float(raw.get("silence_per", 1.0)),
    }


def load_cttc_tar_pages(
    tar_path: Path,
    *,
    use_decimated_file2: bool = False,
    skip_tx_silence: bool = True,
    overlap_samples: int = 0,
    max_pages: int | None = None,
) -> list[ModelVisibleIQPage]:
    """Load CTTC Indoor RF .tar / .tar.gz run into allowlisted ModelVisibleIQPage objects."""
    target_dat = "file_2.dat" if use_decimated_file2 else "file_1.dat"
    cfg_bytes: bytes | None = None
    dat_bytes: bytes | None = None

    with tarfile.open(tar_path, "r:*") as tf:
        for member in tf.getmembers():
            _validate_archive_member_relpath(member.name)
            if member.issym() or member.islnk():
                raise ValueError(f"Unsafe symlink/hardlink archive member rejected: {member.name!r}")
            if not member.isfile():
                continue
            bname = Path(member.name.replace("\\", "/")).name
            if bname == "config.txt" and cfg_bytes is None:
                fobj = tf.extractfile(member)
                if fobj is not None:
                    with fobj:
                        cfg_bytes = fobj.read()
            elif bname == target_dat and dat_bytes is None:
                fobj = tf.extractfile(member)
                if fobj is not None:
                    with fobj:
                        dat_bytes = fobj.read()

    if cfg_bytes is None:
        raise FileNotFoundError(f"Missing config.txt inside CTTC archive {Path(tar_path).name}")
    if dat_bytes is None:
        raise FileNotFoundError(f"Missing {target_dat} inside CTTC archive {Path(tar_path).name}")

    cfg = parse_cttc_config(cfg_bytes.decode("utf-8", errors="replace"))
    fs_hz = cfg["rx_samp_rate_hz"] / cfg["rx_decim"] if use_decimated_file2 else cfg["rx_samp_rate_hz"]
    total_samples = len(dat_bytes) // 8

    start_offset = 0
    if skip_tx_silence:
        skip_n = int(round(cfg["silence_per_s"] * fs_hz))
        if skip_n >= total_samples:
            return []
        if skip_n > 0:
            start_offset = skip_n

    max_samples = _max_samples_for_pages(max_pages, overlap_samples)
    byte_start = start_offset * 8
    byte_end = len(dat_bytes) if max_samples is None else min(len(dat_bytes), byte_start + max_samples * 8)

    return decode_cf32_le_bytes(
        dat_bytes[byte_start:byte_end],
        sample_rate_hz=fs_hz,
        center_freq_hz=cfg["center_freq_hz"],
        overlap_samples=overlap_samples,
        max_pages=max_pages,
        base_sample_offset=start_offset,
        parent_total_samples=total_samples,
        anchor_to_base=(start_offset > 0),
    )


def parse_loradar_manifest(
    manifest_input: Sequence[Mapping[str, Any]] | str,
) -> list[dict[str, Any]]:
    """Parse LoRadar manifest entries into session/transmission parent_group_id mappings.

    Strips device_id, observer, notes, timestamps, and decoded fields.
    """
    rows: list[Mapping[str, Any]]
    if isinstance(manifest_input, str):
        stripped = manifest_input.strip()
        if stripped.startswith("[") or stripped.startswith("{"):
            parsed = json.loads(stripped)
            rows = parsed if isinstance(parsed, list) else parsed.get("captures", parsed.get("sessions", []))
        else:
            reader = csv.DictReader(io.StringIO(stripped))
            rows = list(reader)
    else:
        rows = list(manifest_input)

    out: list[dict[str, Any]] = []
    for row in rows:
        member = str(row.get("member_path") or row.get("file") or row.get("bin_file") or row.get("path") or "").strip()
        tx_gid = str(row.get("tx_group_id") or row.get("session_id") or row.get("transmission_id") or "").strip()
        if not tx_gid and member:
            m = re.search(r"lora_process_energy_(\d+)\.bin$", member.replace("\\", "/"))
            if m:
                tx_gid = f"loradar_session_{int(m.group(1)):03d}"
            else:
                tx_gid = f"loradar_session_{Path(member).stem}"
        fs_raw = row.get("sample_rate_hz")
        fc_raw = row.get("center_freq_hz")
        out.append(
            {
                "member_path": member.replace("\\", "/"),
                "parent_group_id": tx_gid,
                "sample_rate_hz": float(fs_raw) if fs_raw not in (None, "") else 4_000_000.0,
                "center_freq_hz": float(fc_raw) if fc_raw not in (None, "") else 401_000_000.0,
            }
        )
    return out


def load_loradar_zip_pages(
    zip_path: Path,
    *,
    manifest: Sequence[Mapping[str, Any]] | str | None = None,
    overlap_samples: int = 0,
    max_pages_per_session: int | None = None,
    max_sessions: int | None = None,
) -> list[dict[str, Any]]:
    """Load LoRadar .zip sessions into per-session parent_group_id groups of allowlisted pages."""
    manifest_map: dict[str, dict[str, Any]] = {}
    if manifest is not None:
        for entry in parse_loradar_manifest(manifest):
            if entry["member_path"]:
                manifest_map[entry["member_path"]] = entry
                manifest_map[Path(entry["member_path"]).name] = entry

    grouped: dict[str, list[ModelVisibleIQPage]] = {}
    with zipfile.ZipFile(zip_path, "r") as zf:
        for info in zf.infolist():
            _validate_archive_member_relpath(info.filename)
        bin_infos = [
            info
            for info in zf.infolist()
            if not info.is_dir() and info.filename.lower().endswith(".bin")
        ]
        bin_infos.sort(key=lambda inf: inf.filename)
        if max_sessions is not None:
            bin_infos = bin_infos[: int(max_sessions)]

        for info in bin_infos:
            m_norm = info.filename.replace("\\", "/")
            bname = Path(m_norm).name
            if m_norm in manifest_map:
                m_entry = manifest_map[m_norm]
            elif bname in manifest_map:
                m_entry = manifest_map[bname]
            else:
                m_id = re.search(r"lora_process_energy_(\d+)\.bin$", bname)
                gid = f"loradar_session_{int(m_id.group(1)):03d}" if m_id else f"loradar_session_{Path(bname).stem}"
                m_entry = {
                    "parent_group_id": gid,
                    "sample_rate_hz": 4_000_000.0,
                    "center_freq_hz": 401_000_000.0,
                }

            with zf.open(info, "r") as f:
                raw_bytes = f.read()
            total_samples = len(raw_bytes) // 8
            max_samples = _max_samples_for_pages(max_pages_per_session, overlap_samples)
            slice_bytes = raw_bytes if max_samples is None else raw_bytes[: max_samples * 8]
            pages = decode_cf32_le_bytes(
                slice_bytes,
                sample_rate_hz=m_entry["sample_rate_hz"],
                center_freq_hz=m_entry["center_freq_hz"],
                overlap_samples=overlap_samples,
                max_pages=max_pages_per_session,
                base_sample_offset=0,
                parent_total_samples=total_samples,
            )
            grouped.setdefault(m_entry["parent_group_id"], []).extend(pages)

    return [
        {
            "source_family": "LoRadar_Zenodo_16302856",
            "parent_group_id": gid,
            "pages": pages,
        }
        for gid, pages in sorted(grouped.items())
    ]


def _parse_freq_hz(val: str) -> float:
    s = str(val).strip()
    m = re.match(r"^([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*([kKmMgG]?[hH][zZ])?$", s)
    if not m:
        raise ValueError(f"Unparseable CENTER_FREQUENCY value: {val!r}")
    num = float(m.group(1))
    unit = (m.group(2) or "").lower()
    if unit == "ghz":
        return num * 1e9
    if unit == "mhz":
        return num * 1e6
    if unit == "khz":
        return num * 1e3
    return num


def _slug_unit(txt: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]+", "_", txt.strip()).strip("_").lower()


def parse_wideft_index(index_csv_text: str) -> list[dict[str, Any]]:
    """Parse WIDEFT index.csv strictly for center_freq_hz and physical unit parent_group_id.

    Strips DEVICE_ID, WIRELESS_TYPE, PROTOCOL, DEVICE_MAKE, DEVICE_MODEL, FCC_ID, IC, NOTES.
    Groups by physical hardware unit ``(DEVICE_MAKE, unit_folder)`` so dual-radio BT+WiFi units
    never leak across train/dev/test splits.
    """
    reader = csv.DictReader(io.StringIO(index_csv_text))
    entries: list[dict[str, Any]] = []
    for row in reader:
        raw_path = str(row.get("PATH", "")).strip().replace("\\", "/").strip("/")
        if not raw_path:
            continue
        p = Path(raw_path)
        unit_folder = p.parent.name if p.suffix.lower() == ".sc16" else p.name
        make = str(row.get("DEVICE_MAKE", "")).strip() or "unknown_make"
        gid = f"wideft_unit_{_slug_unit(make)}_{_slug_unit(unit_folder)}"
        fc_hz = _parse_freq_hz(row["CENTER_FREQUENCY"])
        entries.append(
            {
                "rel_path_prefix": raw_path,
                "parent_group_id": gid,
                "center_freq_hz": fc_hz,
                "sample_rate_hz": 56_000_000.0,
            }
        )
    return entries


def load_wideft_zip_pages(
    zip_path: Path,
    *,
    overlap_samples: int = 0,
    max_pages_per_burst: int | None = None,
    max_files: int | None = None,
) -> list[dict[str, Any]]:
    """Load WIDEFT .zip archive grouping strictly by physical unit before cropping .sc16 pages."""
    grouped: dict[str, list[ModelVisibleIQPage]] = {}
    with zipfile.ZipFile(zip_path, "r") as zf:
        for info in zf.infolist():
            _validate_archive_member_relpath(info.filename)
        index_infos = [
            info
            for info in zf.infolist()
            if not info.is_dir() and Path(info.filename.replace("\\", "/")).name.lower() == "index.csv"
        ]
        if not index_infos:
            raise FileNotFoundError(f"Missing index.csv inside WIDEFT zip {Path(zip_path).name}")
        with zf.open(index_infos[0], "r") as idx_f:
            idx_entries = parse_wideft_index(idx_f.read().decode("utf-8", errors="replace"))

        sc16_infos = [
            info
            for info in zf.infolist()
            if not info.is_dir() and info.filename.lower().endswith(".sc16")
        ]
        sc16_infos.sort(key=lambda inf: inf.filename)
        if max_files is not None:
            sc16_infos = sc16_infos[: int(max_files)]

        for info in sc16_infos:
            m_norm = info.filename.replace("\\", "/").lstrip("/")
            m_trimmed = m_norm[len("WIDEFT/") :] if m_norm.startswith("WIDEFT/") else m_norm
            matched = None
            for ent in idx_entries:
                pref = ent["rel_path_prefix"].strip("/")
                pref_trimmed = pref[len("WIDEFT/") :] if pref.startswith("WIDEFT/") else pref
                if (
                    m_norm == pref
                    or m_norm.startswith(pref + "/")
                    or m_trimmed == pref
                    or m_trimmed.startswith(pref + "/")
                    or m_trimmed == pref_trimmed
                    or m_trimmed.startswith(pref_trimmed + "/")
                ):
                    matched = ent
                    break
            if matched is None:
                continue
            with zf.open(info, "r") as f:
                raw_bytes = f.read()
            total_samples = len(raw_bytes) // 4
            max_samples = _max_samples_for_pages(max_pages_per_burst, overlap_samples)
            slice_bytes = raw_bytes if max_samples is None else raw_bytes[: max_samples * 4]
            pages = decode_ci16_le_bytes(
                slice_bytes,
                sample_rate_hz=matched["sample_rate_hz"],
                center_freq_hz=matched["center_freq_hz"],
                overlap_samples=overlap_samples,
                max_pages=max_pages_per_burst,
                base_sample_offset=0,
                parent_total_samples=total_samples,
            )
            grouped.setdefault(matched["parent_group_id"], []).extend(pages)

    return [
        {
            "source_family": "WIDEFT_Zenodo_4116383",
            "parent_group_id": gid,
            "pages": pages,
        }
        for gid, pages in sorted(grouped.items())
    ]


def load_wideft_dir_pages(
    root_dir: Path,
    *,
    overlap_samples: int = 0,
    max_pages_per_burst: int | None = None,
    max_files: int | None = None,
) -> list[dict[str, Any]]:
    """Load an extracted WIDEFT directory tree grouping strictly by physical unit before slicing."""
    root = Path(root_dir).resolve()
    idx_path = root / "index.csv"
    if not idx_path.is_file():
        cand = root / "WIDEFT" / "index.csv"
        if cand.is_file():
            idx_path = cand
            root = cand.parent
        else:
            raise FileNotFoundError(f"Missing index.csv under WIDEFT directory {root_dir}")
    idx_entries = parse_wideft_index(idx_path.read_text(encoding="utf-8", errors="replace"))

    sc16_files = sorted(root.rglob("*.sc16"))
    if max_files is not None:
        sc16_files = sc16_files[: int(max_files)]

    grouped: dict[str, list[ModelVisibleIQPage]] = {}
    for fpath in sc16_files:
        rel_posix = fpath.relative_to(root).as_posix()
        rel_trimmed = rel_posix[len("WIDEFT/") :] if rel_posix.startswith("WIDEFT/") else rel_posix
        matched = None
        for ent in idx_entries:
            pref = ent["rel_path_prefix"].strip("/")
            pref_trimmed = pref[len("WIDEFT/") :] if pref.startswith("WIDEFT/") else pref
            if (
                rel_posix == pref
                or rel_posix.startswith(pref + "/")
                or rel_trimmed == pref
                or rel_trimmed.startswith(pref + "/")
                or rel_trimmed == pref_trimmed
                or rel_trimmed.startswith(pref_trimmed + "/")
            ):
                matched = ent
                break
        if matched is None:
            continue
        pages = decode_ci16_le_pages(
            fpath,
            sample_rate_hz=matched["sample_rate_hz"],
            center_freq_hz=matched["center_freq_hz"],
            max_pages=max_pages_per_burst,
            sample_offset=0,
            overlap_samples=overlap_samples,
        )
        grouped.setdefault(matched["parent_group_id"], []).extend(pages)

    return [
        {
            "source_family": "WIDEFT_Zenodo_4116383",
            "parent_group_id": gid,
            "pages": pages,
        }
        for gid, pages in sorted(grouped.items())
    ]


# ---------------------------------------------------------------------------
# Typed Complex CSI Loaders (Intel MultiX CSV + ETH CAEZ Wi-Fi Tar)
# ---------------------------------------------------------------------------
def decode_intel_multix_csi_csv(
    path: Path,
    *,
    max_packets: int = 256,
) -> ModelVisibleCSISample:
    """Decode Intel MultiX Wi-Fi complex CSI CSV into strictly allowlisted (T, 1, N_sub) tensor.

    Strips filename, wall-clock epoch timestamp, and auxiliary signalToNoise telemetry columns,
    while preserving relative packet arrival times (t - t0 in seconds) and antenna index (0,).
    """
    rows: list[np.ndarray] = []
    abs_times: list[float] = []
    n_sub = 0
    with Path(path).open("r", encoding="utf-8", newline="") as f:
        reader = csv.reader(f)
        header = next(reader)
        real_cols: list[int] = []
        imag_cols: list[int] = []
        col_map = {h.strip(): idx for idx, h in enumerate(header)}
        ts_col = col_map.get("timestamp")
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
            re_v = np.array([float(row[c]) for c in real_cols], dtype=np.float32)
            im_v = np.array([float(row[c]) for c in imag_cols], dtype=np.float32)
            rows.append(re_v + 1j * im_v)
            if ts_col is not None and ts_col < len(row) and row[ts_col].strip():
                try:
                    t_val = float(row[ts_col])
                    if math.isfinite(t_val):
                        abs_times.append(t_val)
                except ValueError:
                    pass

    if not rows:
        raise ValueError("Empty Intel MultiX CSI CSV")
    csi = np.stack(rows, axis=0)[:, None, :].astype(np.complex64)  # (T, 1, N_sub)
    rel_times: tuple[float, ...] | None = None
    if len(abs_times) == len(rows):
        t0 = abs_times[0]
        rel_times = tuple(max(0.0, float(t - t0)) for t in abs_times)

    meta = CSIMetadata(
        num_antennas=1,
        num_subcarriers=n_sub,
        num_packets=csi.shape[0],
        bandwidth_hz=20_000_000.0,
        subcarrier_spacing_hz=312_500.0,
        center_freq_hz=None,
        phase_reference_calibrated=False,
        relative_packet_times_s=rel_times,
        antenna_indices=(0,),
    )
    sample = ModelVisibleCSISample(csi=csi, metadata=meta)
    sample.assert_clean()
    return sample


def _parse_caez_csi_csv_bytes(raw_bytes: bytes) -> np.ndarray:
    """Parse ETH CAEZ frame*_csi.csv into (4, 52) complex64 array."""
    text = raw_bytes.decode("utf-8", errors="replace").strip()
    lines = [ln for ln in text.splitlines() if ln.strip()]
    if len(lines) < 2:
        raise ValueError("Empty CAEZ CSI CSV frame")
    # Skip header row (subcarrier indices)
    data_lines = lines[1:]
    mat_rows: list[list[complex]] = []
    for ln in data_lines:
        vals = [complex(tok.strip().replace("i", "j")) for tok in ln.split(",") if tok.strip()]
        if vals:
            mat_rows.append(vals)
    arr = np.asarray(mat_rows, dtype=np.complex64)
    if arr.ndim != 2:
        raise ValueError(f"Expected 2D CAEZ CSI frame matrix, got {arr.shape}")
    if arr.shape[0] > 4:
        arr = arr[:4, :]
    return arr


def load_caez_wifi_csi_tar(
    tar_path: Path,
    *,
    sniffer_id: str | None = None,
    max_packets: int | None = 256,
) -> dict[str, ModelVisibleCSISample]:
    """Load ETH CAEZ raw Wi-Fi CSI tar (.tar or .tar.gz via auto-detect) per sniffer.

    Strips gt-positions.csv and wall-clock timestamps while preserving relative packet times
    ``t - t0`` (when frame metadata timestamps exist) and explicit ``antenna_indices``.
    """
    frames_by_sniffer: dict[str, dict[str, dict[str, Any]]] = {}

    with tarfile.open(tar_path, "r:*") as tf:
        for member in tf.getmembers():
            _validate_archive_member_relpath(member.name)
            if member.issym() or member.islnk():
                raise ValueError(f"Unsafe symlink/hardlink archive member rejected: {member.name!r}")
            if not member.isfile():
                continue
            m_norm = member.name.replace("\\", "/")
            parts = Path(m_norm).parts
            snf = next((pt for pt in parts if re.match(r"^ap\d+$", pt, flags=re.I)), None)
            if snf is None:
                continue
            snf_key = snf.lower()
            if sniffer_id is not None and snf_key != sniffer_id.lower():
                continue
            bname = Path(m_norm).name
            m_csi = re.match(r"^(frame\d+)_csi\.csv$", bname, flags=re.I)
            m_meta = re.match(r"^(frame\d+)_metadata\.json$", bname, flags=re.I)
            if m_csi:
                fkey = m_csi.group(1).lower()
                fobj = tf.extractfile(member)
                if fobj is not None:
                    with fobj:
                        csi_mat = _parse_caez_csi_csv_bytes(fobj.read())
                    frame_slot = frames_by_sniffer.setdefault(snf_key, {}).setdefault(fkey, {})
                    if "csi" in frame_slot:
                        raise ValueError(
                            f"Duplicate CAEZ CSI frame ({snf_key!r}, {fkey!r}) at archive member {m_norm!r}"
                        )
                    frame_slot["csi"] = csi_mat
            elif m_meta:
                fkey = m_meta.group(1).lower()
                fobj = tf.extractfile(member)
                if fobj is not None:
                    with fobj:
                        meta_raw = json.loads(fobj.read().decode("utf-8", errors="replace"))
                    frame_slot = frames_by_sniffer.setdefault(snf_key, {}).setdefault(fkey, {})
                    if frame_slot.get("_meta_seen"):
                        raise ValueError(
                            f"Duplicate CAEZ metadata frame ({snf_key!r}, {fkey!r}) at archive member {m_norm!r}"
                        )
                    frame_slot["_meta_seen"] = True
                    ts = meta_raw.get("timestamp")
                    if ts is None or (isinstance(ts, str) and not ts.strip()):
                        ts = meta_raw.get("ts")
                    if ts is not None:
                        try:
                            ts_f = float(ts)
                            if math.isfinite(ts_f):
                                frame_slot["ts"] = ts_f
                        except (TypeError, ValueError):
                            pass

    samples: dict[str, ModelVisibleCSISample] = {}
    for snf_key, fdict in sorted(frames_by_sniffer.items()):
        ordered_keys = sorted(
            (k for k, v in fdict.items() if "csi" in v),
            key=lambda s: int(re.search(r"\d+", s).group(0)) if re.search(r"\d+", s) else 0,
        )
        if max_packets is not None:
            ordered_keys = ordered_keys[: int(max_packets)]
        if not ordered_keys:
            continue
        csi_stack = np.stack([fdict[k]["csi"] for k in ordered_keys], axis=0).astype(np.complex64)
        ts_list = [fdict[k]["ts"] for k in ordered_keys if "ts" in fdict[k]]
        rel_times: tuple[float, ...] | None = None
        if len(ts_list) == len(ordered_keys):
            t0 = ts_list[0]
            rel_times = tuple(max(0.0, float(t - t0)) for t in ts_list)

        n_ant, n_sub = int(csi_stack.shape[1]), int(csi_stack.shape[2])
        meta = CSIMetadata(
            num_antennas=n_ant,
            num_subcarriers=n_sub,
            num_packets=int(csi_stack.shape[0]),
            bandwidth_hz=20_000_000.0,
            subcarrier_spacing_hz=312_500.0,
            center_freq_hz=5_000_000_000.0,
            phase_reference_calibrated=False,
            relative_packet_times_s=rel_times,
            antenna_indices=tuple(range(n_ant)),
        )
        sample = ModelVisibleCSISample(csi=csi_stack, metadata=meta)
        sample.assert_clean()
        samples[snf_key] = sample
    return samples
