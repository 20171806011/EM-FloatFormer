"""Offline CPU Unit Tests for Stage 16 M4 (`ops_models`)."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.colab_utils import (  # noqa: E402
    DEFAULT_BF16_POOLS,
    EXIT_BF16_UNAVAILABLE,
    _validate_bf16_pools,
)
from research.stage16_three_tracks.ops_models import (  # noqa: E402
    colab_three_tracks_launcher as launcher,
    feasibility_plan,
    model_manifest as mm,
    verified_fetcher as vf,
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class TestModelManifest(unittest.TestCase):
    def test_pinned_revisions_and_spec_digests(self) -> None:
        m_a = mm.get_model_manifest("A")
        m_b = mm.get_model_manifest("B")
        m_c = mm.get_model_manifest("C")

        self.assertEqual(m_a.repo_id, "Qwen/Qwen2.5-0.5B-Instruct")
        self.assertEqual(m_a.revision, "7ae557604adf67be50417f59c2c2f167def9a775")
        self.assertEqual(m_a.hidden_size, 896)
        self.assertEqual(m_a.num_layers, 24)
        self.assertEqual(m_a.architecture, "Qwen2ForCausalLM")

        self.assertEqual(m_b.repo_id, "Qwen/Qwen2.5-3B-Instruct")
        self.assertEqual(m_b.revision, "aa8e72537993ba99e69dfaafa59ed015b17504d1")
        self.assertEqual(m_b.hidden_size, 2048)
        self.assertEqual(m_b.num_layers, 36)
        self.assertEqual(m_b.architecture, "Qwen2ForCausalLM")

        self.assertEqual(m_c.repo_id, "Qwen/Qwen3.5-4B")
        self.assertEqual(m_c.revision, "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a")
        self.assertEqual(m_c.hidden_size, 2560)
        self.assertEqual(m_c.num_layers, 32)
        self.assertEqual(m_c.architecture, "Qwen3_5ForConditionalGeneration")
        self.assertTrue(m_c.thinking_lock)

        # Verify exact SPEC §7.1 digests
        by_name_a = {f.filename: f for f in m_a.files}
        self.assertEqual(by_name_a["model.safetensors"].size_bytes, 988097824)
        self.assertEqual(
            by_name_a["model.safetensors"].sha256,
            "fdf756fa7fcbe7404d5c60e26bff1a0c8b8aa1f72ced49e7dd0210fe288fb7fe",
        )

        by_name_b = {f.filename: f for f in m_b.files}
        self.assertEqual(by_name_b["model-00001-of-00002.safetensors"].size_bytes, 3968658944)
        self.assertEqual(
            by_name_b["model-00001-of-00002.safetensors"].sha256,
            "67347b23fb4165b652eb6611f5e1f2a06dfcddba8e909df1b2b0b1857bee06c2",
        )
        self.assertEqual(by_name_b["model-00002-of-00002.safetensors"].size_bytes, 2203268048)
        self.assertEqual(
            by_name_b["model-00002-of-00002.safetensors"].sha256,
            "a40d941d0e7e0b966ad8b62bb6d6b7c88cce1299197b599d9d0a4ce59aabfc1d",
        )

        by_name_c = {f.filename: f for f in m_c.files}
        self.assertEqual(by_name_c["model.safetensors-00001-of-00002.safetensors"].size_bytes, 5329398688)
        self.assertEqual(
            by_name_c["model.safetensors-00001-of-00002.safetensors"].sha256,
            "26a93f066e1916adb13453dae5a0c707c0fbc71299ed98779571a907b8e74c61",
        )
        self.assertEqual(by_name_c["model.safetensors-00002-of-00002.safetensors"].size_bytes, 3990429408)
        self.assertEqual(
            by_name_c["model.safetensors-00002-of-00002.safetensors"].sha256,
            "cb544bd9bfae93dc59b0f22b292f5933573854a7f9b97835c67060d7d910e188",
        )
        self.assertEqual(by_name_c["tokenizer.json"].size_bytes, 12807982)
        self.assertEqual(
            by_name_c["tokenizer.json"].sha256,
            "5f9e4d4901a92b997e463c1f46055088b6cca5ca61a6522d1b9f64c4bb81cb42",
        )

        # Verify required non-weight files are pinned with valid 64-hex SHA-256
        required_c = {
            "config.json",
            "chat_template.jinja",
            "model.safetensors.index.json",
            "preprocessor_config.json",
            "video_preprocessor_config.json",
            "tokenizer.json",
            "tokenizer_config.json",
            "vocab.json",
            "merges.txt",
        }
        self.assertTrue(required_c.issubset(set(by_name_c)))
        self.assertIn("generation_config.json", by_name_a)
        self.assertIn("generation_config.json", by_name_b)
        self.assertIn("model.safetensors.index.json", by_name_b)

        for m in (m_a, m_b, m_c):
            self.assertGreater(mm.total_manifest_bytes(m), 0)
            for spec in m.files:
                self.assertGreater(spec.size_bytes, 0)
                self.assertRegex(spec.sha256, r"^[0-9a-f]{64}$")

    def test_verify_snapshot_dir_fail_closed(self) -> None:
        payload_cfg = b'{"model_type":"qwen2"}\n'
        payload_tok = b'{"version":"1.0"}\n'
        mini_manifest = mm.PinnedModelManifest(
            column="A",
            repo_id="Qwen/MockMini",
            revision="0123456789abcdef0123456789abcdef01234567",
            architecture="Qwen2ForCausalLM",
            hidden_size=64,
            num_layers=2,
            thinking_lock=False,
            approx_param_billions=0.01,
            files=(
                mm.PinnedFileSpec("config.json", len(payload_cfg), _sha256_bytes(payload_cfg), False, "config"),
                mm.PinnedFileSpec("tokenizer.json", len(payload_tok), _sha256_bytes(payload_tok), False, "tokenizer"),
            ),
        )
        with tempfile.TemporaryDirectory() as td:
            snap = Path(td) / "snap"
            snap.mkdir()
            (snap / "config.json").write_bytes(payload_cfg)
            (snap / "tokenizer.json").write_bytes(payload_tok)

            ok = mm.verify_snapshot_dir(snap, mini_manifest)
            self.assertEqual(ok["verified_files"], 2)

            # Corrupt byte without changing length -> fail closed on SHA-256
            (snap / "tokenizer.json").write_bytes(b'{"version":"2.0"}\n')
            with self.assertRaises(ValueError):
                mm.verify_snapshot_dir(snap, mini_manifest)

            # Wrong size -> fail closed on byte length
            (snap / "tokenizer.json").write_bytes(b"{}\n")
            with self.assertRaises(ValueError):
                mm.verify_snapshot_dir(snap, mini_manifest)

            # Missing file -> fail closed
            (snap / "tokenizer.json").unlink()
            with self.assertRaises(FileNotFoundError):
                mm.verify_snapshot_dir(snap, mini_manifest)


class TestVerifiedFetcher(unittest.TestCase):
    def _make_mini_manifest(self) -> tuple[mm.PinnedModelManifest, dict[str, bytes]]:
        files_bytes = {
            "config.json": b'{"hidden_size": 64}\n',
            "model.safetensors": b"SAFETENSORS_MOCK_PAYLOAD_1234567890",
        }
        specs = tuple(
            mm.PinnedFileSpec(
                filename=fn,
                size_bytes=len(raw),
                sha256=_sha256_bytes(raw),
                is_lfs=(fn == "model.safetensors"),
                role=("weights" if fn == "model.safetensors" else "config"),
            )
            for fn, raw in files_bytes.items()
        )
        manifest = mm.PinnedModelManifest(
            column="B",
            repo_id="Qwen/Mock-3B",
            revision="aa8e72537993ba99e69dfaafa59ed015b17504d1",
            architecture="Qwen2ForCausalLM",
            hidden_size=2048,
            num_layers=36,
            thinking_lock=False,
            approx_param_billions=3.09,
            files=specs,
        )
        return manifest, files_bytes

    def test_stage_and_promote_zero_symlinks_and_fail_closed(self) -> None:
        manifest, files_bytes = self._make_mini_manifest()
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            staging = root / "staging"
            hub = root / "hf_hub"
            staging.mkdir()

            # Tampered staging file must fail BEFORE creating HF cache snapshot
            (staging / "config.json").write_bytes(files_bytes["config.json"])
            (staging / "model.safetensors").write_bytes(b"X" * len(files_bytes["model.safetensors"]))
            with self.assertRaises(ValueError):
                vf.stage_and_promote_verified_files(staging, manifest, hub_root=hub, move_files=False)
            self.assertFalse(mm.hf_snapshot_dir(hub, manifest.repo_id, manifest.revision).exists())

            # Fix staging file and promote
            (staging / "model.safetensors").write_bytes(files_bytes["model.safetensors"])
            receipt = vf.stage_and_promote_verified_files(staging, manifest, hub_root=hub, move_files=True)
            self.assertTrue(receipt["verified"])
            self.assertEqual(receipt["symlinks_created"], 0)
            self.assertEqual(receipt["refs_main"], manifest.revision)

            # Verify no Windows drive path leaked in sanitized receipt
            receipt_json = json.dumps(receipt, allow_nan=False)
            self.assertIsNone(re.search(r"(?i)[A-Z]:[/\\]", receipt_json))

            snap = mm.hf_snapshot_dir(hub, manifest.repo_id, manifest.revision)
            self.assertTrue(snap.is_dir())
            self.assertFalse(snap.is_symlink())
            for fn in files_bytes:
                f = snap / fn
                self.assertTrue(f.is_file())
                self.assertFalse(f.is_symlink())
            refs_main = mm.hf_model_cache_dir(hub, manifest.repo_id) / "refs" / "main"
            self.assertEqual(refs_main.read_text(encoding="ascii"), manifest.revision)

            with mock.patch.dict(mm.PINNED_MODEL_MANIFESTS, {manifest.repo_id: manifest}):
                inspected = vf.inspect_local_hf_cache(manifest.repo_id, hub_root=hub, verify_hashes=True)
                self.assertEqual(inspected["status"], "CACHED_VERIFIED")
                self.assertTrue(inspected["verified"])

    def test_fetch_fallback_to_modelscope_mock_and_offline_fail_closed(self) -> None:
        manifest, files_bytes = self._make_mini_manifest()
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            hub = root / "hf_hub"
            staging_root = root / "ms_staging"

            with mock.patch.dict(mm.PINNED_MODEL_MANIFESTS, {manifest.repo_id: manifest}):
                with self.assertRaises(FileNotFoundError):
                    vf.fetch_verified_model(
                        manifest.repo_id,
                        hub_root=hub,
                        staging_root=staging_root,
                        allow_network=False,
                    )

                def _fake_ms_download(m: mm.PinnedModelManifest, sdir: Path, **_: object) -> None:
                    sdir.mkdir(parents=True, exist_ok=True)
                    for fn, raw in files_bytes.items():
                        (sdir / fn).write_bytes(raw)

                with (
                    mock.patch.object(vf, "_download_from_hf_primary", side_effect=TimeoutError("TLS timeout")),
                    mock.patch.object(vf, "_download_from_modelscope_mirror", side_effect=_fake_ms_download),
                ):
                    res = vf.fetch_verified_model(
                        manifest.repo_id,
                        hub_root=hub,
                        staging_root=staging_root,
                        allow_network=True,
                        prefer_mirror=False,
                    )
                self.assertEqual(res["source"], "modelscope_mirror_verified_against_hf")
                self.assertTrue(res["verified"])
                self.assertEqual(res["symlinks_created"], 0)
                self.assertIn("fallback_reasons", res)


class TestFeasibilityPlan(unittest.TestCase):
    def test_cpu_vs_colab_bf16_routing(self) -> None:
        hw = feasibility_plan.HardwareProbe(
            os_name="Windows",
            cpu_cores=12,
            ram_total_gb=17.0,
            ram_available_gb=11.0,
            free_disk_gb=160.0,
            cuda_available=False,
            cuda_device_name=None,
            cuda_vram_gb=0.0,
            bf16_supported=False,
            colab_cli_available=True,
            colab_cli_exe_sanitized="<LOCAL_PATH>",
            colab_balance_cu=2506.73,
            colab_active_assignments=0,
        )
        e_a = feasibility_plan.evaluate_model_feasibility(mm.get_model_manifest("A"), hw)
        e_b = feasibility_plan.evaluate_model_feasibility(mm.get_model_manifest("B"), hw)
        e_c = feasibility_plan.evaluate_model_feasibility(mm.get_model_manifest("C"), hw)

        self.assertTrue(e_a["local_cpu_feasible"])
        self.assertFalse(e_b["local_cpu_feasible"])
        self.assertEqual(e_b["recommended_target"], "colab_bf16_gpu_required")
        self.assertFalse(e_c["local_cpu_feasible"])
        self.assertEqual(e_c["recommended_target"], "colab_bf16_gpu_required")
        self.assertFalse(e_c["allow_tf32"])

        with tempfile.TemporaryDirectory() as td:
            rep = feasibility_plan.build_feasibility_report(hub_root=Path(td), check_colab=False)
            txt = json.dumps(rep, allow_nan=False)
            self.assertTrue(rep["t4_fp16_forbidden"])
            self.assertEqual(len(rep["models"]), 3)
            self.assertIsNone(re.search(r"(?i)[A-Z]:[/\\]", txt))


class TestColabThreeTracksLauncher(unittest.TestCase):
    def test_bf16_pool_guard_and_remote_scripts(self) -> None:
        self.assertEqual(EXIT_BF16_UNAVAILABLE, 75)
        for label, flags, _ in DEFAULT_BF16_POOLS:
            self.assertNotIn("T4", label.upper())
            self.assertNotIn("T4", [str(f).upper() for f in flags])
        with self.assertRaises(ValueError):
            _validate_bf16_pools([("T4", ("--gpu", "T4"), 30)])

        prep = launcher.build_remote_prep_script(probe_fast_kernels=True)
        self.assertIn("torch.cuda.is_bf16_supported()", prep)
        self.assertIn("Qwen3_5ForConditionalGeneration", prep)
        self.assertIn("transformers>=5.24.0", prep)

        exec_src = launcher.build_remote_exec_script(
            hf_home="/content/hf_cache",
            public_cache_dir="/content/public_datasets",
            mode="all",
            columns=["A", "B", "C"],
        )
        self.assertIn("research.stage16_three_tracks.track1_frozen_hosts.track1_runner", exec_src)
        self.assertIn("research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval", exec_src)
        self.assertIn("allow_tf32 = False", exec_src)
        self.assertIn("remote_exit_code.txt", exec_src)

    def test_stage_bundle_only_and_dry_run_offline(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "out"
            rc = launcher.main(
                [
                    "--mode",
                    "all",
                    "--columns",
                    "A",
                    "B",
                    "C",
                    "--stage-bundle-only",
                    "--out-dir",
                    str(out_dir),
                ]
            )
            self.assertEqual(rc, 0)
            tar_path = out_dir / "stage16_bundle.tar.gz"
            plan_path = out_dir / "colab_dry_run_plan.json"
            self.assertTrue(tar_path.is_file())
            self.assertTrue(plan_path.is_file())

            plan_text = plan_path.read_text(encoding="utf-8")
            self.assertIsNone(re.search(r"(?i)[A-Z]:[/\\]", plan_text))
            plan = json.loads(plan_text)
            self.assertEqual(plan["exit_bf16_unavailable"], 75)
            self.assertTrue(plan["t4_fp16_forbidden"])
            self.assertTrue(plan["use_drive_cache"])

            with tarfile.open(tar_path, "r:gz") as tf:
                names = set(tf.getnames())
            expected = {
                "research/__init__.py",
                "research/stage14_open_signal/__init__.py",
                "research/stage14_open_signal/iq_frontend.py",
                "research/stage14_open_signal/gated_lora.py",
                "research/stage15_track_ca/__init__.py",
                "research/stage15_track_ca/c5_blind/__init__.py",
                "research/stage15_track_ca/c5_blind/c5_panel.py",
                "research/stage16_three_tracks/__init__.py",
                "research/stage16_three_tracks/ops_models/__init__.py",
                "research/stage16_three_tracks/ops_models/model_manifest.py",
                "research/stage16_three_tracks/ops_models/verified_fetcher.py",
                "research/stage16_three_tracks/ops_models/feasibility_plan.py",
                "research/stage16_three_tracks/ops_models/colab_three_tracks_launcher.py",
            }
            self.assertTrue(expected.issubset(names), f"Missing from bundle: {expected - names}")
            self.assertFalse(any("__pycache__" in n or n.endswith(".pyc") for n in names))

    def test_sanitize_downloaded_outputs_scrubs_paths_and_user(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            log_f = out_dir / "run.log"
            json_f = out_dir / "colab_track1_summary.json"
            fake_win_path = "D" + ":\\secret_dir\\weights\\file.bin"
            log_f.write_text(f"Loaded from {fake_win_path}\n", encoding="utf-8")
            json_f.write_text(
                json.dumps({"local_path": fake_win_path, "ok": True}) + "\n",
                encoding="utf-8",
            )
            local_user = os.environ.get("USERNAME", "").strip()
            if local_user:
                (out_dir / "user.txt").write_text(f"user={local_user}\n", encoding="utf-8")

            cleaned = launcher.sanitize_downloaded_outputs(out_dir)
            self.assertIn("run.log", cleaned)
            self.assertIn("colab_track1_summary.json", cleaned)
            self.assertNotIn("D:", log_f.read_text(encoding="utf-8"))
            self.assertNotIn("D:", json_f.read_text(encoding="utf-8"))
            if local_user and (len(local_user) >= 4 or not local_user.isascii()):
                self.assertNotIn(local_user, (out_dir / "user.txt").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
