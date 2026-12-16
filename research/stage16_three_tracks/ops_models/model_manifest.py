"""Pinned HuggingFace Model Manifests & Fail-Closed SHA-256 Verifiers (Stage 16 M4).

All three Stage 16 host models are locked to exact HuggingFace commit revisions,
exact byte sizes, and exact SHA-256 digests (for both LFS weight/tokenizer files
and non-LFS configuration/vocabulary artifacts).
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class PinnedFileSpec:
    """Single pinned file entry inside a model snapshot."""

    filename: str
    size_bytes: int
    sha256: str
    is_lfs: bool
    role: str


@dataclass(frozen=True)
class PinnedModelManifest:
    """Complete pinned snapshot specification for one Stage 16 host model."""

    column: str
    repo_id: str
    revision: str
    architecture: str
    hidden_size: int
    num_layers: int
    thinking_lock: bool
    approx_param_billions: float
    files: tuple[PinnedFileSpec, ...]

    @property
    def total_bytes(self) -> int:
        return sum(f.size_bytes for f in self.files)

    @property
    def weight_bytes(self) -> int:
        return sum(f.size_bytes for f in self.files if f.role == "weights")

    @property
    def filenames(self) -> tuple[str, ...]:
        return tuple(f.filename for f in self.files)


PINNED_MODEL_MANIFESTS: dict[str, PinnedModelManifest] = {
    "Qwen/Qwen2.5-0.5B-Instruct": PinnedModelManifest(
        column="A",
        repo_id="Qwen/Qwen2.5-0.5B-Instruct",
        revision="7ae557604adf67be50417f59c2c2f167def9a775",
        architecture="Qwen2ForCausalLM",
        hidden_size=896,
        num_layers=24,
        thinking_lock=False,
        approx_param_billions=0.49,
        files=(
            PinnedFileSpec(
                filename="config.json",
                size_bytes=659,
                sha256="18e18afcaccafade98daf13a54092927904649e1dd4eba8299ab717d5d94ff45",
                is_lfs=False,
                role="config",
            ),
            PinnedFileSpec(
                filename="generation_config.json",
                size_bytes=242,
                sha256="e558847a8b4402616f1273797b015104dc266fe4b520056fca88823ba8f8ebe6",
                is_lfs=False,
                role="config",
            ),
            PinnedFileSpec(
                filename="model.safetensors",
                size_bytes=988097824,
                sha256="fdf756fa7fcbe7404d5c60e26bff1a0c8b8aa1f72ced49e7dd0210fe288fb7fe",
                is_lfs=True,
                role="weights",
            ),
            PinnedFileSpec(
                filename="tokenizer.json",
                size_bytes=7031645,
                sha256="c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="tokenizer_config.json",
                size_bytes=7305,
                sha256="5b5d4f65d0acd3b2d56a35b56d374a36cbc1c8fa5cf3b3febbbfabf22f359583",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="vocab.json",
                size_bytes=2776833,
                sha256="ca10d7e9fb3ed18575dd1e277a2579c16d108e32f27439684afa0e10b1440910",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="merges.txt",
                size_bytes=1671839,
                sha256="599bab54075088774b1733fde865d5bd747cbcc7a547c5bc12610e874e26f5e3",
                is_lfs=False,
                role="tokenizer",
            ),
        ),
    ),
    "Qwen/Qwen2.5-3B-Instruct": PinnedModelManifest(
        column="B",
        repo_id="Qwen/Qwen2.5-3B-Instruct",
        revision="aa8e72537993ba99e69dfaafa59ed015b17504d1",
        architecture="Qwen2ForCausalLM",
        hidden_size=2048,
        num_layers=36,
        thinking_lock=False,
        approx_param_billions=3.09,
        files=(
            PinnedFileSpec(
                filename="config.json",
                size_bytes=661,
                sha256="eed00b17e22553979d090fa492e587e92885e328914c8e0b0b78f0a0d3576b3b",
                is_lfs=False,
                role="config",
            ),
            PinnedFileSpec(
                filename="generation_config.json",
                size_bytes=242,
                sha256="ea35dfb6fc5051b01114f9b995820d55dab01ed33ee490f6378b442af82c09f9",
                is_lfs=False,
                role="config",
            ),
            PinnedFileSpec(
                filename="model.safetensors.index.json",
                size_bytes=35581,
                sha256="bc8aaa0c87d4335177e01c765f1de0db81661c67c1a72fbfb0d521b09f5ddc56",
                is_lfs=False,
                role="index",
            ),
            PinnedFileSpec(
                filename="model-00001-of-00002.safetensors",
                size_bytes=3968658944,
                sha256="67347b23fb4165b652eb6611f5e1f2a06dfcddba8e909df1b2b0b1857bee06c2",
                is_lfs=True,
                role="weights",
            ),
            PinnedFileSpec(
                filename="model-00002-of-00002.safetensors",
                size_bytes=2203268048,
                sha256="a40d941d0e7e0b966ad8b62bb6d6b7c88cce1299197b599d9d0a4ce59aabfc1d",
                is_lfs=True,
                role="weights",
            ),
            PinnedFileSpec(
                filename="tokenizer.json",
                size_bytes=7031645,
                sha256="c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="tokenizer_config.json",
                size_bytes=7305,
                sha256="5b5d4f65d0acd3b2d56a35b56d374a36cbc1c8fa5cf3b3febbbfabf22f359583",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="vocab.json",
                size_bytes=2776833,
                sha256="ca10d7e9fb3ed18575dd1e277a2579c16d108e32f27439684afa0e10b1440910",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="merges.txt",
                size_bytes=1671839,
                sha256="599bab54075088774b1733fde865d5bd747cbcc7a547c5bc12610e874e26f5e3",
                is_lfs=False,
                role="tokenizer",
            ),
        ),
    ),
    "Qwen/Qwen3.5-4B": PinnedModelManifest(
        column="C",
        repo_id="Qwen/Qwen3.5-4B",
        revision="851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
        architecture="Qwen3_5ForConditionalGeneration",
        hidden_size=2560,
        num_layers=32,
        thinking_lock=True,
        approx_param_billions=4.54,
        files=(
            PinnedFileSpec(
                filename="config.json",
                size_bytes=3161,
                sha256="ddc63e1c717afa86c865bb5e01313d89d72bb53b97ad4a8a03ba8510c0621670",
                is_lfs=False,
                role="config",
            ),
            PinnedFileSpec(
                filename="chat_template.jinja",
                size_bytes=7756,
                sha256="a4aee8afcf2e0711942cf848899be66016f8d14a889ff9ede07bca099c28f715",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="model.safetensors.index.json",
                size_bytes=76196,
                sha256="cf3f798ee02ba45f9622aa8892a47369ab667d0afbf154ee7c2212de42e6302d",
                is_lfs=False,
                role="index",
            ),
            PinnedFileSpec(
                filename="model.safetensors-00001-of-00002.safetensors",
                size_bytes=5329398688,
                sha256="26a93f066e1916adb13453dae5a0c707c0fbc71299ed98779571a907b8e74c61",
                is_lfs=True,
                role="weights",
            ),
            PinnedFileSpec(
                filename="model.safetensors-00002-of-00002.safetensors",
                size_bytes=3990429408,
                sha256="cb544bd9bfae93dc59b0f22b292f5933573854a7f9b97835c67060d7d910e188",
                is_lfs=True,
                role="weights",
            ),
            PinnedFileSpec(
                filename="preprocessor_config.json",
                size_bytes=390,
                sha256="27225450ac9c6529872ee1924fcb0962ff5634834f817040f444118116f4e516",
                is_lfs=False,
                role="preprocessor",
            ),
            PinnedFileSpec(
                filename="video_preprocessor_config.json",
                size_bytes=385,
                sha256="7768af27c1fafa9cc9011c1dc20067e03f8915e03b63504550e11d5066986d13",
                is_lfs=False,
                role="preprocessor",
            ),
            PinnedFileSpec(
                filename="tokenizer.json",
                size_bytes=12807982,
                sha256="5f9e4d4901a92b997e463c1f46055088b6cca5ca61a6522d1b9f64c4bb81cb42",
                is_lfs=True,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="tokenizer_config.json",
                size_bytes=16710,
                sha256="316230d6a809701f4db5ea8f8fc862bc3a6f3229c937c174e674ff3ca0a64ac8",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="vocab.json",
                size_bytes=6722759,
                sha256="ce99b4cb2983d118806ce0a8b777a35b093e2000a503ebde25853284c9dfa003",
                is_lfs=False,
                role="tokenizer",
            ),
            PinnedFileSpec(
                filename="merges.txt",
                size_bytes=3353259,
                sha256="a9d356d7bdf1ef4949e3e748e95b8e10ad9d4e2e838eddc38a0a7b6b94d1db8d",
                is_lfs=False,
                role="tokenizer",
            ),
        ),
    ),
}

COLUMN_TO_REPO: dict[str, str] = {
    manifest.column: repo_id for repo_id, manifest in PINNED_MODEL_MANIFESTS.items()
}


def get_model_manifest(repo_or_column: str) -> PinnedModelManifest:
    """Resolve a pinned manifest by column ('A'|'B'|'C') or exact HuggingFace repo_id."""
    key = repo_or_column.strip()
    if key.upper() in COLUMN_TO_REPO:
        key = COLUMN_TO_REPO[key.upper()]
    if key not in PINNED_MODEL_MANIFESTS:
        raise KeyError(
            f"Unknown model {repo_or_column!r}; expected one of {sorted(COLUMN_TO_REPO)} "
            f"or {sorted(PINNED_MODEL_MANIFESTS)}"
        )
    return PINNED_MODEL_MANIFESTS[key]


def hf_model_cache_dir(hub_root: Path, repo_id: str) -> Path:
    """Return the HuggingFace hub cache directory `models--<org>--<name>`."""
    slug = repo_id.replace("/", "--")
    return Path(hub_root) / f"models--{slug}"


def hf_snapshot_dir(hub_root: Path, repo_id: str, revision: str) -> Path:
    """Return the HuggingFace snapshot directory `models--<org>--<name>/snapshots/<rev>`."""
    return hf_model_cache_dir(hub_root, repo_id) / "snapshots" / revision


def total_manifest_bytes(manifest: PinnedModelManifest) -> int:
    """Return exact sum of pinned file sizes in bytes."""
    return manifest.total_bytes


def _validate_regular_or_hf_blob(path: Path, allow_blob_symlink_dir: Path | None) -> Path:
    if path.is_symlink():
        if allow_blob_symlink_dir is None:
            raise ValueError(f"Symlink forbidden for pinned file {path.name}")
        resolved = path.resolve()
        blob_root = allow_blob_symlink_dir.resolve()
        if resolved.parent != blob_root or not resolved.is_file():
            raise ValueError(f"Symlink outside HF blobs directory forbidden for {path.name}")
        return resolved
    return path


def compute_sha256_streaming(
    path: Path,
    *,
    chunk_size: int = 8 * 1024 * 1024,
    allow_blob_symlink_dir: Path | None = None,
) -> str:
    """Compute hex SHA-256 of a regular file using bounded-memory streaming reads."""
    p = _validate_regular_or_hf_blob(Path(path), allow_blob_symlink_dir)
    if not p.is_file():
        raise FileNotFoundError(f"Missing regular file for SHA-256 verification: {p.name}")
    h = hashlib.sha256()
    with p.open("rb") as fh:
        while True:
            chunk = fh.read(chunk_size)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_file_digest(
    path: Path,
    expected: PinnedFileSpec,
    *,
    chunk_size: int = 8 * 1024 * 1024,
    allow_blob_symlink_dir: Path | None = None,
) -> dict[str, Any]:
    """Fail-closed verification of one file's non-symlink status, byte size, and SHA-256."""
    p = _validate_regular_or_hf_blob(Path(path), allow_blob_symlink_dir)
    if not p.is_file():
        raise FileNotFoundError(f"Missing pinned file {expected.filename}")
    actual_size = int(p.stat().st_size)
    if actual_size != expected.size_bytes:
        raise ValueError(
            f"Byte size mismatch for {expected.filename}: "
            f"expected {expected.size_bytes}, got {actual_size}"
        )
    actual_sha = compute_sha256_streaming(
        p,
        chunk_size=chunk_size,
        allow_blob_symlink_dir=allow_blob_symlink_dir,
    )
    if actual_sha != expected.sha256:
        raise ValueError(
            f"SHA-256 mismatch for {expected.filename}: "
            f"expected {expected.sha256}, got {actual_sha}"
        )
    return {
        "filename": expected.filename,
        "size_bytes": actual_size,
        "sha256": actual_sha,
        "verified": True,
    }


def verify_snapshot_dir(
    snapshot_dir: Path,
    manifest: PinnedModelManifest,
    *,
    chunk_size: int = 8 * 1024 * 1024,
    allow_blob_symlink_dir: Path | None = None,
) -> dict[str, Any]:
    """Verify every pinned file inside ``snapshot_dir`` against ``manifest`` (fail closed)."""
    root = Path(snapshot_dir)
    if root.is_symlink():
        raise ValueError("Snapshot directory must not be a symlink")
    if not root.is_dir():
        raise FileNotFoundError("Snapshot directory does not exist")

    file_reports: list[dict[str, Any]] = []
    for spec in manifest.files:
        file_reports.append(
            verify_file_digest(
                root / spec.filename,
                spec,
                chunk_size=chunk_size,
                allow_blob_symlink_dir=allow_blob_symlink_dir,
            )
        )

    return {
        "column": manifest.column,
        "repo_id": manifest.repo_id,
        "revision": manifest.revision,
        "verified_files": len(file_reports),
        "total_bytes": manifest.total_bytes,
        "files": file_reports,
    }
