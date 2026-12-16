"""Frozen 3-column host adapter, explicit loaders, BPE/thinking guards, and cache accounting."""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import inspect
from typing import Any, Literal, Mapping, Sequence

import torch
import torch.nn as nn

from research.stage14_open_signal.gated_lora import (
    QWEN35_FULL_ATTN_LAYER_INDICES,
    clone_session_cache,
)

PrefillMode = Literal["isolated_per_query", "shared_parent_cache"]


class BlockedInterfaceError(RuntimeError):
    """Raised when a frozen host fails continuous inputs_embeds consumption."""


@dataclass(frozen=True)
class HostColumnSpec:
    """Locked specification for one Track 1 host column."""

    column_id: str
    repo_id: str
    revision: str
    arch: str
    loader_kind: Literal["auto_causal_lm", "qwen3_5_conditional_generation"]
    hidden_size: int
    num_layers: int
    thinking_lock: bool
    prelocked_layers: tuple[int, ...]
    attribution_note: str


HOST_COLUMNS: dict[str, HostColumnSpec] = {
    "A": HostColumnSpec(
        column_id="A",
        repo_id="Qwen/Qwen2.5-0.5B-Instruct",
        revision="7ae557604adf67be50417f59c2c2f167def9a775",
        arch="Qwen2ForCausalLM",
        loader_kind="auto_causal_lm",
        hidden_size=896,
        num_layers=24,
        thinking_lock=False,
        prelocked_layers=(0, 6, 12, 18, 23),
        attribution_note="Baseline 0.5B column.",
    ),
    "B": HostColumnSpec(
        column_id="B",
        repo_id="Qwen/Qwen2.5-3B-Instruct",
        revision="aa8e72537993ba99e69dfaafa59ed015b17504d1",
        arch="Qwen2ForCausalLM",
        loader_kind="auto_causal_lm",
        hidden_size=2048,
        num_layers=36,
        thinking_lock=False,
        prelocked_layers=(0, 9, 18, 27, 35),
        attribution_note="In-family scale association vs A (not a single-variable causal proof).",
    ),
    "C": HostColumnSpec(
        column_id="C",
        repo_id="Qwen/Qwen3.5-4B",
        revision="851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
        arch="Qwen3_5ForConditionalGeneration",
        loader_kind="qwen3_5_conditional_generation",
        hidden_size=2560,
        num_layers=32,
        thinking_lock=True,
        prelocked_layers=(0, 7, 15, 23, 31),
        attribution_note="Whole-system comparison vs A (distinct architecture + tokenizer + training).",
    ),
}


def canon_zero_f32(t: torch.Tensor) -> torch.Tensor:
    """Normalize -0.0 -> +0.0 on FP32 contiguous tensor and verify finiteness."""
    x = t.to(dtype=torch.float32).contiguous()
    if not bool(torch.isfinite(x).all().item()):
        raise ValueError("Non-finite tensor encountered")
    return torch.where(x == 0.0, torch.zeros_like(x), x).contiguous()


def resolve_hidden_size(model: nn.Module) -> int:
    """Resolve text hidden_size from model.config first, then model.config.text_config."""
    cfg = getattr(model, "config", None)
    if cfg is None:
        raise ValueError("Model has no .config attribute")
    val = getattr(cfg, "hidden_size", None)
    if val is None:
        text_cfg = getattr(cfg, "text_config", None)
        if text_cfg is not None:
            val = getattr(text_cfg, "hidden_size", None)
    if val is None or int(val) <= 0:
        raise ValueError("Unable to resolve positive hidden_size from config or config.text_config")
    return int(val)


def resolve_num_layers(model: nn.Module) -> int:
    """Resolve text num_hidden_layers from model.config first, then model.config.text_config."""
    cfg = getattr(model, "config", None)
    if cfg is None:
        raise ValueError("Model has no .config attribute")
    val = getattr(cfg, "num_hidden_layers", None)
    if val is None:
        text_cfg = getattr(cfg, "text_config", None)
        if text_cfg is not None:
            val = getattr(text_cfg, "num_hidden_layers", None)
    if val is None or int(val) <= 0:
        raise ValueError("Unable to resolve positive num_hidden_layers from config or config.text_config")
    return int(val)


def resolve_text_config(model: nn.Module) -> Any:
    """Return text_config if present on model.config, otherwise model.config."""
    cfg = getattr(model, "config", None)
    if cfg is None:
        return None
    text_cfg = getattr(cfg, "text_config", None)
    return text_cfg if text_cfg is not None else cfg


def embed_tokens(model: nn.Module, input_ids: torch.Tensor) -> torch.Tensor:
    """Embed token IDs via model.get_input_embeddings()."""
    emb_layer = model.get_input_embeddings()
    if emb_layer is None:
        raise ValueError("Model get_input_embeddings() returned None")
    return emb_layer(input_ids)


def full_tensor_sha256(model: nn.Module) -> str:
    """Exact full-tensor byte-by-byte SHA-256 across all sorted parameters and buffers."""
    h = hashlib.sha256()
    for kind, items in (
        ("param", sorted(model.named_parameters(), key=lambda kv: kv[0])),
        ("buffer", sorted(model.named_buffers(), key=lambda kv: kv[0])),
    ):
        for name, tensor in items:
            h.update(f"{kind}:{name}".encode("utf-8"))
            arr = tensor.detach().cpu().contiguous()
            h.update(str(tuple(arr.shape)).encode("utf-8"))
            h.update(str(arr.dtype).encode("utf-8"))
            raw_bytes = arr.reshape(-1).view(torch.uint8).numpy().tobytes()
            h.update(raw_bytes)
    return h.hexdigest()


def measure_cache_state_bytes(
    cache: Any,
    *,
    full_attn_layers: frozenset[int] | None = None,
) -> dict[str, int]:
    """Measure KV cache bytes and DeltaNet conv/recurrent state bytes on a cache object."""
    if cache is None:
        return {
            "num_layers": 0,
            "kv_cache_bytes": 0,
            "deltanet_conv_bytes": 0,
            "deltanet_recurrent_bytes": 0,
            "total_cache_bytes": 0,
        }

    if isinstance(cache, (list, tuple)):
        kv_bytes = 0
        conv_bytes = 0
        rec_bytes = 0
        for idx, entry in enumerate(cache):
            if not (isinstance(entry, (list, tuple)) and len(entry) == 2):
                continue
            t0, t1 = entry
            b0 = int(t0.numel() * t0.element_size()) if torch.is_tensor(t0) else 0
            b1 = int(t1.numel() * t1.element_size()) if torch.is_tensor(t1) else 0
            if full_attn_layers is not None and idx not in full_attn_layers:
                conv_bytes += b0
                rec_bytes += b1
            else:
                kv_bytes += b0 + b1
        return {
            "num_layers": len(cache),
            "kv_cache_bytes": kv_bytes,
            "deltanet_conv_bytes": conv_bytes,
            "deltanet_recurrent_bytes": rec_bytes,
            "total_cache_bytes": kv_bytes + conv_bytes + rec_bytes,
        }

    layers = getattr(cache, "layers", None)
    if layers is None:
        return {
            "num_layers": 0,
            "kv_cache_bytes": 0,
            "deltanet_conv_bytes": 0,
            "deltanet_recurrent_bytes": 0,
            "total_cache_bytes": 0,
        }

    kv_bytes = 0
    conv_bytes = 0
    rec_bytes = 0
    for layer in layers:
        keys = getattr(layer, "keys", None)
        vals = getattr(layer, "values", None)
        if torch.is_tensor(keys):
            kv_bytes += int(keys.numel() * keys.element_size())
        if torch.is_tensor(vals):
            kv_bytes += int(vals.numel() * vals.element_size())

        conv_states = getattr(layer, "conv_states", None)
        if isinstance(conv_states, Mapping):
            for st in conv_states.values():
                if torch.is_tensor(st):
                    conv_bytes += int(st.numel() * st.element_size())
        elif isinstance(conv_states, (list, tuple)):
            for st in conv_states:
                if torch.is_tensor(st):
                    conv_bytes += int(st.numel() * st.element_size())
        elif torch.is_tensor(conv_states):
            conv_bytes += int(conv_states.numel() * conv_states.element_size())

        rec_states = getattr(layer, "recurrent_states", None)
        if isinstance(rec_states, Mapping):
            for st in rec_states.values():
                if torch.is_tensor(st):
                    rec_bytes += int(st.numel() * st.element_size())
        elif isinstance(rec_states, (list, tuple)):
            for st in rec_states:
                if torch.is_tensor(st):
                    rec_bytes += int(st.numel() * st.element_size())
        elif torch.is_tensor(rec_states):
            rec_bytes += int(rec_states.numel() * rec_states.element_size())

    return {
        "num_layers": len(layers),
        "kv_cache_bytes": kv_bytes,
        "deltanet_conv_bytes": conv_bytes,
        "deltanet_recurrent_bytes": rec_bytes,
        "total_cache_bytes": kv_bytes + conv_bytes + rec_bytes,
    }


def _supports_apply_chat_kwarg(tokenizer: Any, kwarg: str) -> bool:
    try:
        params = inspect.signature(tokenizer.apply_chat_template).parameters
    except Exception:
        return False
    if kwarg in params:
        return True
    return any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values())


def assert_no_unclosed_think_boundary(rendered: str) -> None:
    """Assert no unclosed <think> exists at the rendered prompt generation boundary."""
    n_open = rendered.count("<think>")
    n_close = rendered.count("</think>")
    last_open = rendered.rfind("<think>")
    last_close = rendered.rfind("</think>")
    if n_open > n_close or (last_open != -1 and last_open > last_close):
        raise RuntimeError(
            "Unclosed <think> tag detected at rendered prompt generation boundary "
            f"(open={n_open}, close={n_close}, last_open={last_open}, last_close={last_close})"
        )


def assert_zero_thinking_tokens(tokenizer: Any, gen_token_ids: Sequence[int]) -> dict[str, Any]:
    """Assert ZERO <think> / </think> tokens in raw uncleaned gen_token_ids."""
    raw_ids = [int(t) for t in gen_token_ids]
    special_ids: set[int] = set()
    unk_id = getattr(tokenizer, "unk_token_id", None)
    for tok_str in ("<think>", "</think>"):
        try:
            tid = tokenizer.convert_tokens_to_ids(tok_str)
            if isinstance(tid, int) and tid >= 0 and (unk_id is None or tid != int(unk_id)):
                special_ids.add(int(tid))
        except Exception:
            pass
    leaked_id_hits = sum(1 for tid in raw_ids if tid in special_ids)
    raw_uncleaned = str(tokenizer.decode(raw_ids, skip_special_tokens=False))
    leaked_str_hits = raw_uncleaned.count("<think>") + raw_uncleaned.count("</think>")
    leaked = max(leaked_id_hits, leaked_str_hits)
    if leaked > 0:
        raise RuntimeError(
            f"Thinking token leak detected in raw generated IDs: leaked={leaked}, raw={raw_uncleaned!r}"
        )
    return {"thinking_tokens_leaked": 0, "raw_uncleaned_text": raw_uncleaned}


def build_chat_segments(
    tokenizer: Any,
    messages: Sequence[Mapping[str, str]],
    *,
    sentinels: Sequence[str] = (),
    enable_thinking: bool = False,
) -> dict[str, Any]:
    """Render chat template with enable_thinking=False when supported and split at sentinels."""
    msg_list = [{"role": str(m["role"]), "content": str(m["content"])} for m in messages]
    kwargs: dict[str, Any] = {"tokenize": False, "add_generation_prompt": True}
    if _supports_apply_chat_kwarg(tokenizer, "enable_thinking"):
        kwargs["enable_thinking"] = bool(enable_thinking)
    try:
        rendered = str(tokenizer.apply_chat_template(msg_list, **kwargs))
    except TypeError:
        kwargs.pop("enable_thinking", None)
        rendered = str(tokenizer.apply_chat_template(msg_list, **kwargs))

    if not enable_thinking:
        assert_no_unclosed_think_boundary(rendered)

    segments_text: list[str] = []
    rest = rendered
    for s_tok in sentinels:
        parts = rest.split(s_tok, 1)
        if len(parts) != 2:
            raise RuntimeError(f"Chat template sentinel split failed for {s_tok!r}")
        segments_text.append(parts[0])
        rest = parts[1]
    segments_text.append(rest)

    segment_ids = [
        [int(x) for x in tokenizer.encode(seg, add_special_tokens=False)]
        for seg in segments_text
    ]
    return {
        "rendered": rendered,
        "segments_text": segments_text,
        "segment_ids": segment_ids,
        "enable_thinking_passed": "enable_thinking" in kwargs,
    }


def resolve_choice_token_ids(
    tokenizer: Any,
    prompt_tail: str,
    *,
    choices: tuple[str, str] = ("A", "B"),
) -> dict[str, Any]:
    """Verify encode(prompt_tail + letter)[:-1] == encode(prompt_tail) for all choices.

    Normalizes trailing boundary whitespace if BPE merges the boundary (e.g. "Answer:" + "A"),
    and never substitutes bare encode(letter)[0] when context-merged.
    """
    candidates: list[tuple[str, bool]] = [(prompt_tail, False)]
    stripped_ws = prompt_tail.rstrip(" \t")
    if stripped_ws != prompt_tail:
        candidates.append((stripped_ws, True))
    if not prompt_tail.endswith("\n"):
        candidates.append((stripped_ws + "\n", True))
    if not prompt_tail.endswith(" "):
        candidates.append((stripped_ws + " ", True))

    seen: set[str] = set()
    for cand_tail, normalized in candidates:
        if cand_tail in seen:
            continue
        seen.add(cand_tail)
        base_ids = [int(x) for x in tokenizer.encode(cand_tail, add_special_tokens=False)]
        resolved: dict[str, int] = {}
        ok = True
        for letter in choices:
            full_ids = [int(x) for x in tokenizer.encode(cand_tail + letter, add_special_tokens=False)]
            if len(full_ids) != len(base_ids) + 1 or full_ids[:-1] != base_ids:
                ok = False
                break
            resolved[letter] = int(full_ids[-1])
        if ok:
            return {
                "normalized_prompt_tail": cand_tail,
                "boundary_normalized": normalized,
                "token_ids": resolved,
                "prefix_invariant": True,
            }

    raise RuntimeError(
        f"BPE choice-token prefix invariance failed for prompt_tail={prompt_tail!r} and choices={choices}"
    )


def _forward_accepts_kwarg(model: nn.Module, kwarg: str) -> bool:
    try:
        return kwarg in inspect.signature(model.forward).parameters
    except Exception:
        return False


def _extract_cache_from_output(out: Any) -> Any:
    cache = getattr(out, "cache", None)
    if cache is None:
        cache = getattr(out, "past_key_values", None)
    if cache is None and isinstance(out, Mapping):
        cache = out.get("cache", out.get("past_key_values"))
    return cache


def _extract_eos_ids(model: nn.Module, tokenizer: Any) -> set[int]:
    eos_ids: set[int] = set()
    gen_cfg = getattr(model, "generation_config", None)
    if gen_cfg is not None:
        raw_eos = getattr(gen_cfg, "eos_token_id", None)
        if isinstance(raw_eos, (list, tuple, set)):
            eos_ids.update(int(x) for x in raw_eos if x is not None)
        elif raw_eos is not None:
            eos_ids.add(int(raw_eos))
    tok_eos = getattr(tokenizer, "eos_token_id", None)
    if tok_eos is not None:
        eos_ids.add(int(tok_eos))
    return eos_ids


def parse_choice_letter(text: str) -> str:
    """Strip ONLY predeclared ASCII whitespace (space, tab, CR, LF) and accept exact 'A' or 'B'."""
    s = text.strip(" \t\r\n")
    if s in ("A", "B"):
        return s
    return "INVALID"


class HostAdapter:
    """Unified frozen host interface across Columns A (0.5B), B (3B), C (4B), and CPU mocks."""

    def __init__(
        self,
        *,
        column_spec: HostColumnSpec,
        model: nn.Module,
        tokenizer: Any,
        device: torch.device | str = "cpu",
        dtype: torch.dtype = torch.float32,
        is_mock: bool = False,
        file_digests: dict[str, dict[str, Any]] | None = None,
    ) -> None:
        self.column_spec = column_spec
        self.model = model
        self.tokenizer = tokenizer
        self.device = torch.device(device)
        self.dtype = dtype
        self.is_mock = bool(is_mock)
        self.file_digests = dict(file_digests or {})

        self.model.eval()
        for p in self.model.parameters():
            p.requires_grad_(False)

        self.hidden_size = resolve_hidden_size(self.model)
        self.num_layers = resolve_num_layers(self.model)
        self.text_config = resolve_text_config(self.model)
        self.uses_cache_kwarg = _forward_accepts_kwarg(self.model, "cache")
        self.uses_pkv_kwarg = _forward_accepts_kwarg(self.model, "past_key_values")
        self.eos_ids = _extract_eos_ids(self.model, self.tokenizer)

        layer_types = getattr(self.text_config, "layer_types", None)
        if layer_types is not None:
            self.full_attn_layers: frozenset[int] = frozenset(
                i for i, lt in enumerate(layer_types) if lt == "full_attention"
            )
        elif self.column_spec.loader_kind == "qwen3_5_conditional_generation" and self.num_layers == 32:
            self.full_attn_layers = QWEN35_FULL_ATTN_LAYER_INDICES
        else:
            self.full_attn_layers = frozenset(range(self.num_layers))

        self.param_sha256_before = full_tensor_sha256(self.model)

    @classmethod
    def from_pretrained(
        cls,
        column_id: str,
        *,
        device: torch.device | str = "cpu",
        dtype: torch.dtype = torch.float32,
        local_files_only: bool = False,
    ) -> HostAdapter:
        if column_id not in HOST_COLUMNS:
            raise KeyError(f"Unknown column_id={column_id!r}; expected one of {sorted(HOST_COLUMNS)}")
        spec = HOST_COLUMNS[column_id]

        import transformers
        from huggingface_hub import snapshot_download
        from transformers import AutoModelForCausalLM, AutoTokenizer

        allow_patterns = ["*.json", "*.safetensors", "vocab.json", "merges.txt", "*.jinja", "*.txt"]
        try:
            model_dir = snapshot_download(
                repo_id=spec.repo_id,
                revision=spec.revision,
                allow_patterns=allow_patterns,
                local_files_only=True,
            )
        except Exception:
            if local_files_only:
                raise
            model_dir = snapshot_download(
                repo_id=spec.repo_id,
                revision=spec.revision,
                allow_patterns=allow_patterns,
                local_files_only=False,
            )

        tokenizer = AutoTokenizer.from_pretrained(model_dir, local_files_only=True, trust_remote_code=False)
        if spec.loader_kind == "qwen3_5_conditional_generation":
            qwen35_cls = getattr(transformers, "Qwen3_5ForConditionalGeneration", None)
            if qwen35_cls is None:
                raise ImportError("transformers.Qwen3_5ForConditionalGeneration is unavailable in this environment")
            loader = qwen35_cls
        else:
            loader = AutoModelForCausalLM

        try:
            model = loader.from_pretrained(
                model_dir,
                dtype=dtype,
                low_cpu_mem_usage=True,
                local_files_only=True,
                trust_remote_code=False,
            )
        except TypeError:
            model = loader.from_pretrained(
                model_dir,
                torch_dtype=dtype,
                low_cpu_mem_usage=True,
                local_files_only=True,
                trust_remote_code=False,
            )

        model = model.to(device=torch.device(device), dtype=dtype)
        return cls(
            column_spec=spec,
            model=model,
            tokenizer=tokenizer,
            device=device,
            dtype=dtype,
            is_mock=False,
        )

    @property
    def embed_weight(self) -> torch.Tensor:
        return self.model.get_input_embeddings().weight

    def embed_tokens(self, input_ids: torch.Tensor) -> torch.Tensor:
        emb = embed_tokens(self.model, input_ids.to(device=self.device))
        return emb.to(dtype=self.dtype)

    def full_tensor_sha256(self) -> str:
        return full_tensor_sha256(self.model)

    def _call_model(
        self,
        *,
        inputs_embeds: torch.Tensor | None = None,
        input_ids: torch.Tensor | None = None,
        attention_mask: torch.Tensor,
        position_ids: torch.Tensor,
        cache: Any = None,
        use_cache: bool = True,
        output_hidden_states: bool = False,
    ) -> Any:
        kwargs: dict[str, Any] = {
            "attention_mask": attention_mask,
            "position_ids": position_ids,
            "use_cache": bool(use_cache),
            "return_dict": True,
        }
        if inputs_embeds is not None:
            kwargs["inputs_embeds"] = inputs_embeds
        if input_ids is not None:
            kwargs["input_ids"] = input_ids
        if output_hidden_states:
            kwargs["output_hidden_states"] = True
        if cache is not None:
            if self.uses_cache_kwarg:
                kwargs["cache"] = cache
            elif self.uses_pkv_kwarg:
                kwargs["past_key_values"] = cache
            else:
                kwargs["cache"] = cache
        return self.model(**kwargs)

    def probe_inputs_embeds_interface(self) -> tuple[bool, str | None]:
        """Verify continuous inputs_embeds forward succeeds with explicit 2D position_ids."""
        probe_emb = torch.zeros((1, 2, self.hidden_size), dtype=self.dtype, device=self.device)
        attn_mask = torch.ones((1, 2), dtype=torch.long, device=self.device)
        pos_ids = torch.arange(2, dtype=torch.long, device=self.device).unsqueeze(0)
        try:
            with torch.no_grad():
                out = self._call_model(
                    inputs_embeds=probe_emb,
                    attention_mask=attn_mask,
                    position_ids=pos_ids,
                    use_cache=False,
                )
            if getattr(out, "logits", None) is None:
                return False, "Host output missing .logits"
            return True, None
        except Exception as exc:
            return False, f"{type(exc).__name__}: {exc}"

    @torch.no_grad()
    def forward_and_greedy_decode(
        self,
        inputs_embeds: torch.Tensor,
        token_id_a: int,
        token_id_b: int,
        *,
        capture_layers: Sequence[int] = (),
        max_new_tokens: int = 4,
        parent_cache: Any = None,
        parent_seq_len: int = 0,
    ) -> dict[str, Any]:
        """Run isolated or cloned-parent forward + greedy decode with explicit 2D position_ids."""
        if inputs_embeds.ndim != 3 or int(inputs_embeds.shape[0]) != 1:
            raise ValueError(f"Expected inputs_embeds shape (1, S, H), got {tuple(inputs_embeds.shape)}")

        emb = inputs_embeds.to(device=self.device, dtype=self.dtype)
        q_len = int(emb.shape[1])
        total_seq = int(parent_seq_len) + q_len
        attn_mask = torch.ones((1, total_seq), dtype=torch.long, device=self.device)
        pos_ids = torch.arange(parent_seq_len, total_seq, dtype=torch.long, device=self.device).unsqueeze(0)

        try:
            out = self._call_model(
                inputs_embeds=emb,
                attention_mask=attn_mask,
                position_ids=pos_ids,
                cache=parent_cache,
                use_cache=True,
                output_hidden_states=bool(capture_layers),
            )
        except Exception as exc:
            return {
                "status": "BLOCKED_INTERFACE",
                "error": f"{type(exc).__name__}: {exc}",
                "raw_text": "",
                "parsed": "INVALID",
                "legal": False,
                "forced_pred": "TIE",
                "logit_a": 0.0,
                "logit_b": 0.0,
                "gen_token_ids": [],
                "thinking_tokens_leaked": 0,
                "captured_hidden": {},
                "cache_state_bytes": measure_cache_state_bytes(None),
            }

        first_logits = out.logits[0, -1, :].detach().to(device="cpu", dtype=torch.float32)
        logit_a = float(first_logits[int(token_id_a)].item())
        logit_b = float(first_logits[int(token_id_b)].item())
        forced_pred = "A" if logit_a > logit_b else ("B" if logit_b > logit_a else "TIE")

        captured: dict[int, torch.Tensor] = {}
        if capture_layers and getattr(out, "hidden_states", None) is not None:
            for layer_idx in capture_layers:
                if layer_idx + 1 < len(out.hidden_states):
                    captured[layer_idx] = canon_zero_f32(out.hidden_states[layer_idx + 1][0, -1, :].detach().cpu())

        past = _extract_cache_from_output(out)
        next_id = int(torch.argmax(first_logits).item())
        gen_ids: list[int] = []
        cur_len = total_seq

        for _ in range(int(max_new_tokens)):
            if next_id in self.eos_ids:
                break
            gen_ids.append(next_id)
            if len(gen_ids) >= int(max_new_tokens):
                break
            step_mask = torch.ones((1, cur_len + 1), dtype=torch.long, device=self.device)
            step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=self.device)
            step_ids = torch.tensor([[next_id]], dtype=torch.long, device=self.device)
            step_emb = self.embed_tokens(step_ids)
            step_out = self._call_model(
                inputs_embeds=step_emb,
                attention_mask=step_mask,
                position_ids=step_pos,
                cache=past,
                use_cache=True,
            )
            past = _extract_cache_from_output(step_out)
            cur_len += 1
            next_id = int(torch.argmax(step_out.logits[0, -1, :].detach().cpu()).item())

        think_check = assert_zero_thinking_tokens(self.tokenizer, gen_ids)
        raw_text = str(self.tokenizer.decode(gen_ids, skip_special_tokens=True))
        parsed = parse_choice_letter(raw_text)
        cache_bytes = measure_cache_state_bytes(past, full_attn_layers=self.full_attn_layers)

        return {
            "status": "OK",
            "raw_text": raw_text,
            "parsed": parsed,
            "legal": parsed in ("A", "B"),
            "forced_pred": forced_pred,
            "logit_a": logit_a,
            "logit_b": logit_b,
            "first_logits": first_logits,
            "gen_token_ids": gen_ids,
            "thinking_tokens_leaked": think_check["thinking_tokens_leaked"],
            "captured_hidden": captured,
            "cache_state_bytes": cache_bytes,
        }

    @torch.no_grad()
    def prefill_parent_cache(self, parent_embeds: torch.Tensor) -> tuple[Any, int]:
        """Prefill an immutable parent prefix and return (cache, parent_seq_len)."""
        emb = parent_embeds.to(device=self.device, dtype=self.dtype)
        seq_len = int(emb.shape[1])
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=self.device)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=self.device).unsqueeze(0)
        out = self._call_model(
            inputs_embeds=emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=True,
        )
        cache = _extract_cache_from_output(out)
        if cache is None:
            raise RuntimeError("Host did not return cache during prefill_parent_cache")
        return cache, seq_len

    def clone_parent_cache(self, parent_cache: Any) -> Any:
        """Deep-clone parent cache with zero buffer aliasing via stage14 clone_session_cache."""
        return clone_session_cache(
            parent_cache,
            text_config=self.text_config,
            full_attn_layers=self.full_attn_layers,
            expected_num_layers=self.num_layers,
        )

    @torch.no_grad()
    def verify_shared_parent_cache_contract(
        self,
        parent_embeds: torch.Tensor,
        query_a_embeds: torch.Tensor,
        query_b_embeds: torch.Tensor,
        token_id_a: int,
        token_id_b: int,
    ) -> dict[str, Any]:
        """Verify shared_parent_cache order invariance & full-prefix recomputation parity."""
        parent_cache, p_len = self.prefill_parent_cache(parent_embeds)

        # Order 1: A then B
        c_a1 = self.clone_parent_cache(parent_cache)
        c_b1 = self.clone_parent_cache(parent_cache)
        out_a1 = self.forward_and_greedy_decode(
            query_a_embeds, token_id_a, token_id_b, parent_cache=c_a1, parent_seq_len=p_len
        )
        out_b1 = self.forward_and_greedy_decode(
            query_b_embeds, token_id_a, token_id_b, parent_cache=c_b1, parent_seq_len=p_len
        )

        # Order 2: B then A
        c_b2 = self.clone_parent_cache(parent_cache)
        c_a2 = self.clone_parent_cache(parent_cache)
        out_b2 = self.forward_and_greedy_decode(
            query_b_embeds, token_id_a, token_id_b, parent_cache=c_b2, parent_seq_len=p_len
        )
        out_a2 = self.forward_and_greedy_decode(
            query_a_embeds, token_id_a, token_id_b, parent_cache=c_a2, parent_seq_len=p_len
        )

        perm_inv_a = bool(torch.equal(out_a1["first_logits"], out_a2["first_logits"]))
        perm_inv_b = bool(torch.equal(out_b1["first_logits"], out_b2["first_logits"]))

        # Full-prefix recomputation parity
        full_a = torch.cat([parent_embeds.to(device=self.device, dtype=self.dtype), query_a_embeds.to(device=self.device, dtype=self.dtype)], dim=1)
        full_b = torch.cat([parent_embeds.to(device=self.device, dtype=self.dtype), query_b_embeds.to(device=self.device, dtype=self.dtype)], dim=1)
        ref_a = self.forward_and_greedy_decode(full_a, token_id_a, token_id_b)
        ref_b = self.forward_and_greedy_decode(full_b, token_id_a, token_id_b)

        diff_a = (out_a1["first_logits"] - ref_a["first_logits"]).abs()
        diff_b = (out_b1["first_logits"] - ref_b["first_logits"]).abs()
        max_abs_diff = float(max(diff_a.max().item(), diff_b.max().item()))
        median_abs_diff = float(torch.cat([diff_a, diff_b]).median().item())

        top1_a = float(int(out_a1["first_logits"].argmax().item() == ref_a["first_logits"].argmax().item()))
        top1_b = float(int(out_b1["first_logits"].argmax().item() == ref_b["first_logits"].argmax().item()))
        top1_agreement = 0.5 * (top1_a + top1_b)

        if self.dtype == torch.float32:
            parity_passed = max_abs_diff <= 1e-5
        else:
            parity_passed = top1_agreement >= 0.90

        return {
            "permutation_invariant": perm_inv_a and perm_inv_b,
            "max_abs_logit_diff": max_abs_diff,
            "median_abs_logit_diff": median_abs_diff,
            "top1_agreement": top1_agreement,
            "dtype": str(self.dtype),
            "parity_passed": bool(perm_inv_a and perm_inv_b and parity_passed),
            "parent_cache_bytes": measure_cache_state_bytes(parent_cache, full_attn_layers=self.full_attn_layers),
        }


class MockHostTextConfig:
    """Minimal text config matching Qwen2 or Qwen3.5 text_config attributes."""

    def __init__(
        self,
        *,
        vocab_size: int = 256,
        hidden_size: int = 320,
        num_hidden_layers: int = 4,
        layer_types: Sequence[str] | None = None,
    ) -> None:
        self.vocab_size = int(vocab_size)
        self.hidden_size = int(hidden_size)
        self.num_hidden_layers = int(num_hidden_layers)
        if layer_types is None:
            self.layer_types = ["full_attention"] * self.num_hidden_layers
        else:
            self.layer_types = list(layer_types)


class MockHostConfig:
    """Minimal host config; nests text_config for Qwen3_5ForConditionalGeneration mock."""

    def __init__(
        self,
        *,
        text_config: MockHostTextConfig,
        nest_text_config: bool = False,
    ) -> None:
        if nest_text_config:
            self.text_config = text_config
        else:
            self.vocab_size = text_config.vocab_size
            self.hidden_size = text_config.hidden_size
            self.num_hidden_layers = text_config.num_hidden_layers
            self.layer_types = list(text_config.layer_types)


class MockTokenizer:
    """Deterministic offline tokenizer supporting ChatML, thinking lock, and BPE merge simulation."""

    def __init__(self, *, thinking_lock: bool = False, simulate_colon_merge: bool = True) -> None:
        self.thinking_lock = bool(thinking_lock)
        self.simulate_colon_merge = bool(simulate_colon_merge)
        self.eos_token_id = 0
        self.unk_token_id = 1
        self._special_tokens = {
            "<|endoftext|>": 0,
            "<unk>": 1,
            "<|im_start|>": 2,
            "<|im_end|>": 3,
            "<think>": 4,
            "</think>": 5,
            "Answer:": 6,
            "Answer:A": 7,
            "Answer:B": 8,
            " A": 9,
            " B": 10,
            "A": 65,
            "B": 66,
        }
        self._id_to_tok: dict[int, str] = {v: k for k, v in self._special_tokens.items()}
        for code in range(32, 127):
            ch = chr(code)
            if ch not in self._special_tokens:
                tid = 100 + code
                self._id_to_tok[tid] = ch

    def convert_tokens_to_ids(self, token: str) -> int:
        if token in self._special_tokens:
            return self._special_tokens[token]
        if len(token) == 1 and 32 <= ord(token) < 127:
            return 100 + ord(token)
        return self.unk_token_id

    def apply_chat_template(
        self,
        conversation: Sequence[Mapping[str, str]],
        *,
        tokenize: bool = False,
        add_generation_prompt: bool = True,
        enable_thinking: bool = False,
    ) -> str | list[int]:
        parts: list[str] = []
        for msg in conversation:
            parts.append(f"<|im_start|>{msg['role']}\n{msg['content']}<|im_end|>\n")
        if add_generation_prompt:
            parts.append("<|im_start|>assistant\n")
            if self.thinking_lock:
                if enable_thinking:
                    parts.append("<think>\n")
                else:
                    parts.append("<think>\n\n</think>\n\n")
        rendered = "".join(parts)
        if tokenize:
            return self.encode(rendered, add_special_tokens=False)
        return rendered

    def encode(self, text: str, *, add_special_tokens: bool = False) -> list[int]:
        del add_special_tokens
        ids: list[int] = []
        i = 0
        n = len(text)
        multi = ["<|endoftext|>", "<|im_start|>", "<|im_end|>", "<think>", "</think>"]
        if self.simulate_colon_merge:
            multi.extend(["Answer:A", "Answer:B", "Answer:", " A", " B"])
        while i < n:
            matched = False
            for tok in multi:
                if text.startswith(tok, i):
                    ids.append(self._special_tokens[tok])
                    i += len(tok)
                    matched = True
                    break
            if matched:
                continue
            ch = text[i]
            if ch == "A":
                ids.append(65)
            elif ch == "B":
                ids.append(66)
            elif ch == "\n":
                ids.append(12)
            elif ch == "\t":
                ids.append(13)
            elif ch == "\r":
                ids.append(14)
            elif 32 <= ord(ch) < 127:
                ids.append(100 + ord(ch))
            else:
                ids.append(self.unk_token_id)
            i += 1
        return ids

    def decode(self, token_ids: Sequence[int], *, skip_special_tokens: bool = False) -> str:
        out: list[str] = []
        skip_ids = {0, 1, 2, 3, 4, 5} if skip_special_tokens else set()
        for tid in token_ids:
            it = int(tid)
            if it in skip_ids:
                continue
            if it in self._id_to_tok:
                out.append(self._id_to_tok[it])
            elif it == 12:
                out.append("\n")
            elif it == 13:
                out.append("\t")
            elif it == 14:
                out.append("\r")
            else:
                out.append("?")
        return "".join(out)


class _MockLayer(nn.Module):
    def __init__(self, hidden_size: int, seed: int) -> None:
        super().__init__()
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        w = torch.randn((hidden_size, hidden_size), generator=gen, dtype=torch.float32) / (hidden_size**0.5)
        self.proj = nn.Linear(hidden_size, hidden_size, bias=False)
        with torch.no_grad():
            self.proj.weight.copy_(w)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return x + 0.05 * torch.tanh(self.proj(x))


class MockCausalHost(nn.Module):
    """Lightweight deterministic CPU/CUDA mock host supporting Qwen2 and Qwen3.5 cache/position APIs."""

    def __init__(
        self,
        *,
        hidden_size: int = 320,
        num_layers: int = 4,
        vocab_size: int = 256,
        nest_text_config: bool = False,
        break_inputs_embeds: bool = False,
        leak_thinking_token: bool = False,
        seed: int = 16901,
    ) -> None:
        super().__init__()
        layer_types = [
            ("full_attention" if (not nest_text_config or i == num_layers - 1) else "linear_attention")
            for i in range(num_layers)
        ]
        self._text_cfg = MockHostTextConfig(
            vocab_size=vocab_size,
            hidden_size=hidden_size,
            num_hidden_layers=num_layers,
            layer_types=layer_types,
        )
        self.config = MockHostConfig(text_config=self._text_cfg, nest_text_config=nest_text_config)
        self.generation_config = type("GenCfg", (), {"eos_token_id": 0})()
        self.break_inputs_embeds = bool(break_inputs_embeds)
        self.leak_thinking_token = bool(leak_thinking_token)

        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        self.embed = nn.Embedding(vocab_size, hidden_size)
        with torch.no_grad():
            self.embed.weight.copy_(torch.randn((vocab_size, hidden_size), generator=gen, dtype=torch.float32) * 0.015)

        self.layers = nn.ModuleList([_MockLayer(hidden_size, seed + 10 + i) for i in range(num_layers)])
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)
        with torch.no_grad():
            self.lm_head.weight.zero_()
            # Mild deterministic preference for token 65 ('A') or 66 ('B') depending on hidden projection
            self.lm_head.weight[65] = torch.randn((hidden_size,), generator=gen, dtype=torch.float32) * 0.1
            self.lm_head.weight[66] = -self.lm_head.weight[65]

    def get_input_embeddings(self) -> nn.Module:
        return self.embed

    def forward(
        self,
        input_ids: torch.Tensor | None = None,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        cache: Any = None,
        inputs_embeds: torch.Tensor | None = None,
        use_cache: bool = True,
        output_hidden_states: bool = False,
        return_dict: bool = True,
    ) -> Any:
        del attention_mask, return_dict
        if inputs_embeds is not None and self.break_inputs_embeds:
            raise RuntimeError("Mock host configured to reject inputs_embeds")
        if position_ids is None:
            raise ValueError("Explicit 2D position_ids is required")
        if position_ids.ndim != 2:
            raise ValueError(f"Expected 2D position_ids [B, S], got {tuple(position_ids.shape)}")

        if inputs_embeds is not None:
            h = inputs_embeds
        elif input_ids is not None:
            h = self.embed(input_ids)
        else:
            raise ValueError("Provide inputs_embeds or input_ids")

        bsz, seq_len, dim = h.shape
        pos_scale = (position_ids.to(dtype=h.dtype, device=h.device).unsqueeze(-1) % 7) * 1e-4
        h = h + pos_scale

        hidden_states = [h] if output_hidden_states else None
        new_cache: list[tuple[torch.Tensor, torch.Tensor]] = []
        for idx, layer in enumerate(self.layers):
            h = layer(h)
            if cache is not None and idx < len(cache):
                prev_a, prev_b = cache[idx]
                if self._text_cfg.layer_types[idx] == "full_attention":
                    past_len = int(prev_a.shape[1])
                    cur_a = torch.cat([prev_a, h], dim=1)
                    cur_b = torch.cat([prev_b, h], dim=1)
                    prefix_sum = prev_a.sum(dim=1, keepdim=True) + torch.cumsum(h, dim=1)
                    counts = torch.arange(
                        past_len + 1, past_len + seq_len + 1, device=h.device, dtype=h.dtype
                    ).view(1, seq_len, 1)
                    h = h + 0.01 * (prefix_sum / counts)
                else:
                    cur_a = h[:, -1:, :]
                    prefix_sum = prev_b + torch.cumsum(h, dim=1)
                    cur_b = prefix_sum[:, -1:, :]
                    h = h + 0.01 * prefix_sum
            else:
                if self._text_cfg.layer_types[idx] == "full_attention":
                    cur_a = h.detach().clone()
                    cur_b = h.detach().clone()
                    prefix_sum = torch.cumsum(h, dim=1)
                    counts = torch.arange(1, seq_len + 1, device=h.device, dtype=h.dtype).view(1, seq_len, 1)
                    h = h + 0.01 * (prefix_sum / counts)
                else:
                    cur_a = h[:, -1:, :].detach().clone()
                    prefix_sum = torch.cumsum(h, dim=1)
                    cur_b = prefix_sum[:, -1:, :].detach().clone()
                    h = h + 0.01 * prefix_sum
            if use_cache:
                new_cache.append((cur_a.detach().clone(), cur_b.detach().clone()))
            if hidden_states is not None:
                hidden_states.append(h)

        logits = self.lm_head(h)
        # Ensure greedy argmax emits A (65), B (66), or <think> (4) if leak_thinking_token=True
        if self.leak_thinking_token:
            logits[..., 4] = 100.0
        else:
            # Make only A(65), B(66), or EOS(0) competitive; emit EOS after 1st decode step
            if seq_len == 1 and cache is not None:
                logits[..., 0] = 50.0
            else:
                mask_val = -1e4
                boost_a = logits[..., 65].clone()
                boost_b = logits[..., 66].clone()
                logits.fill_(mask_val)
                logits[..., 65] = boost_a
                logits[..., 66] = boost_b

        return type(
            "MockCausalLMOutput",
            (),
            {
                "logits": logits,
                "cache": new_cache if use_cache else None,
                "past_key_values": new_cache if use_cache else None,
                "hidden_states": tuple(hidden_states) if hidden_states is not None else None,
            },
        )()


def build_mock_host_adapter(
    column_id: str,
    *,
    hidden_size: int = 320,
    num_layers: int = 4,
    device: torch.device | str = "cpu",
    dtype: torch.dtype = torch.float32,
    break_inputs_embeds: bool = False,
    leak_thinking_token: bool = False,
) -> HostAdapter:
    """Construct a fast offline deterministic HostAdapter for unit tests and --mock smoke runs."""
    if column_id not in HOST_COLUMNS:
        raise KeyError(f"Unknown column_id={column_id!r}")
    base_spec = HOST_COLUMNS[column_id]
    eff_layers = max(2, int(num_layers))
    mock_spec = HostColumnSpec(
        column_id=base_spec.column_id,
        repo_id=base_spec.repo_id,
        revision=base_spec.revision,
        arch=base_spec.arch,
        loader_kind=base_spec.loader_kind,
        hidden_size=int(hidden_size),
        num_layers=eff_layers,
        thinking_lock=base_spec.thinking_lock,
        prelocked_layers=tuple(sorted({0, eff_layers // 2, eff_layers - 1})),
        attribution_note=base_spec.attribution_note,
    )
    seed_map = {"A": 16911, "B": 16922, "C": 16933}
    model = MockCausalHost(
        hidden_size=int(hidden_size),
        num_layers=eff_layers,
        nest_text_config=(base_spec.loader_kind == "qwen3_5_conditional_generation"),
        break_inputs_embeds=break_inputs_embeds,
        leak_thinking_token=leak_thinking_token,
        seed=seed_map[column_id],
    ).to(device=torch.device(device), dtype=dtype)
    tokenizer = MockTokenizer(thinking_lock=base_spec.thinking_lock, simulate_colon_merge=True)
    return HostAdapter(
        column_spec=mock_spec,
        model=model,
        tokenizer=tokenizer,
        device=device,
        dtype=dtype,
        is_mock=True,
    )
