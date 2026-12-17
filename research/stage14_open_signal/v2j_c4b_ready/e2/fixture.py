"""Reduced random model, actual Transformers class. No checkpoint, no RF, no trained front end."""
import torch

SEED = 613


def make_model():
    from transformers import Qwen3_5Config, Qwen3_5ForConditionalGeneration
    if torch.__version__ != "2.14.1+cpu" or torch.version.cuda is not None:
        raise RuntimeError("fixture requires pinned CPU-only torch")
    torch.set_num_threads(1)
    torch.manual_seed(SEED)
    cfg = Qwen3_5Config(
        text_config=dict(
            hidden_size=2560, intermediate_size=32, num_hidden_layers=4,
            num_attention_heads=4, num_key_value_heads=2, head_dim=16,
            linear_conv_kernel_dim=4, linear_num_key_heads=2, linear_num_value_heads=4,
            linear_key_head_dim=8, linear_value_head_dim=8,
            layer_types=["linear_attention"] * 3 + ["full_attention"],
            max_position_embeddings=4096, vocab_size=2048,
            rope_parameters=dict(rope_type="default", rope_theta=10000.,
                                 partial_rotary_factor=0.5, mrope_interleaved=True,
                                 mrope_section=[1, 1, 2])),
        vision_config=dict(depth=1, hidden_size=32, intermediate_size=64, num_heads=4,
                           out_hidden_size=2560, num_position_embeddings=16,
                           deepstack_visual_indexes=[]),
        image_token_id=2044, video_token_id=2045, vision_start_token_id=2046,
        vision_end_token_id=2047)
    cfg._attn_implementation = "sdpa"
    return Qwen3_5ForConditionalGeneration(cfg).eval().to(dtype=torch.bfloat16).requires_grad_(False)


class SyntheticPage:
    """Shape-only test double, deliberately not G2, C25, learned W or Qwen inputs."""
    def __init__(self):
        self.calls = 0

    def __call__(self, iq, acquired, *, mode="full"):
        if mode != "full":
            raise RuntimeError("E2 test double has no controls beyond full")
        if iq is None and acquired is None:
            return None
        if not acquired.any():
            return None
        if not acquired.all() or not iq.isfinite().all():
            raise RuntimeError("invalid fixture")
        self.calls += 1
        x = iq.reshape(-1, 8192)
        # One page -> 116 slots. A fixed deterministic local projection, not a model claim.
        rows = torch.stack((x.real[:, :116], x.imag[:, :116], x.abs()[:, :116]), -1)
        basis = torch.arange(3 * 2560, dtype=torch.float32).reshape(3, 2560)
        return (rows @ (0.007 * (basis % 11 - 5))).bfloat16().reshape(1, -1, 2560)


def make_fixture():
    model = make_model()
    n = torch.arange(8192, dtype=torch.float32)
    iq = torch.complex((n % 29 - 14) / 14, (n % 13 - 6) / 6)[None]
    return model, SyntheticPage(), iq, torch.ones_like(iq, dtype=torch.bool)
