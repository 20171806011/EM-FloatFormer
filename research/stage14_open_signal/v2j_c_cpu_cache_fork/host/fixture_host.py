"""Random, tiny CPU test of the pinned Transformers code; no pretrained model."""
import torch
def random_host():
    from transformers import Qwen3_5Config, Qwen3_5ForConditionalGeneration
    cfg=Qwen3_5Config(text_config=dict(hidden_size=2560, intermediate_size=32, num_hidden_layers=4,
        num_attention_heads=4, num_key_value_heads=2, head_dim=16, linear_conv_kernel_dim=4,
        linear_num_key_heads=2, linear_num_value_heads=4, linear_key_head_dim=8, linear_value_head_dim=8,
        layer_types=["linear_attention"]*3+["full_attention"], max_position_embeddings=4096,
        vocab_size=97, rope_parameters=dict(rope_type="default",rope_theta=10000.,partial_rotary_factor=0.5,
        mrope_interleaved=True,mrope_section=[1,1,2])), vision_config=dict(depth=1,hidden_size=32,
        intermediate_size=64,num_heads=4,out_hidden_size=2560,num_position_embeddings=16,deepstack_visual_indexes=[]),
        image_token_id=94,video_token_id=93,vision_start_token_id=95,vision_end_token_id=96)
    cfg._attn_implementation="sdpa"
    return Qwen3_5ForConditionalGeneration(cfg).eval().to(dtype=torch.bfloat16).requires_grad_(False)

