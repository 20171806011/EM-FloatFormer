# Stage 24A / 24A-v2 / 24B — Native Continuous-IQ Hermitian-Resonant Gated DeltaNet Kernel

Eliminates **all ASCII tables** by injecting raw 256-patch complex IQ directly into a modified `Qwen/Qwen3.5-4B` Layer 0 **Hermitian-Resonant + Differentiable Cross-Gap Vernier Gated DeltaNet** paired with a **Conditional `{23,27,31}` Skip Bridge** (`8,875,833` params; auxiliary warmup head discarded completely at inference):

- **Stage 24A-v2 Forensic Autopsy** (`forensic_autopsy_v2.py`): Proved Step-128 `L0` itself achieved `95%` (`TASK_A`), `100%` (`TASK_B_SIGN`), `100%` (`TASK_B_QUAD`), isolating the four root causes of downstream `L31` collapse (OptionOrder XOR barren plateau, Step-8 format-prior collapse, `L0 -> query` routing bottleneck, and 32-bin gap phase aliasing).
- **Stage 24B (`H_V2B`) Real `Qwen/Qwen3.5-4B` BF16 L4 GPU Verification** (`results/s24b_h_v2b_seed24001.json`):
  - **Overall (384 held-out pages, strict free generation, ZERO ASCII tables)**: **`379/384 (98.70%)`**
  - `TASK_A_CFO_SIGN`: **`64/64 (100.0%)`** · `TASK_B_CFO_SIGN`: **`128/128 (100.0%)`** (`-5.0 dB = 76/76 = 100%`)
  - `TASK_B_CFO_QUAD`: **`95/96 (98.96%)`** · `TASK_C_GAP_PHASE`: **`92/96 (95.83%)`**
  - Unseen CFO Band Extrapolation: **`137/139 (98.56%)`** · Pure-Text Bypass: **`byte_equal = True (0.0)`**
- **Shipped Weights**: Released as `v2.0-native-preview` (`em_native_v2_kernel.safetensors`, `35.52 MB`) at [`Qwen3.5-4B-EM`](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v2.0-native-preview) & [ModelScope](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0-native-preview).
