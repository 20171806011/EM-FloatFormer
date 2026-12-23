# Stage 23A-v3 & 23B — Zero-Shot Real-Hardware SDR Transfer & Honest Abstain

Verified real `Qwen/Qwen3.5-4B` BF16 transfer from **100% synthetic baseband physics traces** (0 real SDR captures in training) onto **210 held-out real hardware SDR pages** (CTTC USRP X310 433/708/2450 MHz × 0/10/20 dB, ADALM-Pluto, SDR-OFDM):

- **Answerable Real Hardware SDR (70 paired roots / 140 pages)**: **`140/140 (100.0%)`** (`CTTC_X310 = 60/60`, `ADALM_PLUTO = 40/40`, `SDR_OFDM = 40/40`, `0` false abstains)
- **Pure-Text Bypass**: `bitwise_equal = True` (`max_abs_diff = 0.0`, including deceptive `<iq_signal>` prompts)
- **Production Successor**: Warm-started [`Qwen3.5-4B-EM v1.0`](https://github.com/20171806011/Qwen3.5-4B-EM) (`98.57%` paired real-SDR + `98.57%` exact uninformative `ABSTAIN`, reducing hallucination by `-21.4 pp` to `1.43%`).
