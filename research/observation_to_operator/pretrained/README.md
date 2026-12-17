# A published sorting GPT reads a per-record RF operator

A noiseless calibration recording writes a 64-entry diagonal RF layer. A later query supplies a fresh waveform, six distinct frequency bins, and an ascending rank from 1 to 6. The output is the amplitude class at that rank among the six predicted received bins.

The RF layer multiplies the late waveform spectrum by its per-record complex weights. A fixed quantizer maps each selected magnitude to token 0, 1, or 2 using thresholds 0.65 and 1.10 in simulation amplitude units. Equality goes to the higher class. The six tokens are passed in the query's unsorted bin order to a frozen, publicly pretrained GPT. Its autoregressive outputs supply the six ranked classes. Bins tied in a class receive the same label. Ground truth uses independent time-domain circular propagation and exact sorting only on the scoring side.

## Model and reproduction

Brendan Bycroft publishes the pretrained sorting checkpoint in [LLM Visualization](https://github.com/bbycroft/llm-viz/tree/9da93742382f1bf36c020c38a1ace454e82c4490). Its original objective is sorting six symbols drawn from a vocabulary of three. The file contains three causal Transformer blocks, three heads per block, width 48, and 85,728 parameter scalars excluding causal attention masks. We implemented NumPy inference and applied the existing model without RF training. The channel-specific weights reside in a separate physical layer before the amplitude tokenizer. There is no learned language or RF interface in this experiment.

The following commands use Python 3 and NumPy. The script checks the SHA-256 digest before inference.

```sh
curl -fL https://raw.githubusercontent.com/bbycroft/llm-viz/9da93742382f1bf36c020c38a1ace454e82c4490/public/gpt-nano-sort-model.json -o /tmp/gpt-nano-sort-model.json
OPENBLAS_NUM_THREADS=1 python run_pretrained_sorter.py --checkpoint /tmp/gpt-nano-sort-model.json --output /tmp/pretrained_results.json
python -c "import json; assert json.load(open('pretrained_results.json')) == json.load(open('/tmp/pretrained_results.json'))"
```

## Held-out questions

Forty-eight independent three-tap complex channels have unit impulse-response energy. Each receives a separate all-bin, unit-modulus calibration pilot. After all operators are written, an independent random stream generates 12 query waveforms per channel. Each new probe has independent uniform phases and per-bin spectral magnitudes uniform on [0.6, 1.4]. The six frequency indices are sampled without replacement. A single cached operator serves all 12 late queries on its channel. Evaluation covers all six ranks on every panel. These 3,456 rank labels share 576 queries and 48 channels.

| RF layer and readout | Rank labels correct / 3,456 | All six correct / 576 |
|---|---:|---:|
| Matching write + pretrained GPT | 3,456 | 576 |
| Next channel's write + same GPT | 2,198 | 46 |
| Zero write + same GPT | 1,072 | 0 |
| Unit channel + same GPT | 1,985 | 23 |
| Matching write + exact sorting routine | 3,456 | 576 |
| Matching write + input order | 1,529 | 24 |

The paired controls isolate access to the correct recorded channel. The upper bound of 100% is also obtained by exact algorithmic sorting. The result shows the frozen host can perform its learned downstream operation on physical predictions from a newly written layer. The query supplies structured arguments. General physical reasoning, free-text query interpretation, changing channels, and task-specific improvements of a large language model are outside this panel.

## Write the GPT input weights before questions arrive

A second, separately seeded late-query panel uses the same 48 calibration recordings and three possible transmit magnitudes (0.7, 1.0, 1.3). The channel response determines an additional **per-record input embedding table** before any questions are drawn. For frequency k and allowed magnitude a, the corresponding row is the published GPT's native embedding of the amplitude class of |H[k]|a. The rows for generated output tokens, attention and MLP blocks, layer norms, and language-model head retain their published weights.

After the write, the GPT receives only six integer addresses into this table. It reads the corresponding embeddings through its own prompt lookup and emits six amplitude classes autoregressively with its native head. No per-query FFT, predicted amplitude token, channel state, or score is passed to this GPT entry point. The scoring side propagates late waveforms with independently sampled phases through the time-domain channel. The finite address vocabulary is known at write time; panels combine six addresses sampled afterward. The network predicts ordered classes, so the retained weights need only represent magnitude for this panel.

| Written GPT input table | GPT rank labels correct / 3,456 | All six correct / 576 |
|---|---:|---:|
| Matching recording | 3,456 | 576 |
| Next recording | 2,194 | 39 |
| Zero channel | 1,080 | 0 |
| Unit channel | 1,851 | 17 |

A deterministic sort on the same selected input rows matches the GPT in all arms. Returning unsorted ground-truth classes gives 1,524/3,456 labels. Results are in the `written_gpt_embedding` section of `pretrained_results.json`. This table occupies 36,864 bytes in dense float32 (192 addresses × 48); because all rows reference three fixed vectors, a two-bit row index per address represents it exactly in 48 bytes per recording with a shared dictionary. This is the cost of this encoding, not a lower bound on the task. For comparison the first arm accepts continuously varying probe magnitudes through a separate complex physical layer at query time.
