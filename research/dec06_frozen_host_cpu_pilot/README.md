# A frozen host can fail even after the correct sign is supplied

This is a small, zero-API, CPU-only host check using the
[matched 34-byte reference canary](../dec06_masked_reference_wire/README.md).
It tests **text rendering of the wire** and a grammar-constrained
first answer, not an embedding adapter or the project's 4B host.
The model is frozen HuggingFaceTB SmolLM2-135M-Instruct, in the
[QuantFactory Q4_K_M conversion](https://huggingface.co/QuantFactory/SmolLM2-135M-Instruct-GGUF/tree/476854d).

## Result

Before running, selected 12 of 56 base groups by outcome-independent
hash. Used all four order/reference interventions per group and both
prompt phrasings specified in PROTOCOL.md
(SHA-256 64369e2196a42c566bd2cf74e934e7b1df76e52d12e11f790e05df7537aca405).
There were 1,728 scored rows across representation/phrasing settings,
corresponding to 174 distinct prompts; identical text was evaluated
once with greedy decoding. They are not 1,728 independent observations.

For **each** phrasing and **each** representation, on the complete
arm the model agreed with the unmasked algorithmic oracle on exactly
24 of 48 rows, the same as every missing-evidence control. There
were zero abstentions anywhere, including when both fields were absent.
Ordinary forced real-position correctness was likewise 24/48 for the
model in each arm/setting. On this subset the direct decoder restores
all 48 score labels, and the original score agrees with instrument
positions on 32 of 48 transformed rows (8/12 base groups).

| Complete-arm input to frozen host | Phrasing 0 outputs | Phrasing 1 outputs |
|---|---|---|
| Eight signed coordinates and reference | 48 A | 48 B |
| Sign only and reference | 48 A | 48 A |
| Corrected sign (no arithmetic needed) | 48 A | 48 A |

Despite identical accuracy, changing prompt phrasing reversed every
output in the complete eight-coordinate arm. Giving the corrected
sign did not lift this host above its constant choice in this setup.
Thus **a test of the final sign-to-label mapping comes before attributing
failure to arithmetic, calibration, or lost signal information**.
These two templates and greedy constrained decoding do not establish
that the checkpoint never uses evidence in other prompts, formats,
training regimes or readout architectures. The classical direct result
is for the same 34-byte wire; the corrected-sign arm gives additional
host-side computation and is not a comparison at equal computation.
Actual RF signals are drawn from the prior replay; no new RF data
or energy measured. No new mathematical claim beyond the parent
canary's Lean-checked Boolean mechanism.

## Reproduction

Get the original DICHASUS range files and generate the sealed fixture
with the sibling canary's Export.py; raw public recordings, fixture
labels, model and executable are not committed here. The fixture hashes
and the two binary hashes are in input.sha256. Use NumPy to build the
existing fixture and Python 3 standard library for the pilot.

```sh
curl -fL 'https://github.com/ggml-org/llama.cpp/releases/download/b6113/llama-b6113-bin-ubuntu-x64.zip' -o llama.zip
curl -fL 'https://huggingface.co/QuantFactory/SmolLM2-135M-Instruct-GGUF/resolve/476854d/SmolLM2-135M-Instruct.Q4_K_M.gguf?download=true' -o smollm.gguf
grep -E ' (llama.zip|smollm.gguf)$' input.sha256 | sha256sum -c -
unzip -q llama.zip
bash run.sh build/bin/llama-server smollm.gguf /path/to/exported-fixture > reproduced.json
cmp results.json reproduced.json
```

The runner starts an isolated loopback-only [llama.cpp b6113](https://github.com/ggml-org/llama.cpp/releases/tag/b6113)
server (a0552c8b, x86-64 CPU, four threads and four slots), gives each
distinct prompt entirely fresh context, and then stops the server.
Exact prompt strings, choice grammar, and group-selection rule are in
pilot.py. "Strict wire correct" means the answer intended by the
presented wire, including abstention on missing modalities and
inversion under the two synthetic corruption arms. It differs from
oracle consistency, which always scores against the uncorrupted answer.
