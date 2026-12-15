# Work seq43 first Colab attempt: verified deterministic local dispatch defect

Matched source digests back to the official science lock in the actual first
allocation's scalar event log. The execution trail closes at first micro_start.
It records a real NVIDIA L4 and exact public Qwen base loaded, not a model
forward, loss, backward, BF16 projection observed during training, optimizer
step, or learned weights. No held evidence was queried by this reviewer.

The verified preflight_once emits micro_start and immediately calls its
provided two-argument build(host, connector). The frozen generator supplied
a lambda whose third positional argument c was required. Static extraction
of those exact source statements produces TypeError on first call and
does not invoke the dataset builder. This is a deterministic defect that
explains the logged boundary; the original GPU traceback was not retained.
Do not infer an accelerator, waveform, model, dtype or memory failure.

Minimal candidate: bind existing outer torch t in the two-argument cursor
callback and keep the captured descriptor default r=r. The shared builder
continues to call dataset.build_train_row(row, host, connector, tokenizer, t).
The actual later train_remaining passes all four arguments to that builder
already and remains byte-for-byte unchanged in behavior. A sibling candidate
adds only sanitized exception logging before provider release; that is
additional trace capture, not the dispatch repair or a training change.

Cold replay used original actual source and reconstructed the exact failing
call, plus 16/16 fixed stage0 descriptor assignments and 16/16 calls through
the actual later-training function with fake data-free objects and one fake
optimizer call. It did not execute Torch, forward, CUDA, signal generation,
or a scientific optimizer. Its candidate hash describes ONLY the one-line
patch, not any later exception logging or separately approved CU changes.

Replay:
python3 -B dispatch_replay42.py --source PATH_TO_ORIGINAL_ATTEMPT_ARCHIVE
An optional --working PATH_TO_NEW_GPU_TRAIN verifies that same specific
dispatch/fixed later functions. Optional --working-contract checks the
actual preflight_once function remains byte-for-byte equivalent at the AST
level even if ticket/resource constants change. This review does not decide
whether another allocation or a different resource envelope is authorized.
