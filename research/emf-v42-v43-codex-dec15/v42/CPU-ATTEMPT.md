# Independent V42 first full-fit technical receipt audit

**UNRESOLVED, no verified completed optimizer step and no behavior measured.** The guarded worker exited -9 (SIGKILL), not exit 0. No committed pilot receipt or private checkpoint manifest exists. It is not a V42 held score or scientific NO_GO.

## Observed

- Resource receipt SHA256 c38a78322f830b03b1e53c22c64c38fd5de9b088cb2e2b5b41a0451dcb2d2ce8.
- Exit -9, reason null, CPU-only with three allowed cores; wall 12.832868094992591 s of 550 s, CPU 25.085047 s, RSS record 3,523,510,272 B (3.281524658 GiB) under the 5-GiB wrapper limit.
- dev-full.log is empty (SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855). The V42-dev-pilot directory exists; the unchanged source creates it after admission before run_dev. There is no pilot.json. Both expected private checkpoint destinations (final and .partial) and both manifest names are absent by existence checks. No payload, weight, model, tensor, or held file was opened by this audit.
- The worker source prints a step marker only after a complete optimizer step and the streamed, post-update finite-value inspection. Empty log and absent receipts do not demonstrate an admitted completed step, but cannot determine whether setup, first observation/forward/backward, or some of the in-place leaves had begun. Per-block gradients and changes, all-leaf finite checks, actual step denominator, continuation forecast and private atomic publish all remain unverified. The source's intended mechanism is not an execution finding.

## Mechanisms consistent with, but not proven by, the receipt

The wrapper samples RSS for the worker group's processes every 0.12 s and retains the greater of that sampled sum and child ru_maxrss. Its recorded reason is null and its wall/RSS conditions were not reported as triggering SIGKILL. The sender or external cause of SIGKILL, group or cgroup headroom, and exact failure stage are unknown. No OOM diagnosis follows from this receipt alone.

Static count: 494,032,768 base + 75,264 connector = 494,108,032 FP32 scalars (1,976,432,128 B, 1.8407 GiB). The tied 151,936×896 embedding/output matrix alone is 136,134,656 scalars, 544,538,624 B (0.5071 GiB) per dense copy, gradient or work buffer. Resident weights plus two/three tied-size buffers would be 2.8550/3.3621 GiB, before runtime, loaders, activations and other graph storage. These are arithmetic storage scenarios, not observed RSS attribution or upper bounds. Loader FP32 materialization, runtime/allocator pressure, and autograd's full-vocabulary output-head contribution alongside the input embedding contribution are plausible transients if those phases were reached. The optimizer frees a dense leaf only after post-accumulation; chunked finiteness/updates reduce auxiliary slice storage but do not bound preceding allocation peaks.

No process restarted, no source modified, no held inference attempted and no weight or waveform conclusions.
