# H100/A100 Stage A gate proposal (not implemented)

The [independent source review](README.md) verified that the prior program
rejects both cards at its signed financial scope and at its native platform
check. The dormant coordinator also rejects them. A menu, CUDA capability,
BF16 support, and positive available memory do not imply availability or a
supported launch. Do not add an environment variable, loosen the old L4
allowlist or reuse its signed tariff and kernel proof.

| Separate locked profile | Expected NVIDIA capability | Status here |
|---|---:|---|
| H100 · one independently approved exact SKU | (9,0), SM90; verify observed SKU and partition policy | Proposal, no machine observed |
| A100 · one independently approved exact SKU | (8,0), SM80; verify observed SKU and partition policy | Proposal, no machine observed |
| L4 · original baseline | (8,9), SM89; original 21–24 GiB total, at least 18 GiB free before load | Frozen path, no machine observed |

Capabilities are from [NVIDIA's device table](https://developer.nvidia.com/cuda/gpus).
Record actual supported total VRAM for the selected SKU and a justified free
threshold for the same workload; do not assume a marketing capacity value,
copy the L4 upper bound, or equate a MIG slice with a full card. Treat mismatch,
partial visibility or missing identity as stop, not automatic substitution.

## Review in this order

1. **No-cost prerequisite.** Independently verify an authenticated reservation
   that binds one concrete provider/SKU/partition, this work order, immutable
   code/asset manifest and account/ledger to a finite separately justified
   runtime window and full CU exposure. Include startup/first debit, billing
   quantum, maximum rate, prior/pending charges, termination tail and nonzero
   reserve within the current 15-CU plan. Require guaranteed independent
   cutoff plus release/debit settlement despite client, kernel or lost-create
   failure. There is no acceptable reserve or runtime guess for an unquoted
   card. No separate L4 allocation or fallback.
2. **Pin one candidate runtime before any request.** Version the manifest and
   financial scope for exactly that card. Retain CPython/Torch/Transformers and
   CUDA 13.0 pins unless a new change is reviewed. Match OS/ABI, exact complete
   wheel digests and resolved dependencies, driver and libcuda/CUDA/CUPTI
   compatibility, CUDA architecture in the actual build and permitted backend
   implementation; compare loaded binary/driver digests. For full CUDA 13.0 GA
   stack the vendor lists Linux x86-64 toolkit driver 580.65.06 or newer;
   this is an illustrative compatibility floor, not evidence from Colab.
   [NVIDIA release notes](https://docs.nvidia.com/cuda/archive/13.0.0/cuda-toolkit-release-notes/#cuda-driver).
   Review wheel architecture support and runtime device properties separately:
   [PyTorch build architecture query](https://docs.pytorch.org/docs/main/generated/torch.cuda.get_arch_list.html)
   and [native BF16 predicate](https://docs.pytorch.org/docs/stable/generated/torch.cuda.is_bf16_supported.html)
   are preconditions, not proof of the dispatched instructions.
3. **Material readiness before cost.** Same authorized environment, read-only
   complete 11-file snapshot, real non-MTP 4B CPU loader/consumption check,
   verified at least 16 GiB staging headroom per baseline and sufficient disk.
   Independently reproduce the **exact historical U** or present an explicitly
   approved, separately frozen protocol. Confirm original G2 traces and original
   CPU parity per archived scale/mode with no weight relocation or tolerance
   change. Correct the metadata alias in a separately reviewed adapter, not by
   allowing any unrecognized frontend mode.
4. **If one job later admitted, prove runtime identity then p1.** Persist
   device count, exact device family/partition/capabilities, loaded release
   versions, free/total capacity, native BF16 guard with emulation disallowed,
   TF32/reduced-precision/autocast disabled, intended SDPA and recurrent kernels,
   actual dtype/device placements and nondestructive synchronized setup receipt.
   Read independently captured operation/kernel events, not just configuration
   flags. Fallback/JIT, altered precision, speculative/MTP, offload and packages
   not pinned/bound fail; a deliberate changed backend requires new review.
   [PyTorch profiler](https://docs.pytorch.org/docs/stable/profiler.html).
   Do not infer A100 behavior from H100 or L4.
5. **Never invoke optional GPU work on a p1-only job.** Reserve the whole
   applicable p1 block (including its G2 parity), run frozen oracle and
   controls, reverify trusted live time at p1 durable commit after device
   synchronization. On an approved expanded plan apply the same procedure
   page-by-page to 4, 8, then 16 only after independently preserving each
   prior success. Separately report per-card timing (with instrumentation
   context), allocated and reserved peak memory, and cuts, O/N and W/freeze
   evidence. No cross-card pooling or changed tolerance.
6. **Stop and settle even on exceptions.** Independent coordinator should
   look up/delete the one immutable reserved identity on any opening, local,
   or interrupted path. Record signed release and independent first-to-last
   ledger, including zero residual. With no closing proof report pending;
   no second experiment to recover a receipt. Independent Stage A judgment
   consumes the complete evidence together and is not a runner exit code.

No prerequisite was relaxed to prefer a large GPU. Current decision is
NO_LAUNCH on all three.
