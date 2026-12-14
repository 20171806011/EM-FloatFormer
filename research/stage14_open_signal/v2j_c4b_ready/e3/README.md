# E3 | Colab Web L4: protected single-page worker and CPU replay

**NO_LAUNCH · no real 4B/L4 observation · Stage C NOT_EVALUATED.** This release contains a runnable Python entry and the worker body, **not** a service integration or a runtime allocator. No user-provided switch, JSON, local timer, CPU receipt, notebook, or installed package grants permission. There is no executable notebook cell: even running a preflight cell can allocate before a guard executes. Do **not** connect to test a price.

## Offline entry

Run from the parent folder `v2j_c4b_ready` on a local, disconnected machine. `python` below uses stdlib unless noted. Existing output paths are rejected, not resumed.

```sh
python -B -S -m e3.runner            # JSON NO_LAUNCH, expected exit 78
python -B -S -m e3.runner --web      # same, before torch, driver or account access
python -B -S -m e3.runner --self-test
# Optional: cryptography 50.0.0 in a separate offline verifier environment
python -B -m unittest -v e3.test_proof
# Below: pinned CPU environment from E1, never a CUDA build
python -B -m unittest -v e3.test_engineering
python -B -m e3.runner --fixture --out NEW_ONE
python -B -m e3.runner --fixture --expand --public-host ../v2j_c_cpu_cache_fork/host --out NEW_SERIES
python -I -B -S e4/serial.py NEW_SERIES
```

The default CPU case uses a deterministic structural test double. The optional public-host case checks nine pinned source/config files, loads only pinned Python source in memory, and uses the public C25 sketch with synthetic QR/U. **Neither is the historical frontend.** Both run E1's actual local synthetic checkpoint load (four thin BF16 Qwen3.5 layers, width 2560, 2,048 vocabulary, tied head; three F32 conversion witnesses), E2's cache and bypass probes, and E3's paired controls, W-only backward and exact pre/post signatures in one process. Inputs and control pairs are synthetic. No parameter update, training or candidate selection.

## Observed CPU evidence

Initial serial public-host replay, Python 3.12.16, Torch 2.14.1+cpu, Transformers 5.24.0, NumPy 2.3.5, seed 613, one torch thread, CPU reference kernels. Exit 0; 754 measured intervals, 1,532 journal events, 23 durable JSON records. Process peak RSS 896,648 KiB, **not GPU memory**. Times are one run including checks and local writes; no speed claim. The E4 verifier separately rechecked this local journal. No raw journal or model asset is published here.

|Pages|Slots|Page seconds|W grad L2|Nonzeros / 43520|Exact fixed logits / 6|Different state observations / 48|
|---:|---:|---:|---:|---:|---:|---:|
|1|116|4.021|6.7410|17918|6|18|
|4|464|8.712|7.3394|17920|5|18|
|8|928|14.574|7.0260|17920|6|18|
|16|1856|24.421|9.5421|17920|6|12|

On this fixture the same-partition O checks were exact on all pages. Whole-vs-split N **was not byte-exact**: 66/192 differing fixed state observations, one fixed logit vector differed (4 pages, relative L2 0.0007844462). All 24 fixed logit positions met the strict margin certificate and both free choices sequences agreed per page. The [prefrozen screen](../e4/PREFREEZE.md) is diagnostic; it does not redefine O or certify real-host agreement. Other hardware or previous wider fixtures may differ. The independent standalone structural-row p1 smoke also completed (202 intervals, gradient norm 46.9958). Do not combine runs as one.

21 stdlib tests, 8 CPU tensor fault tests, and 6 optional offline signing tests passed. Failure evidence includes a real injected interruption after the p1 no-cache W forward: paired and pre-W evidence survived, no W-after or p4 was issued. Faults also included signed-zero leakage, RMS leakage into metadata, nonfinite inputs, changed buffers, stale gradients, a detached prefix and zero W gradient. Initial development found an arithmetic test-oracle typo (ceil(4039×10⁷/3600) = 11,219,445) and E4 found contradictory closing receipts after a rejected tick, an attempted close, and a post-stop observation. The corrected state machine keeps monotonic time, sequence, active/release times and debit high-water marks, including rejected observations. Frozen scenarios are retained as regressions.

## Billing and stop contract

[Scope update](../e4/SCOPE_UPDATE.md): **15 CU is a planning target, not the current owner-imposed cap.** No new live ceiling has been assigned. The frozen test case enforces an example finite 15 CU envelope including a 1 CU reserve. Other hypothetical finite envelopes can be evaluated; none can authorize a live session. Unverified amounts are unknown, not zero. The integer upper bound in [admission.py](admission.py) is:

```text
seconds = latest_billing_stop - earliest_possible_charge + lag
          + invoice_count_max × billing_quantum_seconds
new_max = ceil(rate_max_per_hour × seconds / 3600)
          + additive_first_debit_max + fixed_extras_max
          + invoice_count_max × amount_quantum
order_max = settled + previous_unsettled_max + new_max
order_max + reserve ≤ verified_finite_envelope
previous_unsettled_max + new_max + reserve ≤ confirmed_available_after_settled
```

Money uses integer micro-CU; input liabilities rounded up, funds down. First debit, changing rates, startup, materialization, uploads if authorized, measurement, return and teardown must all fit the **same** accounting window. A pending past charge is not an executable previous allocation; unresolved attempts prohibit replay. Charges cannot be reconstructed from balance differences.

**Minimum missing provider evidence before first possible debit:**

1. Unique job/account/allocation/manifest and exclusive durable ledger, no prior live attempt, complete zero-state inventory, balance and tariff bound including first charge, rounding and extras. One nonrenewable server lock, no top-up or fallback.
2. Independently enforced absolute work and billing stops, already bound to that allocation and covering a lost creation reply, startup failure, client or kernel death, disconnect and failed release. A provider-backed controller must persist even when this entire process is gone.
3. Authoritative activity and cost observations, final release, complete zero inventory/rate and a first-to-last invoice with no outstanding debit. If already allocated, unknown means STOP_PENDING_ZERO, never an automatic retry. Failure status and financial closure are distinct.

The [official FAQ](https://research.google.com/colaboratory/faq.html) warns deletion requests can fail and lifetimes vary. The [subscription notebook](https://colab.research.google.com/notebooks/pro.ipynb) describes background execution. [Runtime specs](https://developers.google.com/colab/api/reference/mcp/tools_list/list_runtime_specs) describe eligibility; the [runtime resource](https://developers.google.com/colab/api/reference/rest/v1beta/runtimes) describes a proxy credential expiry, not a guaranteed billing stop. The reviewed web controls (resource panel, active sessions, runtime type, runtime menu and subscription) did not establish those guarantees. This is not a claim that no account could ever support them. No account values belong in this package.

## What future deployment would have to supply

[web.py](web.py) intentionally returns no reviewed deployment. A real service must be separately authenticated, audited and bound **outside the notebook before allocation**. The worker cannot retroactively impose a cap. The proposed protocol is not an assertion that Google implements it:

- Two independently pinned Ed25519 public keys (provider, supervisor), an immutable scope and verified code/asset manifest, and a protected transport that authenticates the current allocation and enforces freshness, timeout, nonce uniqueness and replay protection server-side. Each role signs identical canonical sorted JSON bytes plus newline, covering purpose, fresh 256-bit nonce, manifest, opening digest, operation and sequence where relevant, and exact receipt. No locally issued key can be installed via the CLI. Test-only ephemeral keys prove mechanics, not provenance. The verifier, provider transport, Colab runtime software and driver are additional trusted dependencies, **not** part of the 60 candidate wheel hashes.
- Native default is **one host page**. Only an independently approved exact (1,4,8,16) plan with matching signed reservations enables host expansion. No local override. A page only starts with fresh time, cost and inventory evidence, after prior success. The original G2 **frontend-only** parity prerequisite still checks 1/4/8/16 on separate diagnostic inputs. Every monitored operation requires current evidence on both sides. The public source has no live transport, provisioner or real billing credentials.
- Before native use verify all wheel bytes, dependencies, live dispatch and runtime identities, exact unfiltered 738-key snapshot, 15 named MTP-only exclusions and 723 deployed keys plus alias through E1. Require ordinary non-speculative direct forward, no offload or training, 16 GiB free staging RAM, one L4 SM89, 21–24 GiB total and ≥18 GiB free before load, CUDA 13.0, native BF16, no TF32 or reduced BF16 accumulation. Verify the approved original co-located G2 adapters, frozen source, U/β and orthogonality via pinned parent binding and per-mode byte parity. No transfer of private assets. External kernel and immutable journal attestation is mandatory; import/version checks alone cannot prove dispatch.
- Dense p1 pure text vs absent/all-dark must match exactly, visible zeros must not bypass. Main prefix encoded once; E2 reuses its detached bytes while E3 retains the original graph. Power-only, metadata-only and sham pairs must exactly match under their respective cuts; full packets and cache must respond. Record synchronized operation, page and whole-process allocator peaks and timings (nested resets folded upwards), independent of the billing clock. Compute only W's FP32 2560×17 gradient from final-logit squared mean with no cache. Persist immediately before and after W, then verify all frozen bytes again. A missing observation, failed O, failed native N screen/free agreement, interruption or timeout halts advancement. Keep local detailed receipts private; no automatic export.
