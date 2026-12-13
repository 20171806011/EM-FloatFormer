# V2-J C: CPU cache-fork diagnostic and Colab release gate

**Stage A on real Qwen3.5-4B/L4 has not been run.** These are three
independently sealed, offline subpackages. They neither select C25 nor
change A's scientific NO_GO. No Colab runtime was allocated for this work;
0 CU consumed by Dot. No real RF data, private or official model weights,
or account material are supplied.

- [host](host/README.md): public C25 interface and synthetic basis/IQ,
  a randomly initialized, smaller native Qwen host on CPU (four layers,
  width 2560, `real_4b=false`). Same-partition controls and the tested
  reverse query order were bitwise consistent. Different partitions had two
  nonidentical logit records in 16; worst relative L2 0.0299177068.
  This is not comprehensive cache-state equivalence. Fourteen of 16
  comparisons were bitwise equal, and fourteen of 16 had a strictly
  certified top-token margin, but these were not the same fourteen.
- The layer-0 DeltaNet intervention is a CPU post-hoc localization for
  one fixture: replacing the observed first scalar-parameter discrepancy
  did not eliminate the effect, whereas replacing the kernel output
  restored the final logits. This demonstrates neither that the whole
  cache matches nor that the same behavior occurs on real 4B/L4.
- [meter](meter/README.md): offline resource audit; launch is blocked by
  unverified independent provider-side cutoff, not by treating 15 CU as
  a hard cap. This release changes no account or service settings.
- [challenge](challenge/README.md): adversarial checks for the host report
  summarizer. It accepts some edited inputs that hide incomplete or failed
  comparisons. Its fixed original evidence survives; use the sidecar to
  pin the archived bytes. Do not use either as an admission validator for
  a future report.

The host's provisional tolerances are not project preregistration or a pass
on a production host. Its entry point checks versions and selected sources;
listed wheel digests are external preconditions, not all enforced at launch.
The optional bound in-process C25 source route has no positive real-source
run. No unused report is to be inferred as a pass or fail.

## Offline read-only replay
```sh
sha256sum -c SHA256SUMS
root=$(pwd -P)
(cd host && sha256sum -c SHA256SUMS && python3.12 -I -B -S verify.py)
(cd meter && sha256sum -c SHA256SUMS && python3.12 -I -B -S replay.py)
(cd challenge && sha256sum -c SHA256SUMS && python3.12 -I -B -S verify_archive.py "$root/host")
```

The host model replay is separate; see its pinned instructions. Do not
allocate a runtime just to verify this archive.
