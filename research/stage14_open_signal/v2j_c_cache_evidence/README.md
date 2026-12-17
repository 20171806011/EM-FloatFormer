# V2-J C: cache layout and a synthetic stepwise receipt

Design follow-up to the [CPU host audit](../v2j_c_cpu_cache_fork/README.md)
and [fork controls](../v2j_c_fork_followup/README.md). No real 4B model or
GPU was used. Neither this archive nor the supplied checkers can admit a
formal Stage A run. The Colab independent-cutoff gap and NO_LAUNCH remain.

- [Layout](layout/README.md): official configuration and pinned
  Transformers DynamicCache shape-only / meta checks, plus tiny
  deliberately faulty CPU objects. Checking only a global cursor can
  miss layer 31's shortened KV; the old per-layer audit caught that
  case. An injection of an extra tensor to simulate a future schema
  change is not evidence of a currently hidden official tensor. For
  batch 1, fully populated BF16 KV and convolution state plus FP32
  recurrent state, one cache's logical payload is 49.5 MiB plus
  32 KiB per stored position. This excludes reserve, allocator, model,
  device workspace and any undocumented state. Copy-on-write KV sharing
  is conditional, not measured or currently implemented by this package.
- [Receipt v1](receipt/README.md): a versioned, small synthetic evidence
  format that compares fresh AB and BA roots, a separate interposed-text
  run, and independent same-partition reconstructions. It recomputes
  small-vocabulary margins and catches set-then-restore damage to the
  root or sibling when checked at each branch boundary. It trusts the
  data supplier. In particular it does not enforce across rows that equal
  state digests plus equal shape and dtype imply equal norms. It is not
  a verifier for arbitrary future GPU receipts.

```sh
sha256sum -c SHA256SUMS
(cd layout && sha256sum -c SHA256SUMS && python3 -E -B -S verify.py)
(cd receipt && sha256sum -c SHA256SUMS && python3 -I -B -S test_v1.py)
```
