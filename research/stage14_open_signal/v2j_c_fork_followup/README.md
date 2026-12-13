# V2-J C: cache-fork continuation, mathematical and CPU follow-ups

These are three independent, offline evidence packages. They complement the
[archived CPU host and Colab gate](../v2j_c_cpu_cache_fork/README.md),
not the formal real-4B/L4 Stage A. No release decision, selected arm,
training or GPU allocation is implied; Colab NO_LAUNCH is unchanged.

- [Exact finite models](exact/README.md): comparing the visible projection
  at every step gives the sharp witness bound N−m (N states, m projection
  classes). If the projection is only used to pick pairs at the start,
  the worst-case bound is N−1 instead. This also has examples where
  first-token answers or a final unchanged root conceal interference.
  Preregistered finite tests are replayable; proofs are written, not Lean.
- [Tolerance supplement](tolerance/README.md): retaining exact projection
  comparison but replacing exact outputs by a fixed, per-token scalar
  absolute error threshold admits a sharp quadratic witness length
  binomial(N−m+1, 2), over distinguishable state pairs. This is not a
  theorem about terminal-only error, relative logit L2, or a real host's
  state count. The supplement is separate from the initial predictions.
- [CPU split control](split/README.md): one old seed 613 and one independent
  new seed 614, randomly initialized reduced native host. Splitting only
  the first DeltaNet kernel at 116+6 was enough to recreate each observed
  difference in final logits byte for byte. At the aligned 64+58 split
  both cases matched. This is a sufficiency result for these cases, not
  exclusive causation or universal equivalence. Seed 614 ownership tests
  used one question with a separate interference case, not a full reverse
  two-question test. Positive FP32 differences were observed; the H4
  checker checks the strict comparison with BF16, not positivity on
  arbitrary future inputs.

```sh
sha256sum -c SHA256SUMS
(cd exact && sha256sum -c SHA256SUMS && python3 -I -B -S check.py)
(cd tolerance && sha256sum -c SHA256SUMS && python3 -I -B -S tolerance.py)
parent=$(cd ../v2j_c_cpu_cache_fork/host && pwd -P)
(cd split && sha256sum -c SHA256SUMS && python3 -I -B -S check.py "$parent")
```
