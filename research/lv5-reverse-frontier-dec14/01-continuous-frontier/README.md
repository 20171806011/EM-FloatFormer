# Finite memory for continuous noisy search

**The same hidden state survives every read.** One controller must retain
enough to answer any late coordinate-distribution query; it may choose
its next finite-window probe from the current receipt-dependent state.
No prescribed policy, independent episode reset, uncharged outcome log,
or branch-dependent benchmark.

- **What can be recovered?** In the stated continuous model with old
  coarse widths \(n_j\), \(b\) old bits and fresh capacities \(C_t\), the
  exact public-seed, separate-log-gain region is
  \(\sum g_j\le b+\sum C_t,\ \sum(g_j-n_j)_+\le\sum C_t\).
  This is a real old-memory/read exchange rule relative to a fixed
  independent scoring reference. Runtime code chooses posterior-balanced
  windows on one shared finite menu. Time-sharing whole schedules is
  explicit: at most \(d\) seed values, sharp in a one-read example. The
  total-capacity result itself does not require a public seed. Exact
  seedless top-face counts for zero or one old bit are separate.
- **What must be retained?** At exact total capacity, old cells must be
  equal-volume Cartesian rectangles. Merely keeping one informative
  bit can fail: two coarse bits stored as XOR give \(2C\) from one
  new read, versus \(1+C\) for a rectangular cache. Distinct odd-prime
  likelihood ratios make all \(2^{b+t}\) prefix posteriors distinct,
  forcing that alphabet size even against arbitrary feedback and
  nonlinear memories. A uniform, nonzero but horizon-dependent score
  margin accompanies this lower bound.
- **When can histories safely merge and stay merged?** For three equal
  crossovers a single posterior merge is possible exactly when
  \(1<\lambda=(1-p)/p\le2+\sqrt5\) if two windows per query are allowed.
  The sharp terminal alphabet is then **7**, not 8. Repeat these
  triplets with independent prime ratios across triplets, but on **one
  continuous latent**, and the sharp profile is
  \(2^b7^m2^s\) after \(m\) whole triplets and \(s=0,1,2\) further reads.
  Prime factors forbid any cancellation across different parent beliefs;
  the attaining controller joins the two exact children and uses the
  joined posterior for all future probe choices. A fixed finite-grid
  positive-slack variant has a separate written proof.
- **Does looking actively pay?** At fixed dimension and window cap,
  preset scans, even conditioned on the old label and using unlimited
  final memory, have only \(\Theta(\log T)\) fresh gain, versus
  \(\Theta(T)\) under feedback. A finite-memory changepoint scan reaches
  the leading preset bound. A fixed finite menu also caps *active*
  gain: exact linear gain needs exponentially many available endpoints
  across horizon-indexed libraries. No universal promise for a frozen
  hardware menu or hidden precision is made.

[Full written theorem and proof](PROOF.md) ·
[Triplet merger and arbitrary-round composition](BLOCKS.md) ·
[Prospective independent-truth gate, not run](PREREG.md) ·
[Lean/CPU ledger](SCOPE.md) · [中文摘要](SUMMARY.zh.md)

The physical proposal freezes both the cadence and the “wrong-receipt”
control. Correct feedback predicts a balanced second reply; using
the other branch's command predicts \(194/273\) or \(79/273\).
The exact ideal loss gap is about \(0.13208\) bit, and the
rectangular-vs-XOR control differs by about \(0.81128\) bit.
No physical data, signal intervention, training, cloud run or
public publication was performed.

## Verify

Tested on Python 3.12.16 and Lean 4.36.0 (65 named theorems, 11 source modules, native plus fresh checker all successful). Use the pinned Linux Lean
and already built Mathlib in [toolchain-lock.json](toolchain-lock.json).

~~~sh
sha256sum -c SHA256SUMS
python3 -B audit.py | diff -u evidence/rational.txt -
export PATH="/path/to/lean-4.36.0-linux/bin:$PATH"
export MATHLIB_ROOT=/path/to/mathlib4
python3 -B verify_merged.py
~~~

The verifier hashes the original sources, deterministically concatenates their bodies
in dependency order with file-local scopes in an empty temporary directory, and
compiles that module with `--trust=0` and warnings-as-errors. It prints the axioms
for all named theorem declarations and runs both the normal and fresh Lean checker
before comparing the stored transcript. This checks the actual proof bodies, not
only existing compiled local modules.
No download is initiated. Formalized kernels and written probability/
statistical assembly are distinguished, not equated.

