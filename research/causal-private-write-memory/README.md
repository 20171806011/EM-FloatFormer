# Private random writes reduce memory, but not on one tape for every stop

**For every integer $p\ge2$ and every real $0<\delta<1$, with $\eta=0$ and no clock**, consider the [analytic one-read experiment](MODEL.md) with excess squared-loss budget $\varepsilon=\delta^2/32$. Count persistent pre-read names $m$. Allow one fixed stochastic transition matrix per input letter, fresh private randomness at each write, no readable seed, and a deterministic stopping plan. The same two post-read labels suffice throughout.

| Required guarantee | Minimum pre-read names |
|:--|:--|
| At every fixed finite word, risk averaged over private writes | $\Theta_p(\delta^{-2p/(p+2)})$ |
| Positive probability that one private tape passes at **every** stopping word | $\Theta_p(\delta^{-p})$ |

In both rows, risk already averages over the physical truth, observation and late question. The first row takes an additional expectation over the private write outcomes, separately at each word. The second asks for one success event common to all words after those outcomes are fixed. It is not a claim about the expectation on the complementary event. Requiring both gives the second order. In particular, at $p=2,\delta=3/10$ the exact minima are [two and three names](TAPES.md#an-exact-two-versus-three-example).

The deterministic [cyclic-clock result at period one](https://github.com/20171806011/EM-FloatFormer/blob/2d33f285c9cb381783b36f4a3e80346ea1d7d511/research/causal-cyclic-clock-memory/README.md) costs order $\delta^{-p}$. Private randomization really does lower that exponent for fixed-word expected risk. It reaches the ordinary one-dimensional covering order only for $p=2$ in this family. No hardware, resource-universal or positive-speed-gap claim is made.

## Proof route

* [Model, loss and explicit constants](MODEL.md). The physical value decays under either neutral input. Either loading letter preserves a contracted part of the old state. Every finite word is legal; no averaging over input words.
* [Lower bound](LOWER.md). An arbitrary homogeneous finite stochastic chain approximating $q^n$ in mean square must pay for its discounted movement across its finitely many possible estimates. A finite projection and an adjacent-gap potential turn this into a lower bound already on one repeated neutral symbol. No deterministic pumping argument is used for mean risk.
* [Upper bound](UPPER.md). Deterministic aligned age intervals above a threshold meet a stochastically rounded spatial grid below it. A quadratic potential pays for all future rounding variance out of the decrease in the stored value. The same transition tables control arbitrary reloads.
* [All-stop tape](TAPES.md). One predetermined ray with repeated loads forces eventual failure with probability one below the stated threshold. The proof uses conditional probabilities of write paths, not an interchange of expectation and maximum.
* [Formal coverage and reproduction](COVERAGE.md). 109 new named Lean theorems, 148 reused; trust level 0, per-module kernel replay, transitive fresh replay, and an independent [exact CPU oracle](oracle.py). Run `bash verify.sh --cpu`, or `bash verify.sh --fresh` with the pinned Lean and mathlib environment.

Approximate counters are relevant background, but a multiplicative count estimate with a failure-probability parameter, as in [Nelson and Yu](https://arxiv.org/abs/2010.02116v2), is a different objective. Here the error is the expected physical decision loss, including arbitrary finite interleavings of the loading symbols. The lower bound is proved directly for this contract. No general priority claim is intended.
