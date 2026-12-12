# How late can a fresh receipt first matter?

**A sharp conditional-prediction test for a single memory cut.** Consider a calibrated $N$-state hidden Markov experiment with a homogeneous, visible edge tag; all finite tag words have positive probability from every cut history. Late questions ask for Bernoulli probabilities about the **then-current** state, under Brier loss. The trait functions together with the constant function have rank $r+1$, $1\le r\le N-1$.

Two cut histories may share a memory name for exact answers after **every** future word if and only if they give the same answers through depth

$$
L=\binom{N}{2}-\binom{r+1}{2}.
$$

The test uses conditional probabilities or cross-products of tagged joint masses. No access to the hidden state is required by the decoder. For every $1\le r<N-1$, a **strictly positive** homogeneous physical kernel with $L+1$ possible tags needs depth $L$. The general bound counts *which* normalized target coordinates must agree, not just the number of hidden-state pairs.

## One live read versus a delayed copy

In the sharp family there are $m\ge1$ observed old contexts, and an $s\ge2$-valued noisy instrument. A delayed packet and an optional live read have identical conditional marginal laws given the context. Even their separate joint laws with any one present target bit agree. Yet the live read can change a later answer. The two measurements use the same sensor but different physical state draws.

The encoder knows the context and delayed packet; the live encoder can also read the new value **before** the cut. After that, only its name, the subsequent visible tag word and the late question are available. Width counts names, not bits.

| Exact benchmark, all stops up to $h$ | $h<L$ | $h\ge L$, also unbounded |
|---|---:|---:|
| Live benchmark with live access | 1 | $ms$ |
| Live benchmark with old context and delayed packet only | 1 | impossible at any width |
| Old-only benchmark with old context and delayed packet | 1 | $m$ |

Here $m$ is not free side information at decoding. Question 1 alone separates the $ms$ live answers on a common length-$L$ word. The statement is about **zero excess risk**; the gain can be very small. At $N=3,r=1,m=2,s=3$, the first separating word has length two. In context 0 its probability is $33/512$, and its conditional improvement in Brier loss is only $1/443762938257408$.

## Boundary of the result

- A report is evaluated **given** the same realized continuation. Forecasting the likelihood of that continuation is different: in the very same example the first tag's probability varies with the receipt.
- A common decoder for given words need not implement an optimal adaptive sensing policy. Actions, tag probabilities, and hard execution costs cannot be discarded for that problem.
- The future transcript is replayable. Only one cut is charged. These are not widths for an online controller required to update in place, and subsequent questions concern an evolving state, not a single immutable hidden bit.
- This is an exact finite model, not an empirical independence test or a claim that a time stamp alone authenticates an innovation.

[Conditional certificate and proof](CERTIFICATE.md) · [Positive sharp example and memory proof](CONSTRUCTION.md) · [Scope, related work and verification](COVERAGE.md)

## Replay

From this directory, with Python 3.10+ (standard library):

```sh
bash verify.sh --cpu
```

For Lean 4.36.0 and a prepared mathlib installation, set `M2_TOOLS` to a directory containing `lean-4.36.0-linux/bin` and `mathlib4/.lake`, or supply the tools on `PATH` and absolute dependency directories on `LEAN_PATH`. No installation or network step is performed.

```sh
bash verify.sh           # hashes, exact CPU, trust=0 builds and per-module kernel replay
bash verify.sh --fresh   # additionally replay all imports from aggregate Replay
```

The full pinned records are [EXACT.json](EXACT.json) and [LEAN.txt](LEAN.txt). The hash list covers the checked sources, records and documentation.
