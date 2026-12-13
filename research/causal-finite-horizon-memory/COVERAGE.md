# Audit map and exact checks

## Reproduction

Python 3.12 (tested 3.12.16), standard library only. From this directory:

```sh
bash verify.sh --cpu
```

For Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, use a built [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its dependencies. Set `M2_TOOLS` to the absolute parent of `lean-4.36.0-linux` and `mathlib4`, or supply absolute `PATH` and `LEAN_PATH` entries. The scripts install nothing and use no network.

```sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh --fresh
```

Ordinary verification checks the SHA-256 manifest and exact regeneration of [EXACT.json](EXACT.json). It builds clean source copies in a temporary directory, invokes `lean -j2 --trust=0 -DwarningAsError=true` per module, checks the axiom lists of the named theorems against `propext`, `Classical.choice` and `Quot.sound`, runs `leanchecker -v` per module, and requires a byte-identical [LEAN.txt](LEAN.txt). The second command adds `leanchecker --fresh -v Replay` on all transitive imports. The optional `--emit-lean` generates a record only, not the full audit.

## What is kernel-checked

**377 named Lean theorems: 120 new in 18 modules, 257 reused.** The first 38 modules through [Simultaneous.lean](Simultaneous.lean) are unchanged from the [private-write release](https://github.com/20171806011/EM-FloatFormer/blob/69cfe568c12b8a07a64a4dfca526207d8a9cb24a/research/causal-private-write-memory/README.md). [Replay.lean](Replay.lean) imports the old and new endpoints. All new theorems use namespace `Marginal.Horizon`. The oracle is not imported.

* **First exit from any finite kernel (67 new theorems).** [Recur](Recur.lean), [Loops](Loops.lean), [Envelope](Envelope.lean), [Dual](Dual.lean), [Window](Window.lean) prove the return profile certificate. [Passage](Passage.lean), [Taboo](Taboo.lean), [Elimination](Elimination.lean), [FirstHit](FirstHit.lean) derive its applicability to arbitrary finite time-homogeneous transition matrices. `window_obstruction` takes a starting state, a live set with its cardinality bound, and the window constraint. It does **not** assume a decomposition into geometric loops. Nonexit chains are allowed. `inWindow` is a finite sum against the recursively defined first-exit weights.
* **Physical comparison and integer blocks (9).** [Testing](Testing.lean) links the physical conditional risk, after every possible preceding word and load outcome, to the first-exit score. [Scaled](Scaled.lean) constructs the integer window and proves its length and separation. [Survival](Survival.lean), below, includes the initial stop and connects the repeated block to the ordinary chronological-path definition.
* **Exponential stopping control (29).** [ExpRows](ExpRows.lean) and [Charges](Charges.lean) prove the two-sided exponential inequality for the grid. [Hazard](Hazard.lean) and [Spend](Spend.lean) cover high-cell updates, charges for entering the grid, contraction, loads from both name types, and zero. Proofs quantify over actual possible truths; the writer does not know the truth.
* **Contracts and matching scale (15).** [Survival](Survival.lean) defines `testPath` and `survival` by testing the conditional physical loss at every prefix and taking finite expectations over the next write. The existing word prefix is newest-first, the future word is chronological. [FiniteTape](FiniteTape.lean) selects homogeneous rows on a finite alphabet and proves the all-word probability bound with the common signed answer table. [ScaleLaw](ScaleLaw.lean) proves `scale_upper` and `scale_lower` in a shared exponential parameter. In the latter the order is: one block length, then **all** finite name types, all writers of the allowed size and all repetition counts. The ray is not chosen by observing the coins.

The parameter conversion, big-Theta statement and logarithmic inversion in [INVERSION.md](INVERSION.md), the finite short-cutoff deterministic argument in [ENCODER.md](ENCODER.md#5-deterministic-endpoints-written), the examples below, and the interpretation of the finite recursions as events of iid tape draws are written arguments, not separate Lean asymptotic or measure-theoretic theorems. The finite laws are exact real probability vectors. The upper construction is mathematical existence, not verified bounded-bit random sampling or a wall-clock implementation.

## Independent exact CPU oracle

[oracle.py](oracle.py) reads no project sources or records. It uses integer arithmetic and fractions, not simulation.

1. **First exit.** Enumerate all kernels with 1, 2 or 3 live states and one outside state, row weights in multiples of $1/2$, and each live start: 1,039 kernels and 3,075 kernel/start combinations. Direct matrix powers give the exit columns. Removing the starting state gives a smaller matrix for first returns and no-return exits. Check **141,372** renewal identities, the truncated mass cap and three admissible timing windows per start (9,225 bounds). This includes rows with all their mass in the truncated return law.
2. **Profile transfer.** Independently expand truncated geometric convolutions by polynomial powers rather than solving the backward recursions. Use 35 quarter-weight return rows supported on lengths 1, 2 and 5, including nonterminating rows. At $L=27,W=2,m=3,e=1/2$ check 105 successive profiles: 3,150 single-time tests and 48,825 pairs, including the quadratic transfer and time-gap potential.
3. **Small actual-risk audit.** Test the two-name writer at $p=2,\delta=3/10$ from the [previous exact example](https://github.com/20171806011/EM-FloatFormer/blob/69cfe568c12b8a07a64a4dfca526207d8a9cb24a/research/causal-private-write-memory/TAPES.md#an-exact-two-versus-three-example). Centers are $3/4,1/4$; start high and load high. A high name stays high on neutral input with probability $2/3$; a low name remains low. With $z=x^2$ rational and center $c$, set $d=16(z+c^2)-\delta^2(4+z)(4+c^2)$. The exact chord test is $d\le0$ or $d^2\le1024c^2 z$. Kill mass at failed prefixes before continuing the name law. The 88,573 reduced words through length 10 cover 1,398,101 actual words with the two identical neutral actions counted separately. The minimum survival is $64/729$ at length 10, attained by `AABABABABA` where `B` means $B_1$. This is a result for that writer, **not** an optimizer over all two-name policies. Its fixed-word expected-risk guarantee does not imply a uniform high-probability guarantee.

### An interior finite-horizon certificate

For a non-endpoint numerical test choose

$$
p=4,\quad\delta=2^{-128},\quad \tau=2^{-132},\quad
H=2^{200},\quad \alpha=2^{-20}.
$$

Then $a=2^{-44}$, $N=2^{176}$, $G=256$, and $\delta^{-1}<N<H<\delta^{-p}$. The scale upper uses fewer than $2^{188}$ names and has failure at most $2H\exp(-32)/(N-4)<\alpha$. The scale lower applies to $m=2^{130}=N/A_4$ names and $n=2^{63}$ blocks. Its survival upper bound is at most $1/(1+n\exp(-32)/16)<1/1000$. Thus **131 to 188 bits** bracket the private optimum in this test. A rational enclosure for $\exp(32)$ uses the Taylor sum through degree 64 and bounds the remaining positive terms by the first omitted term times $1/(1-32/66)$.

In contrast a deterministic writer requires **at least 197 bits on the same horizon**, even on a single repeated neutral symbol. If $m\le d=H/16=2^{196}$, a repetition among dates $0,\ldots,m$ gives an early date $i<m$ and a period at most $m$. Choose the first date $j\ge H/2$ on this cycle congruent to $i$. Then $j\le H/2+d\le H$; $x_i\ge d^{-1/4}=2^{-49}$, whereas $x_j<(3/4)2^{-49}$. Their gap exceeds $3\delta$. A deterministic writer has no positive chance to pass both if it assigns the same name. The exact integer inequalities and exponential enclosure are checked by `interior()`. The cardinalities are deliberately large enough to overcome loose constants. This is an arithmetic certificate, **not** an allocation or enumeration of $2^{188}$ names, nor execution of a stream of length $2^{200}$.
