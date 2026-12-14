# Verification map

This directory is a **restricted mathematical result**. The experiment, the
finite realizations and the statistical argument form a written proof with
machine-checked components. In particular the second model in
[FIXED_SCALE.md](FIXED_SCALE.md) is **not** a Lean theorem. No experiment
here uses an RF dataset, a GPU, an external service or a trained model.

## Reproduce

Use standard Python 3 with assertions enabled and the pinned x86-64 Linux
Lean 4.36.0 distribution. Set `PATH` so `lean` and `leanchecker` resolve to
the actual binaries, not a version-manager shim. Set `MATHLIB_ROOT` to a
built checkout of mathlib4 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, including the packages
listed in [the lock file](toolchain-lock.json). The verifier does not
install software, download anything or write to that checkout.

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py
```

The default command reruns the four Python audits, compares them byte for
byte, compiles in a new empty temporary directory, checks imported proof
modules, and compares the resulting transcript to
[evidence/kernel.txt](evidence/kernel.txt). Use `python3 -B verify.py --print`
to regenerate **only** the kernel transcript on stdout. The individual
arithmetic checks can run without Lean:

```sh
python3 -B audit.py     | cmp - evidence/rational.txt
python3 -B rawaudit.py  | cmp - evidence/raw.txt
python3 -B capsule.py   | cmp - evidence/capsule.txt
python3 -B rateaudit.py | cmp - evidence/fixed.txt
```

The lock checks the exact executable hashes, version string and selected
mathlib metadata, not every installed dependency byte. This is a replay
in the standard Lean/mathlib trust setting, not an independently
implemented type checker or a bootstrapped proof of the toolchain.

## Lean commands and coverage

The recorded run invokes `lean --version` and, for each of the eight
modules below, the following pair with the actual file stem in place of X:

```sh
lean -j2 --trust=0 -DwarningAsError=true -o X.olean X.lean
leanchecker -v X
```

The driver then generates a ninth file `Replay.lean` importing the eight
modules and issuing `#print axioms` for each of the 64 named theorems.
The same two commands on `Replay` and `leanchecker --fresh -v Replay` finish
the run. [The transcript](evidence/kernel.txt) lists command results, proof
source digests and individual axiom reports. The driver accepts only
`propext`, `Classical.choice`, and `Quot.sound`; it rejects placeholder
proofs and ad hoc proof shortcuts. Trust zero does **not** mean axiom-free.

| Lean module | What the actual statements cover |
|---|---|
| [NullTree](src/NullTree.lean) | Algebra of marginalization, posterior moments, squared forecast risk, predictable two-branch tree isometry, comparison and regret inequalities. |
| [PilotPlanning](src/PilotPlanning.lean) | Finite top-menu bound, cancellations for common and exchanged slots, $17/8$ and $25/8$ stability algebra. |
| [Envelope](src/Envelope.lean) | Real interval integrals for soft cells, density-constrained variance and the $1/(192M^2)$ calibration loss lower bound. In particular `memory_converse` takes the actual cell densities and moment hypotheses, not the desired bound as input. |
| [Ordered](src/Ordered.lean) | Quadratic-over-linear supports, finite re-centering, ordered slopes and maximizing lines. |
| [Sharp](src/Sharp.lean) | Radix and separation inequalities, finite packing, the loss threshold and the arithmetic for tag, first-slot and sign-use tests. |
| [Hidden](src/Hidden.lean) | One-event algebra, hidden-sign averaging, affine centering; upper bound and attainment in an abstract finite score program including randomization; evaluation of the three-slot witness scores and the $5/18432$ gap. |
| [ExchangeLaw](src/ExchangeLaw.lean) | Exchange inequalities, summed score bounds, and the change between the five-pair and six-pair boundaries. |
| [Handoff](src/Handoff.lean) | Strict equal-allocation inequalities and finite cardinality/product constraints for the joint encoding step. |

The correspondence of the probability laws to those algebraic hypotheses
is written, not automatic. In particular: the complete/observed tape
likelihood derivations, exact reachability, no-merge and sufficiency
arguments, identification of equality cases, continuum partition and
high-rate limit, general packet composition, asymptotic bounds, and
adaptive entropy and streaming-code proof are **written**. The source
files, not this table, delimit each formal statement.

## Exact CPU checks

* [audit.py](audit.py) and [its output](evidence/rational.txt): all maps on
  two small finite priors for one through four old labels, ordered
  partitions, closed score comparisons, and $r=1,\ldots,4$, $M=2,4$
  posterior counts, per-query gains, denominators and truncation costs.
  The largest check here has 16,384 full descriptors before merging.
* [rawaudit.py](rawaudit.py) and [its output](evidence/raw.txt): independent
  summation over the latent two-slot world followed by causal, observable
  history optimization for $r=1,2$. It agrees with the closed form on 72
  conditional-mean and read-budget instances. This does not optimize the
  downstream state profile by exhaustive search.
* [capsule.py](capsule.py) and [its output](evidence/capsule.txt):
  three-slot timing decisions, receipt paths, exchange counts, and rational
  brackets for the odd-cardinality minimizer. The brackets are not exact
  expressions for a generally irrational stationary point.
* [rateaudit.py](rateaudit.py) and [its output](evidence/fixed.txt):
  3,330 observed paths in small fresh-target experiments, 16 and 256
  binary-label maps on two and three signs, a rational enclosure using
  the positive entropy series, and 528 cyclic schedule checks. These
  finite checks do not prove the coding limit or optimality by themselves.

The source code uses exact integer and rational arithmetic for these
checks. The likelihood checks are finite-instance replays, not
independent experimental evidence or a novelty search. See the prior-art
discussion in [REDUCTION.md](REDUCTION.md) and
[FIXED_SCALE.md](FIXED_SCALE.md).
