# Verification ledger

All data in this directory are synthetic. Offline CPU only. No private
data, physical measurements, model weights, or new training.

## Machine-checked pieces

Stock Lean 4.36.0 x86-64 Linux; no external package dependencies.
[verify.py](verify.py) pins both tool hashes, compiles in an empty
temporary directory at trust zero with warnings as errors, queries the
axioms of all 77 named theorem declarations (only Lean's propext,
Quot.sound and Classical.choice permitted), checks each of nine modules
with leanchecker, strips only each first dependency import and recompiles
the joined body, then checks the joined body both normally and under
`--fresh`. [lean-replay.txt](lean-replay.txt) records the run: 23 command
statuses, including the version check, all zero. This is not a claim
that all of [the paper](PROOF.md) was translated to Lean.

- **Repair** (9), **Geometric** (8): a finite weighted adaptive tree with
  header, paid or known reads, arbitrary state-dependent posterior
  repair prices, and reconstruction. Theorems `kraft` and
  `information_cut` give the sum and product inequalities for an
  arbitrary duplicate-free compatible list of finite words, using a
  rational AM–GM proof, not a real logarithm library.
- **Inventory** (9): `reserve_witness`, `reserve_all`,
  `reserve_least`, `sharp_cut_test` prove the maximum over independent
  deadlines, least inventory recursion, and both logical directions of
  the common cut criterion in scaled natural units. Access constraints
  enter as a single predicate on the read table.
- **Net** (14), **Route** (4), **Hoffman** (8), **Layers** (3): a
  finite directed multigraph, residual-route arguments, lower/upper
  cut equivalence and exact decomposition into a list of D integral
  circulations. No call to an external optimization solver.
- **Calendar** (11), **Synthesis** (11): the six wire types, each
  conservation identity, synthesis lift and projection including the
  zero dummy anchor, existence of a list of feasible unit plans with
  exactly the requested hold totals and no extra reads,
  and the update implication that a held packet was either read or held
  previously. The large integer inequality in the BSC example uses
  `decide +kernel`.

## Written bridges and limits

- Constructing the decoding tree from a policy, the posterior law, taking
  logarithms, integrating coins, using the Bayes risk and contracting the
  error profile are written. The product theorem assumes a legal tree;
  it does not formalize an arbitrary probabilistic agent.
- Supplying complete duplicate-free port and wire enumerations, verifying
  that the standard clock with dummy start is a single cycle, casting
  horizon-indexed natural tables to the integer calendar tables and
  translating unit plans into data-storing controllers are written.
  Least inventory, the abstract integral circulation argument, and
  calendar synthesis themselves are formal. Real-coefficient extensions,
  seed accounting, graph complexity and LP claims are written.
- The universal sharp factor, necessary loss criterion, one-letter
  covering construction, log-loss channel characterizations (including
  the wrong-letter inequality), Hamming posterior interpretation,
  and interpretation of failure modes are mathematical derivations,
  not kernel-checked claims. Finite evidence is supplementary only.

## Exact independent computational checks

[exact.py](exact.py) regenerates [exact.json](exact.json) without
packages, network or file inputs. Two runs gave identical bytes.
Assertions must be enabled.

1. All 5,184 two-packet two-stage cases with arbitrary permission masks,
   both capacities from {1,2}, one read per stage and all gains on the
   half-grid agree with a separate tiny raw-schedule verifier:
   1,132 feasible, 4,052 infeasible. Every returned circulation, hard
   layer, edge total, and obstruction inequality is checked with
   integers. The seven-deadline instance passes all seven single-test
   deletions but fails globally with cut sums 105 versus 98 at scale
   14. The sample lists, for each public seed and stage, the pair
   [requested indices, held indices], zero-based.
2. All 36,864 first encoders of a uniform three-bit word to a bit
   jointly with one second-stage adaptive address and binary update are
   checked in product form. The per-coordinate maximum of the three
   choices (skip, first, second) checks 27 deadline combinations per
   controller without rounding entropy. The cut is tight for 888
   controllers and its lower bound vanishes for 1,416.
3. All 32,768 binary words in the 15-bit Hamming example give 2,048
   disjoint size-16 cells with one instance of every flip label in each;
   the 9/32 crossover and strict integer inequality are exact.
4. The wrong-letter inequality passes 3,515 strict rational interval
   tests at sorted priors of denominator 3q for q=3 through 9, skipping
   vertices and the uniform equality point. Logarithms use the atanh
   series with a positive, geometrically bounded tail.
5. In the two-bit revealed-branch example exactly XOR and its complement
   out of all 16 binary encoders permit both zero-error responses.
