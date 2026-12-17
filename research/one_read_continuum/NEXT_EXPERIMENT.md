# A falsifiable next step and a deliberately bold conjecture

Status labels: **proved written results** are in the other stage notes,
with their **kernel-checked subsets** in VERIFICATION.md. Numerical tests
are construction checks. Everything explicitly called a conjecture here
is unproved and must not be reported as a theorem.

## The bold conjecture

**Four-question rigidity conjecture.** In the same exact-state A2 one-read
model at delta=1, sigma=epsilon^(1/4), the fixed four questions

    {0, 1/2, 1, sqrt(2)-1}

already require coefficient 1, even though every endpoint-containing
three-question subset of the form {0,tau,1} needs only 7/8. If true, the
unrestricted continuous-query coefficient is exactly 1.

Intuitively, a cache can store two remainders and let tomorrow's noisy
measurement choose which repeated candidate was meant. Three questions
can share one choice of coordinates. A fourth incompatible mixing rule
may prevent that repeated-candidate trick from working for the whole
state group. This is intentionally stronger than what we proved: an
arbitrary nonlattice encoder might refute it. The no-common-period lemma
is a clue, not evidence that all such encoders fail.

## Immediate technical question, with a stopping condition

Before attacking all encoders, analyze the *actual* three-query code in
THREE_AND_FOUR_QUERIES.md at the fourth question u=sqrt(2)-1. Keep the
compact source, its density, the tangent anchor and W cell, signed
quantizers, one Gaussian sample, and the full bounded set of feasible
aliases. Do not replace that set by an infinite dense subgroup.

1. Derive the conditional likelihood and target differences for distinct
   feasible alias pairs inside a positive-mass collection of cache cells.
2. Use a quantitative irrational-rotation/Diophantine count, with all
   constants and finite ranges, to lower-bound their Gaussian testing
   overlap. Alternatively construct a decoder that exploits those ranges
   and avoids the suggested ambiguity.
3. Prove either that this code's fourth-query MSE/r^2 diverges (or stays
   above the allowed budget after any stated rescaling), or that it still
   reaches the target risk. A pair of isolated zero-mass states, absence
   of an infinite lattice spacing, or a finite Monte Carlo fit does not
   satisfy this goal.

**Stop this subtask** when one of those two rigorous conclusions is
obtained with reproducible Lean kernels and written probability assembly,
or when a concrete positive-mass counterexample invalidates its proposed
alias-count lemma. Commit that conclusion before changing the encoder.
Only then attempt the broader conjecture: an unrestricted code with
coefficient strictly below 1 refutes it; an unrestricted lower bound above
7/8 advances it. Failure of one lattice cache does neither by itself.

## Memory in cache, environment, and a reusable weight block

Use a matched three-arm experiment at the rational grid or three-query
family, where the information-theoretic rate is now known:

* Store target coordinates and use a constant reader.
* Use the same state cache budget and one new observation with a reader
  choosing among a fixed K affine formulas.
* Use the same observation count and allow the nonlinear modular reader,
  or a specified approximation to it implemented by a reusable block.

Count b cache bits plus w bits for **any sample-specific weight choice**.
The pair has at most 2^(b+w) possibilities; `weights_count` checks this
accounting. It cannot evade a lower bound by renaming state bits weights.
Global weights are shared operators chosen independently of the current
state. They add no state information to the unrestricted A2 model; they
can change which computations a restricted reader can perform. Give all
arms the same global weight-storage budget and report parameter precision,
architecture and execution steps. Fixed storage does not imply fixed
functional complexity if recurrence or a program loop is allowed.

A concrete distinguishable prediction follows from the proved stages:
with b=(7/8+o(1))log2(1/epsilon), the modular reader can succeed for the
finite query families, while every fixed-K affine-form reader fails
asymptotically. Any finite feedforward ReLU implementation that succeeds
must increase its number of units at least logarithmically according to
the coarse necessary bound in BOUNDED_PIECES.md. The corresponding claim
for a fixed SiLU block is **not** proved. Testing a compiler or a learned
patch therefore needs held-out questions, not just fitting observed probe
responses. Opposite feedback mechanisms from the parent branch remain a
separate identifiability obstruction.

No extra observation, sample-dependent high-precision real weight, query
known at encoding, or old noisy sample relabeled as a fresh replicate is
allowed. A successful reusable operator would show computational reuse;
it would not manufacture missing old-state information.
