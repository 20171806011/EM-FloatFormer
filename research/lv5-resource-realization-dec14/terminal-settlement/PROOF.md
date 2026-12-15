# Terminal settlement: the exact decision quotient and a one-bit meter

Follow-up to EM-FloatFormer 0d0645516c38, solely for terminal readout.
Static finite mode i with positive prior pi; joint entry mass
mu(i,s) for hidden, integer spend s. Each allowed finite adaptive tree
uses replies only, with declared reply/charge probabilities given mode
and action, independent of entry spend. Charges are nonnegative and
bounded, and the hard cap applies before answering. Compare entries
with the same posterior and per-mode maxima; hence the same eligible
trees under the prior result. There is no feedback from the settlement
channel during the tree.

## 1. What a terminal decision can distinguish

For fixed named feasible T, K_T(i,y,d) denotes the joint law of
visible leaf y and incremental spend d given mode i. The terminal
transcript e=(y,z) includes z=h(s+d), the real meter's (possibly
coarsened) settlement. Its vector of mode masses is

    m_T(e)_i = sum_{s,d:h(s+d)=z} mu(i,s) K_T(i,y,d).

Let nu_T place mass sum_i m_T(e)_i at normalized posterior
m_T(e)/sum_i m_T(e)_i, combining equal atoms and omitting zero masses.

**Exact all-loss quotient.** For a fixed admissible T, two entry laws
give identical terminal Bayes risks for every finite decision problem
iff nu_T agrees. Sufficiency follows by integrating the lower envelope
of the finitely many linear loss functions against nu_T. For necessity,
select an affine functional X=u·p injective on the finite union of
posterior supports (avoid finitely many hyperplanes). Two actions
suffice to measure each E[(X-k)_+]: give rewards u_i-k and 0,
then negate or shift to nonnegative losses. The hinge function for all
real k determines the projected law: slopes off atoms are minus the
upper-tail probabilities and their jumps are atom masses. Injection
gives the original law. Equivalently it is enough to test hinges at
the finitely many breakpoints and immediately outside the range.
For binary mode one can fix X=p(mode 1).

This is also Blackwell equivalence of the fixed-tree terminal
experiments, not mere equality of transcript names or raw joint law.
The posterior is a sufficient statistic: the transcript can be
recovered as a random draw from its conditional distribution given
that posterior, independent of mode. Full prior support lets the
joint-law equality induce the same conditional channel in every mode.
A separate explicit strictness example even with exact settlement and
no future charge: P(S=I|I)=3/4 versus 1/4, fair mode. They interchange
the two named spend labels, so both yield posterior law with weight
1/2 at 1/4 and 3/4, but distinct joint mode/spend distributions and
same maxima, prior and spend marginal. The relabeling argument applies
only to the stop experiment, not to all future offset experiments.

For a common finite menu of **named** trees, collect their nu_T. For a
fixed finite menu of terminal losses, keep only the corresponding
risk entries, which can be strictly less discriminating. If only the
best attainable risk is exposed, the quotient is equality of the lower
envelope over feasible T for each requested loss; equality of every
named tree's posterior law is sufficient but need not be necessary.
Deterministic trees plus finite blends already have these properties
if the blend seed is observed; a hidden randomized procedure can
instead be included as its own named experiment. The theorem is for
terminal decisions; it does not optimize retained bits or fit a policy.

## 2. A one-bit physical readout and its blind bins

Let the meter output h(t)=1[t>=K]. Suppose cumulative future
charge is at most integer D and the common cap permits these shifts.
Spend values with h(s+d) identical for every d=0,...,D may be merged
within each mode before computing any transcript law. For this meter
all s<K-D are one blind bin, s>=K another, and every s in
[K-D,K-1] is its own bin (intersect with actual spend support).
For each transcript and i, the formula in §1 uses only mode×bin
mass. Hence the aggregation is sufficient simultaneously for all
trees in this bounded class (even if the increments depend on outcomes
or modes, provided their law doesn't depend on prior realized spend).
If the class contains each guaranteed deterministic public offset
d=0,...,D, equality of *labeled mode×settlement laws* for those offsets
is also necessary for this aggregate: differences of successive tail
masses identify each singleton and tails identify the outer bins.
This necessity is for mode-labeled laws, not the unlabeled-posterior
decision problem. The exact decision characterization remains §1.

Strict same-maxima example, physically feasible: K=4, D=1, cap 5,
s=0,1,2,3,4. Start with each of ten joint entries 1/10. Move 1/20
from (0,1) to (0,0), and 1/20 from (1,0) to (1,1). Prior, spend
marginal, mode maxima and mode×bin masses stay equal. Every allowed
tree gives exactly identical mode×terminal-transcript law, even with
arbitrary terminal losses. This is stronger than an accidental
equality of a particular loss and demonstrates an exact readout
bottleneck below the nominal two-level joint information.

## 3. One marked sibling is enough, despite a fixed-loss miss

Two fair modes, hidden entry spend S in {0,1}, cap K=2, D=1. Compare
independent fair S (law J) against P(S=I|I)=5/8 (law H). Both have
same maxima (1,1), fair spend marginal and same prior. A stop settles
below threshold always. Allow one probe giving noisy binary name
R correct with probability 2/3, independent of S given I. Charge
1 *only* on marked outcome R=1. Both siblings are implementable and
pathwise safe without assuming the marked reply. When R=0 the meter
remains low and tells nothing more; when R=1 it reports S exactly.
The receiver learns that bit only at the end. Without marks, observing
R alone cannot distinguish the two decision experiments.

For 0–1 prediction, both entries have Bayes error 1/3 on this
experiment: the settlement likelihood ratio is at most 5/3 and cannot
overturn probe odds 2. However, take false-positive loss 3,
false-negative loss 1 (decision threshold 3/4). Under J predict 0
always, risk 1/2. Under H only marked meter-high has posterior 10/13;
its mass is 13/48 and the benefit over always 0 is exactly 1/48,
so risk 23/48. The relevant observation is a real terminal bit, not
conditioning on a favorable outcome and omitting the sibling. A
constant shift by 1 could also reveal S if that extra experiment were
permitted; no claim of unique optimal marking. With H correlation
3/4 instead, even ordinary 0–1 loss detects the mark: risk 7/24
versus J's 1/3. Both cases use genuinely noisy positive replies.
Two modes and two spend values are necessary for distinct joint laws
with the same two marginals; two replies give the smallest nontrivial
marked-sibling action. This is not a claim about all physical meters.

## Verification boundary

The exact Python replay constructs every probability as a rational and
checks posterior-law, capped-readout, loss and repaired correlation
examples. The Lean spine checks bounded threshold, integer bin
indicator and finite rational-comparison arithmetic. The likelihood
and posterior-law theorem are proved in this document, not Lean.
No Qwen, I/Q, physical measurements, code publication or costs.
