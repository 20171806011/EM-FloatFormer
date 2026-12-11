# Round 3 errata: the numbers survive, two lower-bound arguments change

The [frozen original prediction](https://github.com/20171806011/EM-FloatFormer/commit/5a923029b30d83d3a51fd50a5d2e465681949631),
[original finite results](https://github.com/20171806011/EM-FloatFormer/commit/e0687b21645f0bbd65628535890ced304fe34fe7),
and [integrated Round 3](https://github.com/20171806011/EM-FloatFormer/commit/f364ec6746d47fbe0afae3f5eff788293283ae2a)
remain unchanged. The Work review identified both gaps. We reproduce
them below and replace the affected necessity arguments. This errata
does not modify the asymptotic memory theorem or its autonomous
subsequence gap.

## 1. A single error radius is half of a pairwise diameter

In units of 1/52, the sensor noise radius is 6 and the answer error
radius is 4. The correct pair test is sensor gap **greater than 12**
or queried target gap **at most 8**. The preregistered analytic
argument and the original Lean hold condition used 4 instead of 8.
The original Python receipt solver used the correct simultaneous
answer interval and was not affected.

Counterexample to the old necessity statements: worlds (0,0) and
(1,0) have q1 targets 0 and 5. A and B readout gaps are 7 and 12,
both permitting a common receipt; nevertheless the q1 target
intervals intersect (their midpoint 2.5 works). In particular the
old statements requiring q1 alone to separate the A readings or to
restrict B to outer rows cannot be patched by changing the constant
while keeping those statements.

**Replacement proof.** Use one two-question probe table per label.
When q2 uses A, distinct rows with different q2 targets require A
gap >12; within one row distinct columns already have A gap ≥13.
When q1 uses A and q2 uses B, q2 disallows any adjacent rows in the
same cell. Within a row the A gap is ≥13. Between the two outer
rows, if the q1 target gap is at most 8, the columns differ by one
in the opposing direction, giving A gap 27; otherwise q1 requires
A gap >12. In both of these types every pair is therefore A separated
by at least 13 on an integer coordinate spanning only 40. No label
of these types contains more than four worlds. For q1 and q2 both
B, there is at most one member of each row and only opposite rows
may coexist. Skipping a probe does not increase feasibility: ignore
any available probe. Hence any postselect policy has at most four
worlds per label and needs ≥3 labels. The original constructive
A-only code and the crossed-row code still work. A fixed B needs
the three middle-row singleton labels and at least three paired
outer-row labels, attained by matching columns across outer rows.
No read requires all nine. The first stage retains the row in three
labels for these upper bounds. The new CPU solver obtains six
widths 9/3/3/3/3/6, with exact maximum two-question cell sizes
AA/AB/BA/BB of 4/4/3/2. Bench.lean's old positive witnesses are not
revoked; its two overstrong single-question necessity statements
are not evidence about the stipulated tolerance.

## 2. Do not charge an entire continuous band to a single label

The original constructive upper bound groups whole bands; that
restriction is not legitimate for a lower bound. At σ=7/32, for
example, individual real points (0,0) and (1/2,1/2) can share
a complementary-read cell even though their band rectangles
cannot be grouped as a whole.

**Replacement lower bounds on actual points.** Use the grid
{a,b,c,d}², with a=1/16, b=1/2, c=9/16, d=1. Let P={a,b}
and Q={c,d}. At σ=7/32 the readings within either pair of P or
Q have intersecting closed ranges, while their coordinate targets
differ by >1/8. The product P² requires four distinct labels even
with postselect. For preselect, P², P×Q and Q×P would each exhaust
four labels if only four existed. The label containing (a,a) cannot
serve a point in P×Q if it preselects the first probe, and cannot
serve a point in Q×P if it preselects the second. This forces five.
A globally fixed first probe requires six on P×{a,b,d}, with the
symmetric argument for the second probe. No read needs nine by
choosing one real point per distinct band in each axis.

For complementary reads price the four middle×middle points at 1/4,
and all other twelve at 1/2. A cell contained in one band-pair has
total price at most one. A cell crossing band-pairs must have a
gap >7/16 in both coordinates between different band-pairs. Thus
it cannot visit three signatures. If it visits two signatures,
each contains only one of its actual points: any middle coordinate
must choose the only endpoint strictly far enough from the other
outer band. The total price is again at most one. Total price is
seven, giving the required lower bound without restricting what a
continuous encoder can split. The Lean pair implications and exact
subset check independently verify the local certificate.

Monotonicity carries these lower bounds up to 15/32, where
{a,b,d}² gives nine distinct targets and all pairs have overlapping
receipt intervals for both probes. Below 7/32 low-noise no-read
and fixed/cross/preselect bounds already follow from the three
bands (hold one coordinate fixed for cross, and note a selected
probe can serve at most one target pair per observed band among
nine representatives for pre/fixed). The original band-color
constructions work on the whole continuous support, so the two
closed thresholds and all three regime tables remain unchanged.

## Check and scope

Run `bash verify.sh` with Python 3.10+, Lean 4.36.0 (611c117b),
and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 plus its
dependencies on LEAN_PATH. The standard-library solver enumerates
label subsets by actual pair tests on legal input points. It verifies
the 16-point lower bounds as well as the corrected 9-point holdout;
the conditional grouping is independent of the original interval
oracle. Errata.lean checks the common-receipt/diameter equivalence
in an ordered field, local two-question implications, counterexample,
upper witnesses, and complementary pricing ingredients. Global
combinatorial counts and lifting/writing are documented above as
written reasoning; the numerical table is also checked by exact
integer replay. No root claims are made from an incorrectly scaled
Lean definition.
