# One more label may buy nothing: a parity law for passive posterior forecasts

**一句话。** 同一信号源上，用两个、三个、四个、五个、六个旧名字做时齐同后验同报预测，最优永久误差依次是 1/8、1/24、1/24、1/40、1/40。增加一个名字有时完全不改善精度；如果不强求同后验同报，每个新名字都有用。给免费时钟只救了两个名字的特例。以下是一个受限模型的完整计价，名字不是比特，观测是被动的。

## 1. Problem and exact answer

Let a known binary-state hidden process emit the following symbols. In the
table x is the probability that its current hidden bit is one given the
complete visible history. Initially x=1/2. Write h for that history.

| symbol | conditional probability | next x |
|---|---:|---:|
| A | (1+2x)/8 | 0 |
| B | (3−2x)/8 | 1 |
| L | 1/4 | x/2 |
| H | 1/4 | (1+x)/2 |

A forecaster predicts **the probability of the next A**, not the realized
binary outcome. The full-history reference is p(x)=1/8+x/4. For a finite
deterministic controller the cost is the supremum over *all* finite h,
including the empty history, of |report(h)−p(x(h))|. Every finite word
has positive mass. There is no sensing choice, feedback probe, question
selection, time discount, average-case convention or randomized tape.

Capacity q≥1 counts labels, not bits. There are at most q labels at each
time; unused ones are allowed. An online transition reads just the current
label and the arriving symbol, and a report reads just the current label.
Only in the clocked relaxation can both also read time. No last symbol,
old report, posterior, uncounted register or pre-observation is available.
An offline recoder instead gets the whole history afresh at each stop,
maps it to one of q labels, then uses a q-label readout.

A **tie** requires equal reports, not necessarily equal labels, when two
histories have equal posterior. Same-time ties compare equal-length words;
global ties compare words of any lengths. A stationary controller has
time-independent transition and readout; this is distinct from stationarity
of the source.

**Theorem.** The table gives the *minimum* permanent probability error,
not a loose asymptote. The values include q=1.

| regime | q odd | q=2 | q even, q≥4 |
|---|---:|---:|---:|
| Offline q-label recoder, even with a global tie | 1/(8q) | 1/16 | 1/(8q) |
| Online, ties not required, stationary strategy enough | 1/(8q) | 1/16 | 1/(8q) |
| Online, same-time ties, free public clock | 1/(8q) | 1/12 | 1/[8(q−1)] |
| Online, global ties, even with a free clock | 1/(8q) | 1/8 | 1/[8(q−1)] |
| Online, same-time ties, stationary strategy required | 1/(8q) | 1/8 | 1/[8(q−1)] |

With uncompressed access and no q-label output restriction the reference
itself has error zero. This theorem is about what is lost after the label
restriction. It does **not** suggest histories at equal posterior have
different true probabilities. Their true predictions agree exactly.

Both the original P4 and the strictly positive P4+ realize the theorem.
The source constructions are given in §6. The argument is self-contained.

## 2. Baseline and constructive upper bounds

Change to posterior units: write r=4e, and convert a report p̂ to
4(p̂−1/8). The target is now x and the tolerated error is r. Reports
outside [0,1] are allowed in the lower bounds. At time n+1, the entire
grid i/N, 0≤i≤N, N=2^n is reachable. Start with A or B then use n
halvings L,H. In particular all those points occur **at one time**.

If 2qr<1, take a fine enough grid and a positive integer k with
2rN<k and qk<N. The q+1 points 0,k,...,qk in grid units need distinct
reports. This proves r≥1/(2q) even offline with a clock. The clipped
offline cell index min(q−1, floor(qx)) and the cell midpoint attain it.

For online operation start at j=floor(q/2). The following stationary rule
is an actual label update, **not** recomputation of x:

| arrival | new label from j |
|---|---:|
| A | 0 |
| B | q−1 |
| L | floor(j/2) |
| H | floor((q+j)/2) |

Report the midpoint (j+1/2)/q in posterior units. Inductively
j ≤ qx ≤ j+1. Indeed halving [j,j+1] or [j+q,j+q+1] puts the whole
closed interval in its indicated closed unit cell. This proves the free
upper bound for every q.

For odd q a positive internal boundary i/q is never dyadic. All reachable
x are dyadic, so, including the endpoint conventions, this rule gives a
single report for each x across all times. Equivalently the Lean proof
tracks the right edge and proves it can be reached only at x=1.
For even q, BL and AH both give x=1/2, but the labels are q/2−1 and
q/2. The first failure is already q=2. The obstruction below proves why
a *different* clever controller usually cannot fix this at the same cost.
Using only q−1 labels gives a global-tie stationary upper bound for every
even q, including the constant q=2 case.

## 3. The finite mesh obstruction (main step)

Here q=m+1 is even, m=2h+1≥3, and no ordering or interval structure of
the labels is assumed. Suppose, for a contradiction, that 2mr<1.
For any sufficiently large N=2^n, choose k≥1 with 2rN<k and mk<N,
e.g. k=floor((N−1)/m). Select one actual history per parent grid index
0,...,N. At the next time use its two children:

    parent i       L child i       H child N+i .

Child indices have unit 1/(2N). The only duplication here is N itself,
from L at parent N and H at parent 0. Suppose just these two histories
receive equal reports. Choose one of their child labels to represent N;
we have **not** supposed the labels agree. All arguments below use their
common report. Parent labels are different for indices separated by ≥k.
Child reports are different for separation ≥2k. Two equal parent labels
force equal child reports for each fixed arriving symbol.

**Claim.** No child y≤N−k may have the report of N. Otherwise let a be
the last parent index in [0,y] carrying the label of parent 0. Then H
from a has the report of N, as does L from y. Thus

    N+a < y+2k,  so  y−a > N−2k ≥ (m−2)k+1.

In particular parents 0,y,N have three different labels: y differs from
0 by maximality of a, and both are ≥k from N. Now mark the m−1 parent
indices

    a+1+i k,      0 ≤ i ≤ m−2 .

All lie strictly after a, before y and at most N+a−2k. Their labels are
pairwise different by spacing, different from that of 0 by maximality of
a, and different from that of N by spacing. None can carry the label of
y either: its L child would agree with the H child of a at distance ≥2k.
There would be (m−1)+3=q+1 distinct parent labels. This proves the claim.

Reflect around the midpoint, swapping L and H: no child y≥N+k may have
the report of N either. But the following two lists already give q
child points with pairwise separation at least 2k:

    2ik     and     2N−2ik,     0 ≤ i ≤ h .

Each lies at least k from N because mk<N. By the claim and reflection,
N must have an additional report. This contradicts the capacity q.
So r≥1/(2m), as desired. This lower bound needs only the midpoint tie
at the specified pair of endpoint histories on each test grid. Neither
a monotone partition nor a stationary controller was assumed.

## 4. Why the two-label case really is different

For q=2 one has m=1, so the three-label step in §3 is unavailable.
With a public clock and same-time ties, suppose r<1/3. Pick a grid
with 2rN<k and 3k≤2N. Parents 0,N require distinct labels. Parent N−k
must use 0's label, and k must use N's label. Thus child 2N−k (via H)
and child k (via L) both have the midpoint report. By 3k≤2N this report
differs from both endpoint reports, which are distinct. Impossible.

The matching controller uses a low/high boundary 1/3 at even time,
2/3 at odd time. Low means strictly below. Start high. A,B reset low,
high respectively. At even time L always sends low, H keeps the label;
at odd time H always sends high, L keeps the label. Fixed reports 1/3
and 2/3 in posterior units suffice. Only the update needs parity; a
fixed decoder **alone** does not imply the larger lower bound.

Under a global tie, or with stationary transition and decoder plus the
same-time tie, assume r<1/2. At each positive time, posterior 0 has a
low report ≤r and 1 a high report ≥1−r, exhausting the two labels. The
common report of their H and L children respectively must be constant
across times. For a global tie this is immediate. For stationarity, the
fixed decoder makes the two endpoint labels time-independent, and the
transitions are fixed. If the common report is low, repeated H from 0
stays low although x tends to 1. Otherwise repeated L from 1 stays high
although x tends to 0. This forces r≥1/2; the constant midpoint suffices.

## 5. How far apart must equal-posterior reports be?

**Post-registration written corollary, not an additional Lean claim.**
For even q≥4 let a free online controller have probability error
e<1/[8(q−1)]. Put r=4e. At each sufficiently fine grid the endpoint
histories in §3 must give **different** midpoint reports, hence distinct
labels. Let d_N denote their probability-report difference in absolute
value. Then

    1/4 − 2(q−1)e − (q−1)/(8N) ≤ d_N ≤ 2e .

Indeed the child grid has spacing 1/(2N). The q possible posterior-unit
reports, each enlarged to radius r+1/(4N), cover [0,1]. The two midpoint
reports already have overlapping intervals, since both are accurate
for 1/2. Their union length is 2(r+1/(4N))+4d_N. The remaining q−2
intervals have total length at most 2(q−2)(r+1/(4N)). The bound follows.
At e=1/(8q) this squeezes d_N to 1/(4q) as N grows. The stationary free
rule attains that gap exactly. This is a necessary consequence of
optimal finite memory, not a difference between the underlying posteriors.

## 6. The two sources and the scope of the law

Rows of a joint matrix index the current hidden bit and columns the next
bit. Each matrix gives joint transition-and-symbol probabilities. With
initial hidden probability 1/2, P4 has matrices scaled by 8:

    A = [1 0; 3 0]    B = [0 3; 0 1]    L = [2 0; 1 1]    H = [1 1; 0 2].

P4+ instead has the following matrices scaled by 192:

    A = [14  2;70 10]  B = [10 70;2 14]   L = [45 3;21 27]   H = [27 21;3 45].

The normalized sums have both rows (1/2,1/2); every P4+ joint entry
is at least 1/96. Direct multiplication gives the first table for P4.
For P4+ the physical posterior z=1/8+3x/4 gives the same symbol law
and has updates 1/8,7/8,1/16+z/2,7/16+z/2. Its initial value is also
1/2. Thus the transform commutes with every update, and its injectivity
preserves all ties. The matrices are particular passive examples, not
a universal law for all binary filters, all noisy dynamics or active
sensing. Strict positivity here does not rule out rank-one reset matrices.

[Verification scope](CHECKS.md) · [Preregistration](PREREG.md) ·
[Exact finite audit](exact.json)
