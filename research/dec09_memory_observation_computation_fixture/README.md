# One coherent target with three separately necessary resources

**Result.** One late coherent power contrast has a sharp cache/read/decoder
frontier, even allowing an arbitrary old codec and optimally chosen
linear acquisition axes. At absolute tolerance $1/8$, the same
source family closes three separate failure arms by keeping one more
old bit, taking one more genuinely fresh scalar, or permitting a
quadratic readout. Neither of the other two changes can close the
respective deficient arm in the specified interface. This is an exact
controlled/synthetic design, not a native Stage 10 result.

## 1. One parent contract and one task family

An old coherent record has $n\ge1$ indexed BPSK reference apertures
with independently variable signs $s_j\in\{-1,1\}$. They can be
calibrated pulse or pilot phases relative to a qualified common
reference plane. The encoder receives the **same complete old
record** in all arms and seals at most $b$ fixed-width bits before
knowing the asked aperture $j$. Any deterministic encoder is allowed;
no old waveform access, timing-to-state label, or input-dependent
out-of-band record survives. Exact guarantees are worst state;
no claim is made for a different randomized average-risk contract.

The later same-parent but newly acquired coherent state has two
signed, real normalized mode amplitudes $y=(y_1,y_2)$ anywhere in
the closed unit disk. The old signs and *future* amplitudes are
unrestricted Cartesian products: the old encoder neither sees nor
predicts a fixed live state. For example, two independently
programmable co-referenced amplitude paths supply the new
components and the old archived reference signs determine a
separately declared combiner convention. The live modes must be
stable across the paid acquisitions within this one epoch. This
does not assume that unrelated raw captures are interchangeable.

After freeze the question selects $j$ and asks for the **same type**
of physical contrast:
$$
 T_j=\frac{P_+-P_-}{2}=s_j y_1y_2,\qquad
 P_\pm=\left|\frac{y_1\pm s_j y_2}{\sqrt2}\right|^2 .
$$
Thus the old sign fixes which later coherent port improves, and
neither measured live intensity nor the old sign alone is the
answer. A separately guarded referee can score it on the same
source in a bench design. The referee's actual sign setting,
hybrid powers, two-component input and parent/epoch receipts are
not supplied as candidate features. The candidate's sensor menu
contains only single signed **linear** projections $a^\top y$
with $\|a\|_2=1$, not a power or a precomputed hybrid contrast.
Independent receipts for phase/sign, normalization, source-to-old
cache, shared fresh epoch, and external truth would be required.

Choose up to $q$ directions after seeing the cache and aperture
index, **before seeing any live report**. This is a preselected
frame conditional on the cache and question, not adaptive switching,
an action ID encoding a function of the observed signal, or a
hidden nonlinear front end. Each scalar is a separate counted
measurement; acquiring a real two-output record at once can count
as two simultaneous scalar reports under a qualified protocol.
The decoder may select a separate real polynomial of total degree
at most $d$ in the raw measurements for **each** cache label and
query. Coefficient/decoder-table selection from old data is
explicitly free in this math model, but selecting a different
function or features based on fresh observations is not absorbed
for free into “affine.” No measured timing, memory bandwidth,
joules, or computational work of the encoder is inferred.

## 2. Exact worst-state absolute error without read noise

| Allowed resources | Sharp minimax error |
|---|---:|
| $b<n$, or $q=0$, or $d\le1$ | $1/2$ |
| $b\ge n,\ q=1,\ d\ge2$ | $1/4$ |
| $b\ge n,\ q\ge2,\ d\ge2$ | $0$ |

**Old retention.** If $b<n$, two possible old sign vectors alias
in one cache label and differ at some queried $j$. Fix one
live unit state $(1,1)/\sqrt2$ in both worlds, so the entire legally
observable conversation is identical (including any permitted
cache-dependent directions). The true contrast is $+1/2$ versus
$-1/2$. No more measurement of *that future state* or arbitrary
computation repairs this absence of old information. For $q=0$,
fix any old record and pick the two opposing product extremizers
instead. A constant zero output matches the $1/2$ upper bound in
either case.

**One fresh scalar.** Fix an old record and question. Given any
unit direction $a$, let $e_\pm=(1,\pm1)/\sqrt2$. Because these
directions are orthonormal, at least one has $|t|=|a^\top e_\pm|
\le1/\sqrt2$. Some coordinate $i$ has $|a_i|\ge1/\sqrt2$.
The signal $(t/a_i)e_i$ lies in the disk and gives the very same
signed linear report $t$, but its product is zero instead of
$\pm1/2$. No decoder, even of arbitrary degree, can give both
answers inside one absolute-error interval of radius below $1/4$.
This is not a bound for a chosen coordinate alone: it holds even
for the optimally oriented signed linear scalar.

For attainment read $z=(y_1+y_2)/\sqrt2$. The actual product
ranges over $[(2z^2-1)/2,z^2/2]$, because the other rotated
coordinate has square between 0 and $1-z^2$. Decode with the
midpoint $s_j(3z^2-1)/4$ using the retained sign. Its worst
error is exactly $1/4$.

**Computation even with complete evidence.** Fix the old record
and question; a degree-one function of any number of preselected
signed linear reports is affine in $y$. Let its constant term
be $c$. For each pair $e_\pm,-e_\pm$ its two outputs average to
$c$, while the true contrast is even and has respective values
$\pm s_j/2$. Thus the worst error is at least
$\max(|c-1/2|,|c+1/2|)\ge1/2$. Extra old information or further
linear readings from the same frame cannot change this in the
declared readout class. Zero again attains the bound. The
computation-positive arm takes $y_1,y_2$ by two orthogonal
linear reads and the per-cache quadratic $s_j y_1y_2$; the
reader's raw visibility is unchanged from the two-read affine
arm. This establishes expressibility only for the class, not
that a particular failing host attempted this optimum.

For an explicit nonzero-error qualification, let each of the two
signed coordinate reads have closed additive error at most
$\eta=1/16$, with no probabilistic independence premise.
The product estimate's error is at most
$\eta(|y_1|+|y_2|)+\eta^2\le\sqrt2\eta+\eta^2<1/8$.
Zero-error observations are allowed in this bounded model, so
all three deficient lower bounds still apply. This is not an
exact minimax formula at arbitrary $\eta$.

## 3. Exact three-arm diagnostic and one important falsifier

With success defined prospectively as uniform error $\le1/8$:

| Failure arm | Hold fixed | Single change that repairs it |
|---|---|---|
| Old signs incompletely retained | two qualified live coordinate reports; quadratic computation | $b=n-1$ to $n$ bits, with a sufficient encoder |
| New amplitudes only singly probed | all $n$ old signs retained; quadratic computation | one to two independent linear scalar coordinates of the same new epoch |
| Supplied coordinates not composable | all $n$ signs retained; both live reports identical to the successful arm | degree-one to degree-two computation |

Use the three types of exact witnesses above: matched cache
collision with the same actual fresh field, matched projection
collision with the same frozen cache, and the four antipodal
readout witnesses with identical interface definitions. Do not
use the geometric recipe counts as IID measured episodes or
aggregate model accuracy. Apply a typed positive format control
before attributing a real reader failure to arithmetic.

**Falsifier before asking for a second read.** If the live
power $\|y\|^2=1$ is *independently guaranteed* each episode,
the very same diagonal signed report gives
$T_j=s_j(z^2-1/2)$ exactly with one quadratic readout. The
independent radial freedom, not merely two named modes, is why
one signed projection is insufficient on the disk. Directly
acquiring the hybrid-difference observable would also alter
the menu and can remove the quadratic requirement. An
independently measured power/reference, a permitted nonlinear
receiver feature, and signal-dependent switching each change
the acquisition or computation contract; none is free support
for the original conclusion. An unresolved question is how
to state comparable, measurable resource limits when a legal
adaptive sensor can itself carry out some of the desired
computation. This fixture does not characterize that regime or
prove a resource decomposition for arbitrary RF tasks.

## 4. What is new relative to the pinned evidence

The [prior two-window gate](https://github.com/20171806011/EM-FloatFormer/commit/92bff271125faaa7c60ed7745f2bf6a99bac3708)
tests separate old position, new reference sign and fixed-affine
failures on a digital packet with distinct task keys. The new
frontier is about **one coherent physical target family**,
an arbitrary old compressor, an optimized signed measurement
orientation and the exact benefit of a second scalar. It neither
replaces the previous chronological gate nor a real holdout.

| Audited previous result | What remains distinct here |
|---|---|
| [Q5 late identity](https://github.com/20171806011/EM-FloatFormer/commit/3a486fb8) | A new tag can select a cheap old separator with a membership receipt. Here all old signs are necessary even with complete new amplitudes. |
| [Q6 outage cache](https://github.com/20171806011/EM-FloatFormer/commit/194b400f) | A movable absolute read changes needed old bits on a ring; here the fresh modes do not determine any old sign. |
| [Q11 composed readout](https://github.com/20171806011/EM-FloatFormer/commit/fb609494) | A legal phase panel rejects a finite-feature shortcut on output behavior; here a known form of readout has an exact minimax floor, not an attribution to hidden circuitry. |
| [Q13 calibration linkage](https://github.com/20171806011/EM-FloatFormer/commit/e8dcdbd3) | An update can change a certificate without changing old physics. The new amplitude state here is an actual later acquisition, not conditioning on a known old gain. |
| [Q16 paired calibration](https://github.com/20171806011/EM-FloatFormer/commit/6642cf4) | Separately calibrated library composition can need a specific harmonic witness; this fixture has an explicitly qualified common reference and unknown live radius. |
| [Q18 probe before write](https://github.com/20171806011/EM-FloatFormer/commit/de6b3d33) | A task-adequate probe may suffice without latent receiver identification. This task similarly optimizes answer error, but makes no write-safety claim. |
| [A2 cache/degree](https://github.com/20171806011/EM-FloatFormer/commit/e25b65b0) and [cache/observation/computation](https://github.com/20171806011/EM-FloatFormer/commit/c1cac030e44977b923accfd86cb7fd83c2b573c2) | These handle noisy continuous cache cells and computational interfaces including a supplied-product affine floor. This proof is finite-old/continuous-live, exact minimax, with a fixed physical target and explicit unit linear-probe diameter. It does not change the A2 rate. |

Public refs checked: main at
[26174d0](https://github.com/20171806011/EM-FloatFormer/commit/26174d029899674a6e0844bcbc3f8ab0b060073e),
Stage 10 branch at
[b3ea9b3](https://github.com/20171806011/EM-FloatFormer/commit/b3ea9b339b8bec409ce2df2a331d0ccd2665075c),
[producer-receipt gate 649cd208](https://github.com/20171806011/EM-FloatFormer/commit/649cd208048f3c1b545c59f158dd1906ff796dc9)
and [four-shot plan b6cbbe1](https://github.com/20171806011/EM-FloatFormer/commit/b6cbbe15dbd3058213b9f9721f04075ab431b4eb).
The pinned
[34-byte grammar](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage10/qwen/blind_inputs/PROTOCOL_SPEC.md)
exposes diagonal operators, not this independently witnessed
live two-mode signed port contrast. The published
[host verdict](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage10/verdict/README.md)
still says GATE1_STOP. A legal adapter-free typed task,
source-to-field binding, actual phase-linked fresh reads and
independent truth are not supplied by the current package. Do not
modify the native packet or substitute a synthetic answer as its
missing field.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true CoherentFrontier.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks 11 integer/finite facts: normalized hybrid
algebra, extremizer and coordinate square comparisons, collision
and affine lower arithmetic, diagonal midpoint and fixed-power
identities, finite old-cache collisions and product error expansion.
Continuous unit-disk geometry, general label counting and the
composition of the minimax table are written proofs. Exact replay uses
rational disk/grid data and $\mathbb Q(\sqrt2)$ projection witnesses.
No real captures, sealed data, host inference, timing, native
modification or release qualification was performed.
