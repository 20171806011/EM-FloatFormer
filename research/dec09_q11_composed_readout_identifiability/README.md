# Q11/Q10: three lawful phase settings rule out a one-bit reader

**Result.** A frozen host can pass every tested word on a matched *pair* of old
buffers using just one shared bit and arbitrary instruction lookups. On a
certified constant-status phase stratum, three valid buffers and **five**
typed evaluations across two newly composed commands suffice, and are
minimal, to refute *every* such one-bit reader. Use a different threshold
between each consecutive phase; do not splice a phase into a packet or
award a point for an invalid/missing answer. More generally, the certified
threshold menu determines the strongest possible refutation and permits an
exact minimum-cost panel at the minimum number of acquired buffers.
This is a design result and a synthetic mathematical replay, not a new
Stage 10 score or authorization to change its interface.

## 1. Lawful composed commands and the named alternatives

Use one fixed civilian coherent two-arm setup. Keep the unrotated stable
reference, carrier, amplitude, receiver path and recording procedure fixed.
A physical setting changes the relative phase of the signal arm *before*
one complete old buffer is produced. For the model, both arms can have
unit amplitude and the calibrated relative phasor is

$$
 z(p)=\frac{1-p^2+2ip}{1+p^2},\qquad -1/2\le p\le1/2.
$$

Here $p$ is a dimensionless half-angle parameter, not radians, time, or
packet index. Both arms must refer to the same calibrated epoch and plane.
Positive amplitude normalizations or nonzero equal gains do not change
the ideal sign. The model assumes that saved data expose the calibrated
relative coordinate to a prelocked direct decoder; it does not assert
that the current native buffer does. A known branch of phase and real
amplitude lower bound are required if calibrating this coordinate from I/Q.

Each late composed instruction $w$ picks a calibrated rotation
$\overline{z(t_w)}$, then asks which of two balanced ports with references
$+i$ and $-i$ has more power. All references used by the requested
operations are calibrated, mathematical combiner coefficients; they
neither reveal $p$ nor acquire a new old-signal sample. Both ports use the
**same** frozen old phasor. For $s=z(p)\overline{z(t_w)}$ their normalized
power difference is

$$
 \Delta(p,t_w)=\frac{|s+i|^2-|s-i|^2}{4}
 =\Im(s)=\frac{2(p-t_w)(1+pt_w)}{(1+p^2)(1+t_w^2)}.
$$

For both parameters in this range the sign is exactly the sign of
$p-t_w$ and $|\Delta|\ge (24/25)|p-t_w|$. Both standalone arm powers
remain one. A word supplies the rotation coefficient and the operation,
not the answer, intermediate output, physical setting ID, correct-turn
flag or phase truth. With nonnegative, separately certified error bounds
$\eta_p,\eta_t$ on the coordinate/setting and additional absolute error
$\nu$ on the **normalized power difference** beyond those parameter
errors, a sufficient exclusion band is
$|p-t_w|\le \eta_p+\eta_t+(25/24)\nu$, provided perturbed parameters
are certified inside the same range. Bound errors on both raw ports
first if those are what the instrument supplies; the guard is not a
per-port tolerance. Adapt as needed to produce a **predeclared**
safe left prefix and right suffix. The physical claim below is conditional
on these entire claimed prefixes/suffixes actually being eligible, rather
than on optimistic nominal values.

For one stratum, the target foil is $y(x,w)=g(w,r(x))$, where $x$ is the
frozen input, the summary $r$ is the **same for all late words** and takes
fewer than $m$ values, and $g$ is entirely arbitrary, including a different
table per literal instruction template. This includes a template alone,
all constant matched status metadata, a fixed binary phase decision with
per-word reversal, and any other encoding into one shared bit when $m=3$.
A named wrong-field shortcut with at most $m-1$ distinct tuples within
this stratum is covered as well (check the **joint** tuple). A visible
capture ID, chronological order, request history, wrong field with more
distinct values, or an unlimited prompt+capture keyed memory is not
excluded. Reset the deterministic reader to the same context for each
invocation and use the same literal word on each assigned buffer with
no cross-call feedback. Pairing via private bookkeeping gives the reader
no extra row identifiers. A stochastic reader or a finite panel public
enough to be memorized requires a different prospective statistical
protocol. Even a perfect result is a behavioral exclusion, not evidence
of internal arithmetic steps, named heads or attention; a direct affine
quadrature computation can implement this word correctly.

## 2. What the physical menu can establish

Rows are independently valid old-buffer variants ordered by $p$, while
the actual producer must naturally give exactly the same full nonphysical
status and other nuisances meant to be held fixed across them. A varying
wrong-field tuple may still be excluded if its number of distinct values
fits the stated foil. No byte rewriting, fake
mask or cross-parent raw-field swap is needed. The relevant physical
variants are made by changing only the source setting under the shared
calibrated path; the same raw bytes and frozen cache are reused for
**all word calls within each row**, not borrowed from another row. This
counts distinct frozen inputs, not a claim of statistically independent
sessions.

For **any scored panel**, draw an edge between two rows iff a common
word has a certified binary output on both and the outputs differ. A
$K$-valued shared-feature foil fits exactly iff this graph is $K$-colorable.
Necessity: identical feature values cannot give different outputs for
one word. Sufficiency: for every word/color, all scored members that
request that word agree; assign that answer, extend free slots arbitrarily.
Each invocation supplies a typed bit, not just a pooled correct-count or
a difference. For the physically interpretable panel use only outputs
matching independently guarded truth and report a mismatch or invalid
output separately. The coloring principle covers arbitrary observed
partial binary tables too, but an inconsistent/wrong table is not a
physical capability certificate.

For the **full eligible menu**, suppose each word has a certified
0-prefix $p<\ell_w$ and 1-suffix $p>h_w$, $\ell_w\le h_w$, on the fixed
ordered set of rows. Words with empty one side add no conflict. Same-status
unavailability of some entire rows can be handled by deleting them
first. All retained rows inside a declared prefix/suffix remain
available to that word. Then the directed conflict $x\prec y$ is
$\exists w:p_x<\ell_w\le h_w<p_y$. It persists when either endpoint
moves outward and is transitive: if $x\prec y\prec z$, the witness for
$x\prec y$ also witnesses $x\prec z$. Thus the exact maximum enforceable
feature count equals the length $H$ of the longest such chain.
The chain gives a clique even before any particular schedule is chosen;
color each row by the length of a longest chain ending there to give
a fitting $H$-value foil on *all* available answers. Compute the lengths
and witnesses by forward dynamic programming. In particular, if only
two phase settings survive in the full status stratum, changing the
prompt arbitrarily often will not exclude an arbitrary shared bit.

**Do not infer transitivity from a partial score table or arbitrary
receipt holes.** With rows $1<2<3$, only score the endpoints of
$1\!-\!2$ at the left threshold and of $2\!-\!3$ at the right;
the directed path has length three, but the conflict graph is bipartite:
rows 1 and 3 can share one bit value. It is fully possible to get this
partial table with correct answers to two legitimate words. Under other
holes use the exact coloring criterion on the *actually* eligible
cells, or on the scored cells if assessing an existing run. Do not fill
holes with hypothetical fits or count a guard rejection as a bit.

## 3. Exact evaluation budget at the minimum capture count

The target is to refute all summaries with fewer than $m$ states using
**exactly $m$** independently eligible old-buffer variants. Fewer rows
cannot suffice, by assigning a separate feature to each. If $m\le H$,
take $m$ rows in a chain and choose a witnessing threshold for each
adjacent pair. Because these thresholds cut distinct gaps, no one word
can witness two adjacent pairs. Thus at least $m-1$ distinct words
are necessary among monotone threshold commands. Moreover the exact
minimum number of *scored row/word invocations* is

$$
 mk+2(m-2^k),\qquad k=\lfloor\log_2 m\rfloor.
$$

For the lower bound, the scored graph on these $m$ rows has chromatic
number $m$ only if every pair is separated: otherwise merge one
nonadjacent pair. Each row with $d_i$ scored bits then describes a
different, **disjoint** cylinder of complete word-answer strings
under the uniform counting measure. Hence $\sum_i2^{-d_i}\le1$.
For integer $d_i$, $2^{k-d_i}\ge1-(d_i-k)/2$ (equality at $k,k+1$;
to the left use $2^j\ge1+j/2$ for $j\ge0$; to the right the linear
bound is nonpositive). Summing gives the stated bound. This is the
classical [Hansel/Bollobás–Scott weak separation
bound](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=2),
not a new combinatorial formula. It bounds each successful deterministic
panel at this capture count, including a transcript of a stopping
schedule; choosing an arbitrary larger number of recordings and
optimizing only invocations is **not** the claimed cost theorem.

For attainability with the **physical** menu, build an ordered binary
tree with $m$ leaves: start with depth $k$ and split $m-2^k$ of its
leaves once. Each internal node partitions a contiguous sublist of the
selected rows. Run its prechosen, physically eligible gap word on
every row in that sublist. Its safe prefix and suffix extend to all
the descendants on the correct sides, even when some other off-node
words would not have certified truth. Every pair is separated by its
lowest common ancestor. Leaf depths total the lower bound and there
are exactly $m-1$ internal nodes/words; every evaluation can be
scheduled and blinded **before** the host emits anything. This exact
attainment under a physical ordered menu, not the unconstrained
weak-separation bound, is the audit design contribution.

## 4. Smallest actual design to request, if the interface qualifies

Nominal $p=-1/2,0,+1/2$, thresholds $t_L=-1/4$, $t_R=+1/4$.
An illustrative guard $1/16$ leaves all six cells eligible. Use only
these five assigned evaluations:

| Old physical setting (referee only) | Word L | Word R |
|---|---:|---:|
| $-1/2$ | 0 | not requested |
| $0$ | 1 | 0 |
| $+1/2$ | 1 | 1 |

Both held words use the same physical operating instructions with their
own known settings, and Word L is identical on all three rows. An
alternative threshold tree omits the opposite corner, with the same
cost. A two-row, one-word test suffices to reject pure constant status
or pure template on that word, but every two-row table fits a full
one-bit-plus-template foil. The three-row design does not need an
impossible coordinate/status swap. In the nominal setup the six scores
in row-major order are $-36/85,-84/85,+8/17,-8/17,+84/85,+36/85$.
A matched phase-change receipt, not the nominal program, must confirm
the guard in any real run.

**Physical qualification gate.** Pre-register eligible words, complete
nonphysical fields and measured invariants, the blinded per-row
source-to-frozen-field binding, a calibrated independent phase-referee
receipt, and a cache-only direct decoder for the same lawful fields.
Independently prove status/foil equality, acquire each valid old variant
once before its words, and price reference witnessing separately from
the zero additional receiver reads by the host after freeze. Lock the
actual test outputs to their run contexts so case IDs, textual renderings,
file names or memory of preceding test rows do not supply a shortcut.
If the direct decoder cannot reproduce an independently qualified signed
contrast from the unchanged packet, distinguish equal-input encoding
ambiguity from a missing typed field or unresolved mapping. If it can,
host errors on those same qualified cells are a readout shortfall, not
proof of insufficient information. If all five typed answers agree,
only the stated foil is rejected. With invalid/missing receipts or fewer
certified rows, state what remains unruled out.

Relation to public baseline: [Q11 lawful status swap audit
7c72fca](https://github.com/20171806011/EM-FloatFormer/commit/7c72fcacf6186471a351aa5b31ac720dbd3fc8ce)
tests difference-only cycles for named projections or XOR separation.
Here the foil is an arbitrary shared finite alphabet with *word-specific*
lookup; the three-row sparse panel is not a rectangle or an XOR test.
[The four-shot Stage 10 preregistration b6cbbe1](https://github.com/20171806011/EM-FloatFormer/commit/b6cbbe1)
isolates coherent oracle and indexed evidence mismatch; it explicitly
allows a signed-comparison template shortcut because its two originals
do not change the signed truth. This proposal instead varies phase enough
to force three response classes under **held words**, not a window edit or
membership claim. [The producer receipt gate 649cd208](https://github.com/20171806011/EM-FloatFormer/commit/649cd208048f3c1b545c59f158dd1906ff796dc9)
still lacks a qualified measured binding for that role; no native
GATE1 change, qualification, field insertion or real host result is made.

## Reproduce and scope

Run:

```sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ComposedReadout.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Python uses exact rational phasors, checks 1,099 finite guard menus against
independent coloring, enumerates all score subsets for two through five
rows, and checks 96 schedule sizes. Lean 4.19.0 kernel-checks 11
statements: ordered persistence/transitivity over integer cut coordinates,
shared-feature and cylinder conflict implications, hybrid algebra, and
the exact five-cell certificate including exhaustive impossibility of
four on the six fixture cells. The all-real safe-prefix model, finite
coloring reduction in both directions, general cost sum/referee margin,
and physical protocol assumptions are written proof/design, not an
end-to-end Lean development. No RF capture, production/native mutation,
sealed data, host inference or external action.
