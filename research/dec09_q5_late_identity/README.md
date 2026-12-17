# Q5: two weak events, one genuinely later recurrence, and what must survive

**Result.** A detector that retains only the two event times can fail to
associate a later recurrence even when the two weak events were detected
perfectly and the recurrence tag is measured exactly. But if an
independent protocol guarantees that one of those two events recurs,
there is no need to store both old tags. With $n$ possible carrier bins
and an exact later tag, the optimal old cache is only
$\log_2\log_2 n+O(1)$ bits. Allow the late tag to drift or be reported
within $r$ bins, and the rate changes: set $d=2r+1$. For
$d<n\le 2d$ the exact cache alphabet has size $2(n-d)$; for $n\ge 2d$
the cache is $\log_2[d+\log_2(1+n/d)]+O(1)$ bits, with absolute
constants. The lower bound is a forced-switch geometry, not a request
to retrieve an arbitrary old address. These are finite exact-model
results, not a receiver or noise-estimation experiment.

## 1. A calibrated weak-event contract

Consider two low-power pilot bursts in an old narrowband civilian
record, at independently localized, distinct chronological windows
$W_1,W_2$. In a controlled example the timing marker is an orthogonal
pilot component, equal across the two bursts and independent of their
carrier tags. The other component is a calibrated narrow-band tone,
chosen at nominal frequencies $f_0+x\Delta_f$,
$x\in\{0,\ldots,n-1\}$, where $\Delta_f>0$ is a known bin spacing
in Hz. A referenced window long enough to separate these carrier
settings can qualify the ideal **old** tag interface separately from
the timing detector. The model gives exact old tag words $(x_1,x_2)$
in chronological order and allows both temporal assignments of every
pair satisfying $|x_1-x_2|\ge d$. No tag directly encodes a window ID.
The tag is stable up to the stated uncertainty, discriminative in this
two-source fixture, and independently bound to its old physical window.
Absent bursts, unknown old tags and arbitrary multi-source frequency
reuse are not in the zero-error bound.

At the end of the old record, freeze one finite cache label; no old raw
rewind, source-specific payload lookup or post-seal old re-encoding
is available. After an arbitrary idle gap, a controller in the stated
fixture independently selects one of the two physical sources to
emit again and binds the acquisition to the new epoch. The reader
learns the membership guarantee but neither the controller's choice
nor a separately identifying source ID. It receives exactly one **new**
calibrated late tag report $y\in\mathbb Z$, with
$y\in B(x_j)=[x_j-r,x_j+r]\cap\mathbb Z$ when the source with old tag
$x_j$ recurs. Every integer in the band is allowed in the worst case;
there is no clipping at the edge carriers. Here $r$ is an integer
error radius in *reported bins*, already including true frequency
drift/estimation/clock uncertainty allowed by this model. A genuine new read
need not have statistically independent noise; this is an adversarial
set, not an IID claim. The authoritative marker receipt establishes
lineage and acquisition timing independently of the decoder. A bounded
fresh tag report **does not itself establish** membership or physical
stability. The decoder returns the original window of the recurrence,
not the frequency or its numerical recurrence score. A replay of the old
signals, even if lossless and perfectly archived, does not observe which
source emits now. Any extra new reference is a separately metered arm.

The standalone detection comparison means **no additional tag bits**
once the two independently established occurrence/time answers are
already supplied or stored. It never means that a weak-event detector
is free, has zero memory, or works at arbitrary noise/false-alert rates.
Keep detection power, false alerts and onset latency the same in both
arms, score association conditional on a qualifying pair, and count the
stored timing bits separately if times are not supplied publicly.
For ambiguous or unqualified cases use an explicit abstention branch
and do not count it as the exact-association guarantee.

The bound below counts fixed-width **sealed** tag cache: a label
identifies one fixed binary decision function on possible later
reports, mapping them to first/second window (0/1). A public, instance-
independent decoder table can be compiled; no table modification or
case-specific parameters are free. This is deterministic worst-state
correctness, equivalently zero-error randomness on this finite domain
by fixing all input-independent random tapes simultaneously. It is not
a positive-error/hash-collision bound or a compute/energy theorem.
The receiver can always detect the same two times while swapping which
tag was in which old window. A common later report then gives opposite
answers in the swapped worlds. Conversely if two old tags are allowed
at distance at most $2r$, their recurrence bands share an integer and
even the complete ordered old tag pair cannot guarantee association.
This last obstruction is measurement ambiguity within a single old
world, not cache ambiguity across worlds.

## 2. Noiseless benchmark: known antichain, new measurement consequence

With $r=0$, each possible tag $x$ has a column signature
$S_x=\{c:\text{decoder }c\text{ returns 1 on }x\}$. A label for ordered
old pair $(a,b)$ must answer 0 on $a$, 1 on $b$. Because both chronological
assignments are legal, the signatures $S_a,S_b$ must be incomparable.
Conversely incomparable signatures supply a separator in either direction.
By the classical [Sperner theorem as stated in the primary separating-
systems analysis](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=2),
the exact optimal alphabet is

$$
 A(n)=\min\{C:\binom{C}{\lfloor C/2\rfloor}\ge n\}.
$$

Use different equal-weight signatures for the tags and store one index
of a separating decoder, not either tag. The scale follows already
from $\log_2 n\le A(n)\le 2\lceil\log_2 n\rceil$: an explicit upper
code uses a binary label and its complement. This classical noiseless
separation fact is not claimed as new.

**The certified recurrence promise matters.** If the task also accepts
any unused tag at the new epoch and requires the decoder to answer
“neither” in that case, the full ternary output maps of all $n(n-1)$
ordered old pairs differ, hence require that many cache labels, even
with a noiseless late report. Full old storage attains it. For example
$n=6$ requires 4 labels (2 bits) with certified membership but 30
labels (5 bits) in that enlarged tagged task. Authentication against
an unrelated emitter that perfectly shares a tag is harder still:
the three-way task with a same-tag impostor cannot be solved by the
tag alone. The proof does not require or confer that stronger capability.

## 3. Drift forces more saved separator labels

Every label is a binary function $g$ of the later report $y$;
to serve $(a,b)$ it must be **constant 0 on the entire band** $B(a)$
and **constant 1 on the entire band** $B(b)$. Half-supported answers or
interpolation at a band center are not sufficient.

**Lower bound.** At every valid pair $i,i+d$ of nearest separated
centers, their d-bin bands touch across the boundary $b=i+r$ between
reports $b$ and $b+1$. A valid classifier switches there and is
constant on both d-bin sides $[b-d+1,b]$ and $[b+1,b+d]$. Both
orientations must be served because chronological order is arbitrary.
A classifier cannot supply both orientations at one boundary. It also
cannot supply switches at $b<c$ with $c-b<d$: both $b$ and $b+1$ would
be inside the left constant side of the switch at $c$. The $n-d$
available adjacent-pair boundaries are consecutive, so $C\ge
2\min(d,n-d)$. Another lower bound is $C\ge A(\lceil n/d\rceil)$,
obtained by selecting tags $0,d,2d,\ldots<n$ and requiring correctness
just at their exact *center* reports. This pairwise case concerns
chronological order of **two events**, not the existence of a simultaneous
many-source acquisition.

**Exact small-band regime.** Use a threshold and its complement at
every $i+r$, $0\le i<n-d$. For any admissible pair choose its lower
center $i$ and the corresponding orientation. The classifier is constant
with the appropriate opposite values on both bands. Thus for $d<n\le2d$
the exact sealed tag-cache alphabet is $2(n-d)$. At $n=d+1$ it is
two labels; at $n=2d$ it is $2d$ labels. At $n\le d$ there is **no**
valid two-tag episode; do not interpret the formula as saving a cache
when the assumed support is empty. For $r=1,n=6$ the same detection
and timing transcript has six mutually incompatible nearest-separation
ordered pairs: the three choices $(0,3),(1,4),(2,5)$ and their reversals.
This requires three bits; removing
the tag report error gives only four labels for the full pair menu
(two bits).

**Large-band attaining order.** Let $L=3d$. Cover all center gaps
between $d$ and $L$ by $2L$ periodic classifiers,
$$
 g_b(y)=1[((y-(b+1))\bmod 2L)<L],\qquad b\bmod 2L .
$$
For the lower center $i$ take $b=i+r$. Its report band sits in the
last d bins of the 0 run, and the higher center's band lies in the
next L bins taking value 1. Moving the phase of this square wave by
L gives the opposite order. For center gaps at least L, use length-L
block partitions with offsets $0,d,2d$. Across these partitions all
block boundaries occur d bins apart. A d-bin report band can straddle
a boundary of at most one partition, so some partition contains both
bands intact. Their centers, separated by at least L, must fall in
different blocks. Assign the intersecting blocks in that partition
equal-weight signatures as in the noiseless case. A separating
classifier is constant on each chosen whole block and hence all of
both report bands. The union of these public classifiers has at most
$6d+3A(2+\lceil(n+d-1)/(3d)\rceil)$ labels, since the report domain
has $n+d-1$ consecutive integers. Together with the two lower bounds,
this gives the stated cache bit rate for $n\ge2d$. It does not claim
the exact alphabet in the entire large-band regime. If the admitted
center menu excludes most near-separation pairs, the local-switch
lower bound no longer follows; quantify the actual legal menu.

## 4. Separate work-memory check for already decoded, exact old tags

The sealing upper bounds may compute a label from both exact old words
and do not assert that the first word needed no live state. In a
deterministic two-item transducer with input tags delivered as atomic
words, suppose $P$ different prefix states are allowed after the first
tag and $C$ sealed labels at the end. In the **noiseless** all-distinct
menu, $PC\ge n$. Indeed, take a prefix group $G$ of first tags.
For each possible second tag $z\in G$, the same continuation must
encode a decoder that returns “second” on $z$ and “first” on every
other tag in $G$. These chosen final labels must be distinct for
distinct $z$; the singleton case requires only $C\ge1$.
Conversely partition the tag set into consecutive groups of at most s.
Store the first group, using $\lceil n/s\rceil$ prefix states.
A second tag in the same group selects one of s residue-equality
classifiers, which is 1 on precisely its index within that group
(the same residue rule can be defined on all groups).
Different groups select one of $A(\lceil n/s\rceil)$
group-separating classifiers. With $s$ of order $\log n$, this gives
$C=O(\log n)$ and $P=O(n/\log n)$, matching the lower order when
$C=O(\log n)$. For small final cache the prefix still needs
$\log_2 n-\log_2\log_2 n-O(1)$ bits. This is about **prefix
labels**, not arbitrary transient logic/registers or RF front-end
storage, and supplies no analogous peak bound for noisy tags.

## 5. Evaluation consequence, limits and reproduction

Keep old burst timing and standalone detection fixed. Randomize
chronological tag order and genuinely acquire the held recurrence after
sealing; do not give the reader a late label from the controller.
Separately vary the carrier-bin collision guard and the calibrated late
read error. Score association, ambiguous receipts, and legitimate
“neither” versus exclusion by the fixture as separate regimes. Record
membership receipt, sample-clock/time/Hz calibration, front-end work memory,
sealed tag bits, and the real later acquisition. A high detection
score or replayed same-age identity test cannot establish any of this.

The pinned [unaligned burst/support relation](https://github.com/20171806011/EM-FloatFormer/commit/13d2e7d3bb643b9a537096fde36a2eb0a72c4543)
and [unknown-duration deadline](https://github.com/20171806011/EM-FloatFormer/commit/761fea5d0cfc6a5a01951d8f8f361d9cdbd30224)
price the strength, localization and delay needed for an old **range
mean**. Here both old times and their occurrence are fixed and only
the fresh outcome changes which physical event is relevant. In the
[Nov 29 address study](https://github.com/20171806011/EM-FloatFormer/commit/7d32de30163de3832a08eee85a1519e5cda7b8a6)
a cue helps access an old payload that still exists; neither old
payload nor a target address is issued by the later acquisition here.
[Q17 crossed relative-gauge identity](https://github.com/20171806011/EM-FloatFormer/commit/308d16194aba952cfa3a053667849d95d317f4a7)
leaves a matched all-source permutation potentially unidentifiable
until references are aligned. Here the tags are already calibrated,
there are two chosen old bursts and only **one** genuinely returning
source, and storage of a suitable classifier can suffice.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true LateIdentity.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks 12 statements, covering interval
overlap/separation, forced constant-band switches and their
incompatibility at neighboring boundaries or opposite orientations,
periodic near-pair ranges, the far partition's local inequalities,
and the incompatible decoder-label implications. The finite label
counting, antichain theorem, multi-offset construction assembly and
prefix tradeoff are written proofs. Python enumerates true decoder
tables and solves exact cover on 14 small cases, checks the
near/far constructions and noiseless prefix code, and checks actual
shared reports in overlapping bands. No real recording, model,
native edit or receiver deployment is claimed.
