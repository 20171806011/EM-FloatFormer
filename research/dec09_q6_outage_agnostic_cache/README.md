# Q6/Q19: one movable absolute reference can replace many outage-agnostic cache bits

**Result.** In a calibrated ring of binary phase modes, exactly two
relative bridges may be unavailable later. Knowing the outage pair
before encoding costs two old bits. Learning it **only after encoding**
requires \(1+\lceil\log_2 n\rceil\) bits with the same \(n-2\) relative
reads. If one absolute bit can be read at a site chosen **after** the
outage is known, the exact old width is
\[
             \boxed{\max\{1,\lceil\log_2\ell\rceil\}},
\]
where \(\ell\) is the largest cyclic gap, counted in edges, between
installed absolute-readable sites. The cache need not keep a separate
global polarity bit and gap syndrome: the same bits can serve both.
A permanently fixed absolute site saves only one bit compared with no
absolute read. A single movable read with sites at every node cuts the
old width to just one bit.

## Freeze time, physical state, and read budget

There are \(n\ge3\) labeled, coherent civilian mode/window outputs
\(z_i=(-1)^{x_i}\), \(x_i\in\{0,1\}\), around a ring, in one known
absolute phase gauge. For an explicit synthetic source use \(z_i i^t\)
for sample indices \(t=0,1,2,3\) in each labeled aperture, with stable
carrier and matched calibrated I/Q origin. Every vector of signs is
allowed; this is not a smoothness prior. Before freeze the encoder
knows the whole sign vector. The late fixed query is the **complete
original signed vector** in that same gauge in every outage case, not
a changing query and not just the vector modulo a global sign. The
reader does not have free access to stored raw windows.

Each neighboring bridge \(i\) can later read one coherent binary phase
difference \(y_i=x_i\oplus x_{i+1}\) (indices modulo \(n\)); physically
this means a *single differential* sign report, not separate absolute
values from its two inputs. Exactly two bridges fail, identified in an
authenticated mask **before post-freeze acquisition**. The mask is
independent side information about the failures; no component polarity
is encoded in it. We compare an encoder that may already know this mask
to one using a fixed layout and encoder which will not know it until
after its cache label is sealed. The relative measurements have an
explicit budget of all \(n-2\) surviving bridge reads, counted in each
arm. A lower bound that gives their values together also applies to a
reader choosing, reordering, or stopping early among those same reads.

An optional authenticated, coherent **absolute** witness at a site
\(s\) reports \(x_s\), with at most **one** such bit read after freeze.
The installed candidate sites \(\mathcal A\) are a fixed, nonempty finite
subset of the nodes, known to both sides. Multiple sites are alternative
addresses for the one read, not free extra observations. If the witness
is fixed, the same address is chosen independently of data/cache and
of the future mask. In the movable case its address can be chosen from
\(\mathcal A\) after seeing the mask, without exposing an uncharged
pilot value. The construction below needs no dependence of the address
on the hidden state, even via the cached bits.

All reads are assumed **exact decoded signs**, bound to the same old
physical phase state (e.g. a stable controlled epoch with an independent
gauge-calibrated witness where stated). They are not a guarantee for
any receiver with LO resets, drift between acquisitions, unrelated new
signs, probe noise, or failure of the absolute routes. A genuine new
pair comparator or absolute sign acquisition is what the read counts
represent; copying an old decoded file does not add it. Methods are
evaluated in exact worst-case decoding, not rates over sampled outage
probabilities. Bit-width lower bounds cover arbitrary nonlinear encoders.

## Standard no-anchor baseline: classical erasure logic plus one gauge

Let \(r\) be any root node. The binary edge vector \(y\) is even
(\(\bigoplus_i y_i=0\)). Conversely every even \(y\) plus
\(a=x_r\) gives exactly one old sign vector, by integrating relative
bits around the ring. In any two-edge outage the ring splits into two
paths. The surviving relative bits leave one unknown polarity per path,
or equivalently exactly four old possibilities. An encoder told the
outage may keep one absolute sign per path (two bits, necessary by
those four equal reports).

Without the outage known at the encoder, choose distinct binary edge
tags of length \(p=\lceil\log_2 n\rceil\). Store the XOR-syndrome
\(\sum_i {\rm tag}_i\, y_i\) and the separate root sign \(a\); all sums
here are over binary vectors. If edges \(i,j\) fail, the even check and
known surviving relative readings leave two possible full edge vectors
differing by \(e_i+e_j\), where \(e_i\) is the unit edge vector. Their
syndromes differ because the tags are distinct, so the code recovers
the missing edge bits and then the old vector.

For the matching width lower bound, fix one edge \(i_0\), and consider
the \(n\) even vectors \(e_i+e_{i_0}\) for all \(i\), including zero.
For any \(i\ne j\), deleting \(i,j\) makes their observed bridges equal.
For each edge vector there are two old records, with opposite global
gauge, also indistinguishable from any relative reports. Thus the
\(2n\) old records are pairwise confusable (the masking pair can depend
on the two records) and require distinct cache labels. The fixed-width
answer is exactly \(1+\lceil\log_2 n\rceil\). This is explicitly the
[classical Hamming-style check construction](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x),
with an unobserved common polarity. It is not claimed as new erasure
coding. For the smallest ring \(n=3\), any two even edge vectors
differ in at most two positions, so all **eight** old records are
pairwise confusable, compared with a two-bit cache when the outage is
known at write time.

## One movable absolute read: sharp installed-site gap law

With fixed candidate sites \(\mathcal A\), the gaps are the edge arcs
from each site to the next cyclic site. With only one site the one gap
contains all \(n\) edges. Write \(\ell\) for the maximum gap length.
Two cut edges in the same gap isolate a path with no absolute site.
Cuts in different gaps put at least one installed site in **each**
surviving component: going between the two cut edges in either
cyclic direction encounters a site. These statements concern complete
site identities and the actual surviving topology.

**Lower bound.** In any gap of length \(\ell\), choose one of its edges
\(i_0\) and form the even edge patterns \(e_i+e_{i_0}\) for all \(i\)
in that gap. Pick the old sign configuration with polarity zero at one
installed root \(r\). Then the signs at **all installed sites are zero**:
the only possible flipped interval lies between two edges of the
site-free interior of the same gap. For two such histories, outage
\(\{i,j\}\) hides their relative difference, and every available
absolute read gives the same bit regardless of site choice. This gives
\(\ell\) distinct required labels, even for adaptive read procedures.
Also at least two labels are necessary: with zero cache bits a fixed
outage produces four admissible records with identical surviving
relative bits; one binary absolute report can separate at most two
given those data. Both lower bounds apply regardless of whether the
choice of probe uses previously read surviving bridge bits. The total
old width is at least \(\max(1,\lceil\log_2\ell\rceil)\).

**Upper bound.** Let \(p=\max(1,\lceil\log_2\ell\rceil)\).
Use distinct \(p\)-bit tags *within each gap*, reusable in other gaps.
Fix an installed root \(r\) and a nonzero \(p\)-bit vector \(v\).
Store **only** the \(p\)-bit word
\[
 C(x)=\sum_i {\rm tag}_i\,y_i+v x_r .
\tag{1}
\]
For failed edges \(i,j\) let \(y^0\) be any even fill compatible with
the observed bridges. Then \(y=y^0+t(e_i+e_j)\) for a bit \(t\), and
after removing the known constant from (1) the remaining cache word is
\[
        v a+\lambda t,\qquad a=x_r,\quad
        \lambda={\rm tag}_i+{\rm tag}_j .
\tag{2}
\]
Both \(t,a\) determine the complete old vector. Choose the absolute
probe as follows:

- If both failures are in the same gap then \(\lambda\ne0\). Read the
  root's absolute \(a\); (2) now gives the missing bit \(t\).
- Otherwise both components have a site. If \(\lambda=0\), (2) gives
  \(a\). Read an installed site in the other component. Its phase is
  \(a+t\) plus a **known** offset computed in \(y^0\), since any
  root-to-site path on the ring crosses exactly one of the two failed
  edges. This resolves \(t\).
- If \(\lambda=v\), (2) gives \(a+t\). Read the root; it resolves
  \(a\) and hence \(t\).
- If \(\lambda\notin\{0,v\}\), the two binary masks are linearly
  independent and (2) already gives both unknown bits. An arbitrary
  allowed site may still be read if the comparison requires exactly
  one absolute acquisition in each arm.

The rule uses only the outage pair and declared tags/sites for address
selection, and hence is implementable with the same read count at all
histories. The proof writes gauge and outage information into the **same**
cache word, rather than storing a classical syndrome plus an unnecessary
global sign. All terminal decisions are exact.

## Operational comparison and what to install

With the same \(n-2\) counted surviving relative reads:

| Cache encoder's knowledge at freeze | Absolute-bit acquisition budget | Exact fixed old bits |
|---|---|---:|
| Exact outage mask known | 0 | 2 |
| No outage mask | 0 | \(1+\lceil\log_2 n\rceil\) |
| Exact outage mask known | at most one, from any preinstalled nonempty menu | 1 |
| No outage mask | at most one at the same pre-fixed site | \(\lceil\log_2 n\rceil\) |
| No outage mask | at most one address from \(\mathcal A\), chosen after mask | \(\max(1,\lceil\log_2\ell\rceil)\) |

For the known-mask/one-absolute benchmark, store a sign in the component
not covered by the chosen witness; no cache cannot separate its four
possibilities. For a single pre-fixed absolute site the effective menu
is a singleton, even if other sites physically exist but dispatch is
locked. Then \(\ell=n\), matching the fixed-root detection bound.
If every node is a legal site, \(\ell=1\): storing the root sign and
reading the other component always suffices with one bit. An address
selected before knowing the mask but based on new metadata or data
would be a different protocol, not the fixed site claimed here.

With \(M=|\mathcal A|\), the gaps are positive integers summing to \(n\).
The smallest possible worst gap is \(\lceil n/M\rceil\), attained by
spacing the sites with gap sizes differing by at most one. Thus the
best placement trades **number of operationally reachable absolute
sites** for old bits while actually taking only one absolute sample.
For \(n=8\), the unknown-mask old widths are 4 without an absolute read,
3 with the same fixed site, 2 with two evenly spaced candidate sites,
and 1 with sites at every node. Two adjacent sites still require 3.
The site count, available coherence and address choice are different
resources from the number of measurements. These are fixed binary
widths; for non-powers of two the proofs need not identify the minimum
number of nonbinary labels.

## Relation and reproducibility

The [A1 noisy-index line](https://github.com/20171806011/EM-FloatFormer/tree/97017ee62ab93e4910fa0b2fc934fc60224d752f)
studies cache identification with noise and precision. The
[M5 union-of-bad-pairs obstruction](https://github.com/20171806011/EM-FloatFormer/commit/c0d9a12a3f8218d7dc2fee3ea43ff8144d9be4b3)
handles same-action compatibility for late queries.
[Q6 coherent cache](https://github.com/20171806011/EM-FloatFormer/commit/4b63f56)
changes the precision of coherent analog references, and the
[virtual/fresh information-budget synthesis](https://github.com/20171806011/EM-FloatFormer/commit/62df0cf7346c7e9501fd12804d4ae4ef90d1f108)
chooses measurements/corrections for trusted coupling. Here the source
and task stay fixed, the future bridge outage is not known to the
encoder, and the distinct new result is the **combined address/site
gap/cache law** after allowing a single genuinely absolute sign, not
the conventional no-anchor syndrome argument alone.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true OutageCache.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 12 statements: the three binary mask comparisons,
all three superposed-cache discrimination cases, the triangle's
pairwise bridge collisions, gauge and missing-pair identities, and the
one-bit collision. It does not formalize the cyclic placement theorem
or rate lower bound end to end; the topology and code-length arguments
are written above. Exact replay covers every nonempty installed-site
placement, every two-edge mask, and every old phase vector for
\(3\le n\le8\), plus no-anchor checks through \(n=10\); it validates
actual signature reconstruction and the gap lower witnesses, not
averaged performance. No real capture, installed hardware or model
response was used.
