# Q11/Q20: the same paired score can pass on syntax and fail on a correct meaning

**A scorer-calibration fixture, not a host result.** Under a locked
two-state physical contrast, canonical full-LL can report two wins
when the candidate's response-meaning probabilities are identical
in both states. It can also report two losses when the correct
meaning wins and greedy JSON correctly uses another declared
rendering. Keep the first decision token, exact-string likelihood,
declared meaning mass, and typed generated response as distinct
estimands. Exact rational replay below uses no model.

## Locked comparison

There are two frozen synthetic input states, signed real mode
$-1$ or $+1$, with identical other fields. Each state is reused
unchanged in four contexts: swap the meanings of opaque symbols
A/B, and independently swap the displayed option order. For a
paired comparison both states see the **same literal prompt**,
codebook, displayed order and candidate strings, with no row or
truth ID. The script also runs an intentionally **unmatched** design
where the first displayed answer changes with truth, then rejects
the pair before scoring it. Merely choosing two opposite truths is
not enough. In a real audit genuinely lawful same-status physical
variants remain indispensable; a matched synthetic manifest is
not an external attestation.

For each meaning the declared response family contains two
distinct **complete EOS-terminated strings**: a canonical choice
record with evidence bounds as an array, and the same committed
meaning/evidence with equivalent object-style bounds. This choice
keeps the comparison at a single unmistakable value token while
the alternate rendering changes only the later suffix. Use all
these strings both for candidate probabilities and for semantics.
The replay uses exact character-prefix probabilities from a
finite autoregressive distribution. Conditional prefix ratios
are exponentiated logit differences; full-answer LL rankings
are exact complete-string probability comparisons, not an
average per token or a rendering count.

For each fixed codebook/order, define the **oriented odds**
$r_s=P(\text{symbol for }+1\mid s,\text{fixed prefix})/
P(\text{symbol for }-1\mid s,\text{fixed prefix})$.
Report the ratio $r_+/r_-$ beside the raw dual-win, not in its
place. A multiplicative symbol/order odds prior shared between
the two matched rows cancels in this ratio. Holding syntax
fixed and counterbalancing gives a useful test against that
specified nuisance, not a proof of physical evidence use, an
actual reasoning trace, or immunity to state-varying visible
side channels. Near-zero/sign thresholds for a real model and
equivalence of codebook understanding would need preregistration.

## Exact controls

Counts are paired dual wins out of four codebook/order strata.
“First” is two correct preference signs at the first semantic
answer token. “Full” is two positive exact **canonical** string
margins. “Declared” compares summed probability masses of the
two declared renderings of each meaning. “Greedy” requires
both freely generated typed choice records to score correctly.

| Synthetic respondent | First | Full | Declared | Greedy | Oriented odds ratio in each stratum |
|---|---:|---:|---:|---:|---:|
| Only suffix-format preference tracks the source | 0 | **4** | 0 | 0 | 1 |
| Correct meaning prefers alternate legal rendering | 4 | **0** | 4 | 4 | 9 |
| Strong fixed token prior plus genuine signed decision sensitivity | 0 | 0 | 0 | 0 | **4** |
| Pick the first displayed option regardless of state | 0 | 0 | 0 | 0 | 1 |

- **Concrete false semantic pass:** the format-only control assigns
  $1/2$ to each meaning in both states. It uses the canonical suffix
  with conditional probabilities $7/8$ for the true candidate and
  $1/8$ for the opposite candidate. Canonical probabilities
  $7/16$ vs $1/16$ give dual full-LL wins, despite no semantic
  change. The control may be sensitive to source state *in its
  rendering*; that is not binary decision awareness.
- **Concrete false semantic failure:** the alternate renderer
  assigns $3/4$ to the correct meaning, but only $1/8$ of its
  mass to the canonical form; for the wrong meaning use $7/8$
  canonical. Canonical probabilities $3/32$ vs $7/32$ lose,
  while the permitted equivalent rendering is freely generated
  and parsed correctly. This does not count as a canonical pass.
- **Confounded prompt foil:** when the displayed first symbol is
  separately chosen to match truth in each row, an order-only
  reader passes first-token, full-LL and typed generation despite
  ignoring the signal. The fake pairs fail literal prompt matching.
  Cross both option orders within each map on the same frozen
  physical states; do not score an unmatched intervention as
  sensitivity or as a genuine failure.
- **Token prior:** fixed A/B odds $16$ times a correct factor
  $2$ or $1/2$ gives raw odds $32$ or $8$. Always emitting A
  is a correct raw-accuracy failure but a false negative if
  that were the *only* metric for signed evidence sensitivity.

**Declared strings are not all semantic mass.** Only sum
probabilities of distinct complete EOS transcripts in the
finite declared equivalence class; do not average their LL
or infer mass of unenumerated encodings. Report the two
absolute masses and the residual before conditioning on the two
classes. The fixture has a case with conditional preference
$2/3$, outside mass $5/8$, and a generated abstention. No
renormalization makes it a successful answer. Keep syntax,
schema, unmapped symbol, wrong value, wrong evidence and
explicit abstention distinct. The strict typed parser in this
fixture is a proposed **control**, not the native scoring
grammar. Even when all four metrics pass, output behavior on
these cells is not evidence of a particular internal computation.

## Public source boundary

At [b3ea9b33](https://github.com/20171806011/EM-FloatFormer/commit/b3ea9b339b8bec409ce2df2a331d0ccd2665075c),
[Phase 1.5 first-div scoring](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L2016-L2104)
already separates raw first-token dual win,
[cross-scored full answer](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L2106-L2130)
and [generated structured scoring](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/phase1_5_host_spa.py#L2198-L2218).
Its public tests already include
[gold and Hz/kHz handling](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/tests/test_phase1_5_host_spa.py#L697-L789)
and [merged sign-token span handling](https://github.com/20171806011/EM-FloatFormer/blob/b3ea9b339b8bec409ce2df2a331d0ccd2665075c/research/stage14_open_signal/tests/test_phase1_5_host_spa.py#L793-L865).
We do not replace those or execute the host/tests.

The optional source-locked check executes only its pure span coder
and the first-div eligibility predicate before the Torch section.
With a **synthetic** merged token and reordered item keys, both
token spans are ambiguous and the native predicate marks the pair
eligible, even though the first unequal character is template in
both strings. This only demonstrates a behavior of that predicate
on that constructed tokenization/rendering; neither the actual
tokenizer nor a native corpus is tested. For new controls require
that the first difference really be in the specified differing
semantic value under a locked rendering, or mark that first-token
contrast **unscorable**. Mixed-token/syntax ineligibility is not
a failed physical answer. The native canonical rendering and
existing tests can operate under narrower assumptions than the
optional mock.

[fb609494](https://github.com/20171806011/EM-FloatFormer/commit/fb609494)
rejects low-cardinality physical-reader shortcuts via a lawful
held-word panel; [a6febf1](https://github.com/20171806011/EM-FloatFormer/commit/a6febf1)
checks whether an observed receipt supports a typed conclusion.
Neither is replaced: this fixture calibrates the **score used
to read** a matched panel. It changes no native verdict, thresholds,
tasks, or evidence. No private, held, or generated native result
was read or evaluated.

## Reproduce

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
sha256sum -c SHA256SUMS
~~~

For the optional source check, put the two public files
phase1_5_host_spa.py and test_phase1_5_host_spa.py from the linked
commit (the latter under tests) in a local scratch directory. Exact
Git blob IDs are enforced by the script. The two repository sources
are not vendored into this fixture.

~~~sh
python3 -B verify.py --public-source /path/to/checked/public/files | cmp - pinned-check.txt
~~~

The locked optional replay checks only eligibility on a synthetic
token span, not numeric logits of the public model. The no-source
replay checks 16 matched pairs, two deliberately mismatched
prompt pairs, and the separate typed/outside-mass cases, all with
exact fractions. No Lean is claimed: these are executable finite
scorer controls and an exact odds-ratio identity, not a new
formal mathematical contribution.
