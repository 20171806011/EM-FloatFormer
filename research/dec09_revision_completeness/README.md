# Q12/Q13: a grounded changed answer doesn't prove the update list is complete

A frozen host can provide excellent evidence pointers for every field it mentions and still silently omit a field that needed revision. In a typed finite model, completeness is either **linear in the number of independently indexed source rows** or **output-sensitive with two boundary reads**, depending on whether an independent source has already certified the order of those rows. Even an empty update has a nontrivial optimum for the trade between witness bits and checker reads.

## Typed source and verifier model

An authoritative source row contains an opaque unique field ID and threshold $t_i$. A trusted shared calibration changes from $a$ to $b>a$. The deterministic reference answer for that field is $[t_i\le r]$ at calibration $r$; hence exactly the fields with $a<t_i\le b$ change. The host emits only the changed IDs and their typed answer (here every change is $0\to1$), plus an auxiliary, untrusted witness. This can represent a set of fixed comparator fields with a common new reference. It is not a model of arbitrary text editing, latent features, or independently changing thresholds.

An independent deterministic checker has trusted random access to the source rows and knows the source version, $n$, $a,b$, and the rule. It does not run the receiver or a language model. Count one source row per read even if it returns both ID and threshold. Local check means every output bit and citation is correct; **complete** means every true change appears exactly once and no unchanged output is rewritten. Proofs must be sound even for a dishonest host. Auxiliary witness bits exclude the actual changed ID list and public metadata. We do not assume an authenticated global digest, count, or summary in the unsorted model. The sorted model explicitly adds an independent guarantee of global order.

## Why correct pointers aren't enough

For the unsorted raw model, exact completeness requires **all n source reads on every accepting path**, even if the delta is empty or the host sends an arbitrarily long witness. Fix an accepting source and its proof string. Change the threshold of one unread row so its membership in $(a,b]$ flips; keep the row's ID, all other rows, public metadata, and claimed proof fixed. The verifier reads the same values in the same order and still accepts an incorrect list. Taking the actual list as a certificate of itself does not resolve this. Reading all rows and comparing the changed set attains the lower bound. By contrast, checking that k emitted changes are locally supported needs only k indexed rows and does not check omission. This lower bound is information-theoretic for the stated access pattern, not an impossibility of proof systems, independently maintained counts, or authenticated aggregates.

## Sorted source: interval proof

If the versioned source independently guarantees nondecreasing thresholds, the changed rows are one contiguous range. Let the host give its starting rank and the k typed changes in rank order; the end follows from k. The checker reads:
1. Each of the k rows and verifies its ID and threshold.
2. If present, the immediate predecessor and successor. They must have threshold at most a and greater than b, respectively.

Then sortedness rules out an omitted change on either side. For an empty range the auxiliary witness supplies the gap between the two adjacent guards; use trusted sentinels at the boundaries. The cost is **k + number of actual guards**, at most k+2. Each actual guard is necessary in the worst case: promote it into the change interval using its adjacent changed threshold, preserving sorted order and all other data. The empty proof has the independent two-sided lower bound below. Each claimed opaque ID must also be checked in this model when there is no independently authenticated rank-to-ID map and the ID domain allows a fresh unused name: change just that ID, preserving sorted thresholds. This tight k+guard accounting does not apply if other trusted information already fixes some IDs or guard values.

A concrete packet can be `{source_version, calibration_ref, first_rank_or_gap, changes:[field_id, new_bit, evidence_rank]}`, with evidence ranks inferred from contiguous order if the output format permits. Source version, reference identity and timestamps still need separate validity checks. An independently trusted exact change **count** would also let k locally certified distinct rows prove completeness; an untrusted count emitted by the same host would not.

## Empty delta: exact witness/read tradeoff

Assume n≥2 and a worst-case budget q≥2 row reads. Use the smallest nontrivial alphabet: thresholds 0 (below), 1 (changed), 2 (above), with calibration 0→1. The minimum number of distinct auxiliary witness IDs is

$$\left\lceil\frac{n-1}{2^q-2}\right\rceil.$$

Equivalently a fixed b-bit witness is sufficient and necessary exactly when $n-1\le 2^b(2^q-2)$. Checking every empty case is impossible with just one read when there is an interior gap.

**Lower bound.** An empty source is p zeros followed by n−p twos. There are n−1 interior gaps p. For an accepted interior gap the checker must read both rows p and p+1. If a guard was unread, changing only that row to 1 preserves sortedness but covers an omitted change, and the same proof is accepted. Thus the accepted interior transcript contains both 0 and 2. Fix any auxiliary witness. On empty sources its q-read decision tree is binary. Pad shorter transcripts to length q if needed. Distinct accepted interior gaps cannot have the same transcript: the guard reads fix p precisely. Neither all-0 nor all-2 transcripts are eligible for an interior gap, so each fixed witness covers at most $2^q-2$ of them.

**Achievability.** Partition the interior gaps into consecutive groups of at most $2^q-2$. The claimed witness chooses a group [L,U]. Binary search the sorted rows L through U+1, abandoning the proof on a threshold 1. There are at most $2^q$ local candidate gaps including the two just outside the group, so at most q reads suffice. An internal search result establishes both actual guards and is eligible. An outside result is rejected unless it is the true global endpoint p=0 or p=n (only the first or last group can establish those, by a real source guard and the other sentinel). The two endpoint gaps are therefore free in the interior witness count. This construction verifies the source's empty interval; it never trusts the host's claimed group by itself.

| Source rows | Max reads for an empty delta | Minimum auxiliary bits |
|---:|---:|---:|
| 1,024 | 2 | 9 |
| 1,024 | 3 | 8 |
| 1,024 | 5 | 6 |
| 1,024 | 8 | 3 |
| 1,024 | 11 | 0 |

## Practical boundary and reproduction

Use this for a Q12/Q13 replay only where an independent evaluator can type the tasks as a shared monotone threshold family. Report event-level false completeness (at least one omitted change), not just accuracy of cited items. Include an explicit omitted-boundary control. Building or verifying the sorted index initially requires touching all rows; changing thresholds may require real maintenance, and the index must be tied to the exact snapshot. A trusted source ordered by threshold makes cheap *subsequent* calibration-only revisions possible. No re-running of a frozen model or waveforms is required for that check, but the evidence thresholds themselves must already be trustworthy. None of this asserts that a citation from a frozen model is actually grounded, that an unverified sorted flag suffices, or that mixed/nonmonotone outputs form one range. A commitment alone binds rows and does not prove global sortedness unless that property is independently established. Authentication metadata and transport are not included in the read/bit table.

    python -B verify.py | cmp - exact-check.txt
    lean --version
    lean Completeness.lean | cmp - lean-axioms.txt

The exact oracle tested 93,983 range claims, 9,898 empty-hint verifier arms, and 90 optimum decision-tree capacity checks. Ten Lean 4.19 declarations verify boundary sufficiency, sorted one-cell omissions, deterministic trace indistinguishability, and necessity of reading both actual interior guards. The binary-tree count and general fixed-length tradeoff have the written proof above, not a complete Lean formalization. No `sorryAx`. No host run, acquisition, or empirical score.
