# Analytic controls for late-reference binding

These finite checks accompany the V44–V50 synthetic I/Q studies. They were developed from the design review with OpenAI Codex and independently checked. They are diagnostics, not general theorems about model capacity or physical sensors.

## 1. Crossed histories rule out single-sided shortcuts

For the V44 crossed auxiliary panel, store one member of each of two edit pairs, A/A′ and B/B′, and put the two selected events in either order. Ask all four fixed references in all eight histories. For each reference separately, its correct answer is P twice, Q twice and absent four times. In a fixed history, two references are absent, with one true reference at each slot. Hence a deterministic history-only or reference-only three-class rule can achieve at most 16/32. A rule that sees one slot identity and the reference, but has no other-slot information, can achieve at most 24/32: it is certain when the reference belongs to the visible family and otherwise guesses which variant the unseen slot contains. All 32 must be correct to clear a mother scene. The single-slot bound concerns a physically isolated slot; it need not hold for a feature whose normalization leaks information across slots.

In the V46 ternary panel, use three contents, each pair at two-symbol distance, fill the two slots with any distinct ordered pair, and ask each reference. There are 6 × 3 = 18 questions, with six answers of each class. Each fixed history contains one answer of each class; each fixed reference has two of each class. The corresponding single-sided upper bounds are both 6/18. For an observer with the identity of one slot and the reference, three observed-slot/reference combinations are equal and determine two rows each. For each of the six unequal combinations, two completions of the unseen slot give different labels, so only one can be right. Its upper bound is 12/18.

The V48 six-cell subpanel holds a single pair of identities, tests the two possible orders, and includes one true near-negative. Each cell is asked separately for P and Q. In the true-reference stratum, four binary answers are YES and four NO. A perfectly informed global-presence rule that is free to choose a fixed slot can get at most 4/8 true-stratum binary answers, 2/4 true paired cells, and 4/6 total paired cells. Broadcasting the same answer to both slots leaves only the two absent cells correct. This rules out global presence alone under strict success. It does not rule out decoding one slot and inferring the other from a known two-identity pair.

## 2. Physical address and answer code are different mappings

Let z indicate the requested slot, s indicate a reversal of the slot-to-address table, and c indicate an independent reversal of the short-code-to-address table. With binary indices the true address is z XOR s; the true short code is z XOR s XOR c. Across all eight combinations each output is balanced. For the short-code task, omitting any one bit reduces the ceiling to 4/8. The full address is supposed to stay invariant to c. This checks table use without treating external translation of a short code as a host-generated address.

In V45, writing each predicted bin as true bin plus an error k explains why tolerant anchored shifts are weaker than exact shifts. For example, errors (−1, 0, +1) pass two one-bin comparisons with the middle anchor but produce a two-bin discrepancy between the end points. A constant nonzero error satisfies exact shift equivariance but is not unbiased absolute localization.

## 3. Fixed-pooling and scaling checks at a frozen comparator endpoint

For one fixed history, let u_i(R) be a row score and let a_s be the nonnegative, normalized weights of slot s, fixed across references. The slot logit is ℓ_s(R) = Σ_i a_si u_i(R). For a true slot reference R_s and an absent reference R_N:

    ℓ_s(R_s) − ℓ_s(R_N) ≤ max_i [u_i(R_s) − u_i(R_N)].

If the right side is nonpositive, no fixed nonnegative pooling can both accept that true slot and strictly reject that absence using a common threshold. A positive bound only permits separation; it does not guarantee it. For b = u(R_P) − u(R_Q) and D = (a_P − a_Q) · b,

    |D| ≤ ½ ||a_P − a_Q||₁ (max_i b_i − min_i b_i).

Subtract the midpoint of the range of b before applying the triangle inequality; the weight difference sums to zero. D > 0 is necessary for both true references to outrank the wrong slot, not sufficient. With a finite-precision normalization residual δ = Σ_i(a_Pi − a_Qi), an additional |δ| times the absolute midpoint term bounds that contribution.

For a fixed set of scores ℓ and truth class y, set m_* to the least true-versus-other margin. Under nonnegative uniform scaling t, the scored root loss with the worst-margin term is

    mean_j CE(t ℓ_j, y_j) + ½ max(0, 1 − t m_*).

At t = 0 the right derivative of the cross-entropy part is the mean of (ℓ_P + ℓ_Q + ℓ_N)/3 − ℓ_y, and the total derivative subtracts m_*/2. At t = 1 the cross-entropy derivative uses softmax(ℓ) · ℓ − ℓ_y. For m_* < 1 the hinge contributes −m_*/2 on both sides; for m_* > 1 it contributes 0 on both sides; at m_* = 1 its left derivative is −1/2 and its right derivative is 0. This is a directional check on frozen scores, not a demonstration of training causation.

## 4. A threshold-only repair is impossible on the V50 development panel

Suppose absent logit is zero and every item uniquely predicts absent. Then a true-present class margin is its corresponding correct-slot logit. For a true-absent item, the margin is minus the larger candidate logit. The minimum observed margin was −5.6723×10⁻⁴, attained on a true-present item. The maximum was +5.5112×10⁻⁴, so even the smallest candidate peak among the true-absent items was −5.5112×10⁻⁴. Any common acceptance threshold low enough to accept the weakest correct true score also admits all 108 absent items. Threshold movement cannot reverse a wrong P/Q ranking. This excludes a shared threshold-only fix at that checkpoint and on that panel; it does not identify which learned computation caused the failure.
