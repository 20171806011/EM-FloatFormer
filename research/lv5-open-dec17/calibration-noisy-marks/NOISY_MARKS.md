# Which paid calibration reads are worth trusting?

There is no archive. A hidden selector θ is an a-digit binary word, m=2^a choices. The late task requests an arbitrary primary bit. A paid target attempt names one selector; at exactly θ it returns a truthful marked bit, otherwise a distinguished null. A paid helper test requests one digit, through an independent BSC(p) on its displayed hit mark. It returns only the noisy displayed mark; no original mark, response timing or helper payload leaks the true mark. Even repeats get fresh independent noise. Allow arbitrary mixed adaptive policies, a hard budget A, and private decoder coins available after sealing. No common encoder/decoder seed or separately supplied hint. Restrict first to 1≤A≤a+1, 0≤p≤1/2, and let q=1−p. Higher known flip rate can be inverted. The true selector and primary bit in minimax claims are fixed before decoder coins and measurement noise.

## Exact hit probability and noise thresholds

The exact optimal uniform-prior probability of a truthful target hit is also the exact minimax probability over selectors:
```
H*(a,A,p) = max_{h=0,…,A−1} (2q)^h (A−h) / 2^a.
```
For h attaining the maximum, measure h distinct selector digits once each. Try A−h distinct primary indices that agree with the respective displayed digits. There are enough of them because A−h≤a−h+1≤2^(a−h). There are 2^h equally likely display patterns; relative to uniform θ, for each pattern every agreeing selector contributes q^h/2^a to the joint probability. All agreeing tested selectors hit if they are correct. Stop after a hit. To achieve the same probability for each fixed θ, sample a uniform a-bit XOR shift privately at the decoder. XOR helper outputs by the indicated shift bits before applying the rule, and XOR named selector indices back before real target actions. Independence and binary symmetry make this exactly the uniform-prior experiment for every precommitted selector. The uniform result needs no coins; the minimax construction uses a private a-bit seed, not a charge-free shared tape. If randomization is disallowed or exposed before fixing the selector, minimax equality is not asserted.

For the upper bound, take any deterministic adaptive policy and fix its coins if present. Treat a target hit as terminal; all prior unsuccessful primary attempts have constant null on the feasible selector set. For any decision subtree of remaining depth b, start with unnormalized weight at most 1 per selector, and sum masses of all first-hit leaves. Every such leaf names exactly one selector. A root primary action contributes at most 1 then descends only on miss. A helper has at most two children, both with every selector weight at most q; scale out q and bound each child. Inductively the leaf mass is at most U_b, where U_0=0 and U_b=max(1+U_(b−1),2qU_(b−1)). The argument permits inconsistent likelihoods between children as an upper relaxation; actual BSC leaves meet its bound for the fixed test-then-verify construction. Algebra gives
```
U_b = max_{0≤h<b} (2q)^h (b−h).
```
Indeed helper-first shifts h by one; primary-first with any optimal h from the shorter horizon is bounded by the same h in the larger horizon since 1≤(2q)^h, and h=0 is attainable in the scalar recurrence. This upper bound handles adaptive target placement, repeatedly measuring a noisy digit, and early stopping. It extends as a bound (capped at probability 1) to arbitrary budgets or binary split menus with the same reliability, but the constructive equality was proved for the unrestricted digit menu and A≤a+1 only.

Consecutive candidate terms have ratio 2q(k−1)/k, where k=A−h. This ratio decreases as h increases, so reading no helpers is optimal exactly when p≥(A−2)/(2(A−1)) for A≥2; equality is a tie. With a=2,A=3 the answer is max(3/4,q): a single estimated digit then two direct hypotheses is optimal below p=1/4, not active reconstruction of both digits. With a=3,A=4 the exact value is max(1/2,3q/4,q²). Two, one, or zero digit tests are optimal respectively below p=1/4, between p=1/4 and p=1/3, or above p=1/3, with ties on boundaries (at p=0 a third test also ties).

## Exact error versus abstention

Distinguish wrong bit from an explicit abstention. Let E and D be upper budgets on casewise error and abstention probabilities. The feasible nonnegative upper-budget pairs are exactly
```
2E + D ≥ 1 − H*.
```
To lower-bound, use a uniform selector and an independent fair requested bit. Given a miss-only transcript, the true bit remains fair, including conditioning on the decision to output or abstain. Thus average error is at least half the nonabstaining miss probability; adding the average abstention yields at least the miss probability, which is ≥1−H*. Upper budgets must dominate these averages. For achievability use the XOR-symmetrized optimal hit policy, return the truthful bit on a hit, and select a fixed random mixture of abstention and a private fair guess on misses. This reaches the entire relevant line and hence its upper closure. A missed case can never be called certified recovery. This is zero-archive only, not a solved positive-memory rate region or claim about correlated noise.

## Exact finite optimization and replay

For a finite helper menu and general prior with unnormalized selector weights w, an exact Bellman recursion optimizes the hit mass. Its target term is w_i+V_(b−1)(w with entry i zeroed); its helper term is the sum of V_(b−1) on the two likelihood-weighted vectors; V_0=0. Maximizing these or stopping accounts for all adaptive mixed trees. Run `python audit.py`: it implements the recurrence with only integer arithmetic for rational BSC probabilities, separately evaluates the shifted constructive policy on every fixed world by exact sums, and checks the two crossover thresholds. The finite replay is independent of the upper-bound recurrence U_b: it explores actual likelihood-weighted selector vectors. No physical data, training, analog noise calibration, or engineering measurements were used.
