# Peak streaming memory can be linear when the late answer cache is logarithmic

**Separation.** To answer either a late short-pulse location or a late signed correlation of two distant BPSK windows, an exact one-pass receiver can require \(n+\lceil\log_2 M\rceil\) peak bits. Compressing the same recording by replay needs \(O(\log M+\log n)\) **extra work bits**. Both can release precisely the same \(\lceil\log_2(M(n+1))\rceil\)-bit cache. The asymptotic gap also holds for bounded-error approximate correlation, with an explicit additive marker-aware lower bound. It separates replay access from memory, not total system storage or energy.

## 1. Contract: the samples are the same; access is not

A fixed public clock indexes three parts of the record:
1. A short guard region of M slots contains one weak pulse, at \(p\in[M]\). For this finite fixture the pulse is deterministically recognized as it passes (e.g. a fixed detectable amplitude along an orthogonal pilot projection); it can be weak relative to unrelated energy. This is not a theorem about noise-limited pulse detection.
2. \(n\ge1\) old calibrated BPSK symbols \(X_i\in\{-1,1\}\).
3. After a fixed optional long gap, \(n\) new BPSK symbols \(W_i\in\{-1,1\}\) in the same frame, aligned by public symbol coordinate, with no external later observation.

All \((p,X,W)\) are allowed. Only **after** a persistent cache is frozen do we reveal which typed question to answer: the earlier pulse position \(p\), or the signed normalized cross-window correlation \(C(X,W)=n^{-1}\sum_i X_iW_i=1-2\,d_{\rm Ham}(X,W)/n\). Both are quantitative properties of the same record, not a request that exposes a new old address or a post-query physical read. Decode with the cache alone; no raw record is accessible after the cut in either arm.

The one-pass arm reads samples chronologically once, with no rollback, external writable log, or input-dependent public transcript. All mutable memory, scratch and the persistent bits already initialized count toward its peak. Mutable overwrite is allowed—this makes its lower bound stronger than one for stricter write-once media. The replay arm can seek in the **same** stored, read-only input before sealing its cache; the stored original is an explicit replay resource of \(M+2n\) logical symbols (plus any optional gap), not free system memory or extra physical evidence. A third arm below gets only complete **sequential** rewinds. Both arms may use the same public schedule and, where stated, an input-independent public random tape. A private clock/address/index register, if required, can add \(O(\log(M+n))\) work bits and is not a hidden stream-valued register. Compare both after their respective pre-query processing, not a claim about equal seal latency.

Thus a claim about *total* acquisition/storage budget must count the original archive and transfers as well as work bits. If the online receiver can also recover old samples from a background recorder, it is not in the lower-bound arm. Conversely an offline receiver cannot materialize an archive with logarithmic total storage from a one-way source. When both arms only get the one-way input, calling one of them “offline” gives no benefit.

## 2. Exact bounds with one common release budget

**Terminal size.** All \(M(n+1)\) pairs of pulse position and Hamming count occur and are operationally distinguishable by the two possible queries. Exactly \(\lceil\log_2(M(n+1))\rceil\) persistent bits are necessary and sufficient. An exact replay encoder retains p, seeks \(X_i,W_i\) for each \(i\), and accumulates their mismatch count in a fixed-size integer. With ordinary address/index registers, extra work including the final output is \(O(\log M+\log n)\) and it reads the marker region and \(2n\) signs. It constructs the answer statistic from raw input, not from an oracle that hands it C.

**One-pass lower bound.** Cut the stream after the old signs. Two different p values in one internal state can be given the same suffix and violate the pulse answer. With p the same, two differing old strings \(X,X'\) in one state can be fed the suffix \(W=X\); only one correlation is then 1, so they can't collide either. All \(M2^n\) prefixes need different states. This proves necessity even with arbitrary computation and output formatting.

**One-pass upper bound.** At the end of the old half, retain p and all old signs. After t suffix signs, keep the remaining \(n-t\) old signs and the mismatch count so far, in \(\{0,\ldots,t\}\). Public time t allows those count states in the t retired bit slots: \(2^{n-t}(t+1)\le2^n\). While scanning the pulse region, a pending-pulse state plus the k seen indices fits M possibilities at every pre-final step \(k<M\); the promised pulse removes the pending state at the last slot. Thus a finite-state transducer has exact peak \(\lceil\log_2(M2^n)\rceil=n+\lceil\log_2 M\rceil\) with public time and before charging possible hardware index registers. Pack the terminal pair at the cut; this does not require a second uncounted buffer in the finite-state model. Identical terminal memory is consistent with a large difference in peak low-latency work bits.

## 3. Exact sequential rewind changes the access-space curve

If there are \(r\ge1\) complete chronological passes before the late question, with \(r\le n\) enough to describe the nontrivial range, the exact deterministic peak order is
\[
       \Theta\big(\log M+\log(n+1)+n/r\big).
\]
For the upper bound split the n paired coordinates into at most r chunks of size \(\lceil n/r\rceil\). On its pass, buffer just that chunk's old signs and use the corresponding suffix signs to add mismatches into the persistent running counter; skip other data, retaining p. This needs \(M+2n\) chronological visits per complete pass, not random seek performance.

For the lower bound a peak B-bit state yields a deterministic two-party protocol with at most \(2r-1\) messages of B bits: Alice feeds \(p,X\), Bob feeds \(W\), pass boundaries send the state back except after the last. The public schedule conveys no input-dependent information. Bob can evaluate both late queries from the terminal cache. A deterministic communication transcript has rectangular preimage in Alice/Bob inputs (proved by induction on sent messages, each depending on one side and previous messages). The \(M2^n\) diagonal pairs \(((p,X),X)\) must have distinct transcripts. If two share, the crossed pair \(((p,X),X')\) has the same transcript and Bob input as \(((p',X'),X')\), so Bob gives correlation 1 and position \(p'\). That is wrong if \(X'\ne X\), or if \(X'=X\) but \(p'\ne p\). Hence \((2r-1)B\ge n+\log_2 M\). Combine with the separate terminal lower bound. This r-pass result is exact-answer deterministic, not a claim about r-pass randomized approximate protocols.

## 4. Approximation: matching peak order with an additive marker cost

Let \(\delta=1/64\) and \(0<\varepsilon\le1/8\). Require pulse position exactly, and correlation to absolute error \(\varepsilon\); each chosen question must succeed with probability at least \(1-\delta\) for every record. Public randomization can reduce one-pass peak to, and cannot improve the order of,
\[
       \Theta\big(\log M+\min(n,\varepsilon^{-2})\big).
\]
When desired, there is an explicit lower bound \(\log_2 M+(1-H_2(1/4))d-1\) on the peak, with strict inequality and \(d=\min(n,\lfloor(64\varepsilon^2)^{-1}\rfloor)\), where \(H_2\) is binary entropy. The raw-archive replay arm still uses \(O(\log M+\log n)\) extra work bits by computing the exact count before turning it into a small final word. Both can use the same terminal budget \(\lceil\log_2(M\min(n+1,\lceil 2/\varepsilon\rceil+1))\rceil\) with room for quantization. This bound may allow a constant number of extra bits compared to the optimal deterministic offline quantization.

**Terminal quantization.** In the integer mismatch coordinate the tolerance interval has length \(\varepsilon n\), covering at most \(\lfloor\varepsilon n\rfloor+1\) consecutive lattice values. Partition the n+1 lattice values into blocks of that size and output their centers. For exact success under this tolerance, this uses and needs
\[
     M \left\lceil \frac{n+1}{\lfloor\varepsilon n\rfloor+1}\right\rceil
\]
labels. To see the lower bound, use spaced representatives separated by \(\lfloor\varepsilon n\rfloor+1\) mismatch counts. Each word can only handle one of these per position, and cannot correctly cover two positions. With random error at most \(\delta\), on the uniform packed family both answers are correct with probability at least \(1-2\delta\), and any fixed seed can correctly cover at most one packed pair per label. This changes the label lower bound by at most a constant factor.

**One-pass upper bound.** A public tape specifies s independent uniform coordinates of the n paired positions, with replacement, before reading anything. When \(s=O(\varepsilon^{-2}\log(1/\delta))<n\), retain the s sampled old signs, process their paired suffix signs as they arrive, and keep the estimated correlation after concentration to \(\varepsilon/2\). Repeated coordinates are permitted and the standard sample-mean tail bound applies to each fixed record. The signed schedule is input-independent and can be accessed without reserving sample-address space under the stated public tape convention. Retired sample slots again suffice for the running count using public timing. Otherwise store all n signs and compute exactly. Round the estimate to a [-1,1] grid of step at most \(\varepsilon\), or to the nearest attainable full-lattice value when that uses fewer labels. Either rounding increases the final error to at most \(\varepsilon\) on the good event. Holding a private schedule can add space; the lower bound permits free public coins, and does not rely on charging a generator.

**One-pass lower bound.** Embed a \(d\)-sign problem into both n-sign halves. Repeat each independent pair \(r_0=\lfloor n/d\rfloor\) times, and put fixed \(+1,+1\) in leftover coordinates. The fraction \(r_0d/n\ge1/2\) is public; a full-record accuracy of \(\varepsilon\) implies d-block correlation accuracy at most \(2\varepsilon\le1/(4\sqrt d)\).

Draw the marker p uniformly, the underlying d-bit old X and late W uniformly and independently, and all coins independently of these. Condition on the complete shared seed in a one-pass algorithm, and let S be its B-bit intermediate state after X. A maximum-posterior estimate of p using S alone has error at most \(\delta\) on average, because the later independent W cannot improve the conditional p distribution. Conditional on the original p, S and seed, draw \(X'\) independently from the same prefix fiber. Both \(X,X'\) have the same Bayes marginal conditional on that fiber, and the pair uses the same independently drawn W. The decoder gives the same approximate correlation for both, so if their true correlations differ by more than twice the tolerance, at least one of the two evaluations fails. Their aggregate failure probability for this union is at most \(2\delta\).

To bound close pairs, let \(V=\sum_{k=0}^{\lfloor d/4\rfloor}\binom{d}{k}\). For a fixed seed and state, at most one p is its maximum-posterior choice. The mass of its chosen-marker cell is its size divided by \(M2^d\); for each X in that cell, the conditional chance of a near \(X'\) is at most V divided by that cell size. Summing over all states, and allowing the wrong-marker mass, shows
\[
 \Pr[d_{\rm Ham}(X,X')\le d/4]\le
       \delta+\frac{2^B V}{M2^d}.
\]
The standard binomial generating-function bound gives \(V\le2^{dH_2(1/4)}\): for \(k\le d/4\), the mass of one length-d Bernoulli(1/4) word of weight k is at least \((1/4)^{d/4}(3/4)^{3d/4}\), and the sum of masses is at most one. If \(B\le\log_2 M+(1-H_2(1/4))d-1\), the far pair probability is at least \(1/2-\delta\).

For a far pair differing in k coordinates, \(d(C_d(X,W)-C_d(X',W))\) has the law of twice a sum Z of k independent uniform signs. \(\mathbb E Z^2=k\) and \(\mathbb E Z^4=3k^2-2k\) by expanding products and eliminating odd terms. Cauchy-Schwarz applied to \(Z^2\) restricted to \(Z^2\ge k/2\) gives that event probability at least \( (k/2)^2/\mathbb E Z^4\ge1/12\). On it the two normalized correlations differ by at least \(\sqrt{2k}/d>1/(2\sqrt d)\), above twice the tolerance after embedding. The union failure is then at least \((1/2-\delta)/12>2\delta\), a contradiction. This counts the marker and correlation costs additively at the shared state rather than taking the maximum of two independent lower bounds.

## 5. Benchmark consequence and scope

A fixed nominal cache capacity does **not** certify live viability. A prospective comparison should log: (1) peak bits while both windows are not yet present; (2) final persistent bits and exact seal time; (3) source archive size, seek/rewind permissions, total visits and any raw samples available after sealing. Vary precision as well as lag: with \(M\) polynomial in n and \(\varepsilon=n^{-1/4}\), the one-pass peak is \(\Theta(\sqrt n)\) while the batch extra work/final word are logarithmic. At fixed nonzero \(\varepsilon\), growing n alone need not increase peak bits of this randomized sketch. A long idle delay by itself costs no new state; the hard resource here is preserving many distinguishable old coordinates until homologous late symbols arrive.

The exact paired transient/long-window study [3e8316a](https://github.com/20171806011/EM-FloatFormer/commit/3e8316a5c7e6bb92f6214224601f7727720be434) gave fixed transients/long relations where peak could match final labels. Here the two unobserved sign arrays create a peak-versus-final gap. The [address study](https://github.com/20171806011/EM-FloatFormer/commit/7d32de30163de3832a08eee85a1519e5cda7b8a6) and [one-read result](https://github.com/20171806011/EM-FloatFormer/commit/8725b7d50b084e950d91bafeb8538b26a3595959) permit late selected accesses; neither arm here sees raw data after the query. The communication difficulty of one-way Gap-Hamming is classical ([Jayram, Kumar and Sivakumar](https://theoryofcomputing.org/articles/v004a006/)); the contribution here is the explicit two-task RF-abstract protocol, simultaneous terminal/peak/replay accounting, and its direct additive marker-aware finite-model comparison, not a new general communication lower bound. No signal bandwidth, real antenna, model evidence use, or energy result was measured.

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true OnlineLong.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 10 statements, including the exact prefix injectivity, conditional rectangular diagonal lower-bound lemma, shrinking tail/counter occupancy, exact mismatch recurrence and support/tolerance arithmetic. The arbitrary-protocol rectangle induction, true probability argument, entropy bound and sampling design are written proofs, not Lean probability formalizations. Exact integer replay checks full BPSK correlation tables, interval-cover optima, sequential reread schedules, sign moments and marker-aware posterior counting. No host, capture, held signals or push were used.
