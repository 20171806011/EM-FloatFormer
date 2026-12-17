# One costly attempt is not an equivalent fraction of a reliable read

A companion to [the robust handoff theorem](ROBUST_HANDOFF.md). Its local problem has a tagged first-read miss, a packet already sealed at width \(B\), and at most one paid reference attempt. A receipt is either a verified correct answer or an explicit erasure. Each attempt costs one, including an erasure. Its verified-success probability \(q\) is independent of the record, late query, and private code. A possibly false certificate is handled by the separate robust theorem, not by pretending it is a certified success in this calculation.

## 1. The correct packet price game

A deterministic fallback code encodes the record \(x\) into one of at most \(2^B\) labels. At a later question \(i\), from that label it chooses both (i) its answer for no usable reply, of loss \(b_c(x,i)\in[0,1]\); and (ii) whether to request a reference attempt, \(z_c(x,i)\in\{0,1\}\). A shared random code choice is made before the packet, not free storage for data. Define
\[
L_q(\lambda)=\min_{\pi}\max_{(x,i)}
 \mathbb E_{c\sim\pi}\big[(1-q z_c)b_c+\lambda z_c\big],\qquad
F_q(s)=\sup_{0\le\lambda\le1}\{L_q(\lambda)-\lambda s\}.
\]
Here \(s\) is a planned **attempt rate**, never a pathwise budget or a count of useful receipts. The ordinary fallback must remain available *even when the controller pays*. The cutoff at price one is safe because replacing any request at higher price by its own fallback cannot increase cost. Thus \(F_q\) is convex, nonincreasing and 1-Lipschitz on \([0,1]\), and by finite minimax and LP duality it equals the supremum over fixed task priors of minimum expected error with average attempted rate at most \(s\) **under that prior**. This need not be a pointwise constrained policy across all priors; the priced controller in the handoff theorem supplies the online adaptation.

Even at \(s=1\), \(F_q(1)\) need not be zero when \(q<1\). It is always true that \(F_q(s)\ge F_1(qs)\): with a reliable oracle one can flip the \(q\)-coin before buying, paying only when the coin says the original attempt would have succeeded, and otherwise using the fallback. This converts price \(\lambda/q\) under reliable reads into price \(\lambda\) under attempted reads with the same error distribution and no extra data at the seal. Take the supremum over prices (\(q=0\) is immediate). It is **not** the reverse comparison. In particular the false substitution \(F_q(s)=F_1(qs)\) may claim zero error where positive error is unavoidable.

With exactly tagged misses, full mode telemetry, and this independent repeat channel, the priced finite-menu handoff theorem remains **exact** after substituting \(F_q\) for \(F\). The constructive debt proof changes only the one-packet loss. For necessity the coupled uniform-mode burst still supplies its independent misses and the fixed task priors at the supporting prices of \(F_q\); at each missed packet the reader must both answer on erasure and decide the attempt. The response on erasure has the same available information as when no attempt is made. Paying cannot alter what crossed the seal. Unlike the perfect case, the idealized risk frontier need not visit zero even when the attempt rate is one.

For clarity, if \(F_q\) never reaches zero, the finite-menu hull test uses a slope floor \(F_q(1)\) only as an *infeasibility check*: if any \(J_p<pF_q(1)\), that class is infeasible even with attempts on every ideal miss. Otherwise the pinned obstacle points lie above this linear floor, so the maximal hull automatically has slopes in \([F_q(1),F_q(0)]\). On this range use \(G(e)=\min\{s:F_q(s)\le e\}\). If \(F_q\) is a positive constant, all demands must exceed that floor and attempting conveys no value for the task, so zero service is enough. These conventions avoid invoking an inverse at unattainable loss. For a nonconstant curve with a terminal flat portion, take the first point of that portion at the minimum. A \(\lambda=0\) endpoint can again be handled by tiny upward loss relaxations before taking the limit.

## 2. Exact finite obstruction: two bits; one sealed bit

The record contains two independent bit positions in the test law, and the later query selects either. Take uniform independent \(X,I\) for the lower bound; the policy must still work on every fixed \(x,i\). For any deterministic two-cell partition of the four records, a Bayes decoder makes at least two mistakes among the eight uniformly weighted pairs (i.e. mean ordinary fallback error at least \(1/4\)). One argument: the two coordinate majorities within a cell define one representative vertex, and the summed Hamming distance to two closest possible representatives over all four vertices is at least two. Revealing the shared code index does not reveal \(X\).

The decoder can always use a posterior majority as fallback. Its conditional error \(b\) is at most \(1/2\). With mean attempted rate \(s\), \(\mathbb E[b z]\le s/2\) and \(\mathbb E[b z]\le\mathbb E b\). These inequalities give
\[
\boxed{F^{2,1}_q(s)=\frac14-\frac q2\min(s,1/2).}
\]
For achievability, store a uniformly chosen coordinate and answer it exactly; request on an omitted coordinate with probability \(\min(1,2s)\), keeping a fair guess if the read erases. Its result and frequency are pointwise identical for each \(x,i\); no minimax interchange is needed. At \(q=1/2,\ s=1\), the actual optimum is \(1/8\), strictly above \(F^{2,1}_1(qs)=0\). The [exact certificate](robust_certificate.py) enumerates all 4,096 deterministic encoder, fallback and request tables, reproducing the lower hull at five rational \(q\)'s.

## 3. Larger records: the permanent error floor

Let \(X\in\{0,1\}^n\), query an arbitrary late coordinate, and seal \(B=\lfloor nR\rfloor\) bits. At fixed \(R,s,q\), the large-\(n\) limit is
\[
\boxed{\displaystyle
\lim_n F_q^{n,B}(s)=
\min_{0\le d_0,d_1\le1/2}
\big\{(1-s)d_0+(1-q)s d_1:
 (1-s)(1-h_2(d_0))+s(1-h_2(d_1))\le R\big\}.}
\]
Here \(h_2\) is binary entropy, \(d_0\) the distortion for unattempted positions, and \(d_1\) for attempted positions on an erasure. Limits for the full online problem use the long-time limit at each fixed packet size first. This expression treats reliable and unreliable attempts differently even when average success counts match.

**Converse.** At the uniform independent input/index prior, take posterior-majority fallback, using the retained code choice and label. Let \(b_i\in[0,1/2]\) be the conditional minority probability for bit \(i\). Request choice is known given the label, query and independent decoding coins. It cannot depend on the unknown bit after conditioning. If its mean rate is below \(s\), fill to \(s\) by additional requests; this weakly improves loss and does not send new information before the seal. Entropy subadditivity yields \(B/n\ge1-\mathbb E[h_2(b_i)]\) averaged over the uniform index. By concavity of \(h_2\), group the expectation by planned attempt status, of probabilities \(1-s,s\), to obtain the stated constraint with conditional average distortions \(d_0,d_1\). This gives the lower bound for all randomized encoders and all source-dependent choices of attempt.

**Achievability.** Designate \(\lfloor sn\rfloor\) relative positions as attempted and the rest as unattempted. Use independently chosen Hamming covering codebooks on short blocks of each subset, of size \(\ell=\lfloor\log_2 n\rfloor\), with distortion bounds \(d_1,d_0\) respectively. A Hamming ball of radius \(\lfloor d\ell\rfloor\) covers fraction \(\mathrm{Vol}/2^\ell\). Random independent centers with count \(\lceil(\ell\ln2+1)2^\ell/\mathrm{Vol}\rceil\) cover by a union bound, so bits per input position are \(1-h_2(d)+o(1)\) at fixed interior \(d\). Store short unfinished blocks raw, use exact storage at \(d=0\) and a fair guess if \(d=1/2\) and no code is used. A uniform cyclic shift of the full record and a short shared XOR dither per coding block type make errors and attempts pointwise bounded in expectation for each fixed \(x,i\). To check this, the cyclic shift makes the relative queried position uniform, and for each relative position the block after dithering is uniform independent of its original content. The averaged cover distortion in each group is then the Hamming bound. The same short dither may be reused within a group; there is one late query per packet. The shift and dither take \(O(\log n)\) additional persistent bits, not an uncharged random tape. Slack in distortion absorbs rate rounding and the limit removes it. At \(R=0\) use an empty code and symmetric guesses; at \(R=1\) store the full record. The robust online result counts all other persistent state separately as well.

Consequently
\[
\lim_n F_q^{n,B}(s)\ge (1-q)\,h_2^{-1}(1-R),
\]
with equality at \(s=1\). For \(q<1\) and any \(R<1\) this floor is positive. By contrast the perfect-read asymptotic curve can be zero at \(qs\ge 1-R\). For example \(R=1/2,q=1/2,s=1\) gives a positive lower bound, in opposition to the equivalent-perfect-dose prediction. This is the information that must still be carried **before** a paid but fallible experiment. It does not constrain a system allowed to repeat arbitrarily within a query or to reopen the raw packet archive.

## 4. Why a marginal yield is insufficient

A separate exact arithmetic control fixes 1,024 paid attempts, 512 truthful receipts, 512 would-be fallback errors and no false certificates. If the truthful attempts all repaired errors, actual error is zero. If the truthful attempts all duplicated already-correct fallbacks, actual error is 512. An average-\(q=1/2\) substitution predicts 256 in both. One pair differs only in which attempts give valid evidence. These fixed ledgers need not be stochastic channel models: they demonstrate non-identifiability from the stated marginals. The online theorem records an exact signed weighted shortfall against that model, and it recovers a stochastic bound only with an explicit conditional reliability premise.

Related work includes [Permuter and Weissman, action-dependent side information](https://doi.org/10.1109/TIT.2011.2145510), classical [Shannon fidelity criteria](https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf), and [random access bounds](https://www.math.uwaterloo.ca/~anayak/papers/Nayak99b.pdf). They supply standard coding ingredients and an established context for costly observations. The explicit comparison here concerns this charged one-query packet protocol and its integration with a hard prefix account, not a literature-priority claim.
