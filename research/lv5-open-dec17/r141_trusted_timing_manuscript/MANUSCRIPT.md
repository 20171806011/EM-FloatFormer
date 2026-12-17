# Timing of Trusted Evidence Under Irreversible Memory
### Exact finite models for crossed reference, drift, and selective calibration
**Abstract.** A representation chosen before a task and its reference are
known may need different resources from one chosen after calibration. We
separate (i) prospective certified information, (ii) paid reference
verification after sealing, and (iii) persistent payload state. In a finite
crossed-reference model with a late affine change, we prove a joint zero-error
archive–audit converse against nonlinear archives and adaptive auditing.
When the change may overwrite either half of a calibrated reference, nonlinear
pre-certificates cannot beat an exact two-for-one worst-case exchange. In a
distinct binary noisy model we give an exact single-seal timing law; then we
construct a block archive that refutes treating that law as a per-symbol-rate
theorem. An independently scored diagnostic identifies when reference-source
selection, not the phase abstraction, explains identical observed outputs.
Results are operational for the declared finite interfaces, not universal
resource bounds or evidence about measured waveforms.

**中文摘要。** 我们把封存前可信知识、封存后付费补测与持久记忆分开。未知哪半
参考会被覆盖时，事先知道其中一半，未必节省任何存储；定理给出可达的最坏情形
换算。正噪声下的单记录一位定理则不能照搬到分块码，我们给出明确反例。最后用
同根独立真值区分错读来源与相位抽象失效。全文为有限模型和合成复核，未采集 I/Q。

## 1. Contract and position
Write A,B for two payload streams, M for one common archive, h for preseal
payload-independent metadata, c for late mode, P/z for reference nuisance,
U for opposite-stream ticket, W for a noisy phase audit, K for a hard count
of exact audits where used. A late decoder receives only its lawful U and
audits; it must recover the requested A or B. The task and current reference
mode are revealed after sealing unless explicitly preannounced. No free raw
rewind, source truth, counterpart's ticket, or unlabeled phase tag. Charge
pre-metadata, paid reads, archive and time/working state separately. We use
worst-case zero error over finite symbols in §2; expected squared or bit error
with declared stochastic law in later sections. They are distinct contracts.

Complementary delivery ([Kuzuoka, Kimura and Uyematsu](https://arxiv.org/abs/0802.1567))
explains why coding two requested payloads can be cheaper than two independent
archives when the opposite message is already available. Classical
[Slepian–Wolf](https://doi.org/10.1109/TIT.1973.1055037) and
[Heegard–Berger](https://doi.org/10.1109/TIT.1985.1057103) handle side
information and receiver differences. Our bounded contribution is not those
coding ingredients: the availability and utility of the opposite ticket
change with **certification timing, a late declared drift family, and separately
paid historical audits**. No universal many-decoder rate-distortion region is
claimed.

## 2. Main theorem: pre-certificates and post-seal audits do different jobs
Let A,B∈F_Q^m. For a fixed early certificate h, each late case c specifies
visible positions V_c, an affine legal mask space z_c+W_c, and whose hidden
stream is requested. Receiver A's ticket is B_{V_c}+z_{V_c}; receiver B
has its own reversed contract. Each of K exact audited replies is one
coordinate of the phase in that case; choice may adapt to the current archive,
visible ticket and prior replies. Assume each receiver has a legal case for this
h, supports all payloads, and that case metadata does not carry payload.
Write e_c=m−|V_c| and r_c=dim(proj_{V_c} W_c).

**Theorem 1.** The common zero-error archive requires exactly
    m + max_c [e_c + max(0,r_c−K)]
field words, attainable by a common linear archive over sufficiently large
F_Q, and a converse for arbitrary nonlinear and adaptive strategies.

**Proof.** Fix h,c and independent uniform payloads and masks in this
legal affine family. Conditioned on one visible ticket, the joint uncertainty
of A,B is m+e_c+r_c field words. After recovering A, a mathematical verifier
with (A,M) can simulate *one legal counterpart transcript* using A as the
opposite payload and any compatible phase. Its outputs are deterministic
functions of what the verifier already knows; this is not access to another
physical ticket. Exact correctness then gives B. Thus the first archive plus
its padded K-word audit-answer transcript supplies at least m+e_c+r_c−K
words; adaptive addresses generated from the already known transcript cannot
inject more information. Even perfect granted phase leaves e_c erased
opposite positions and the requested m positions, giving m+e_c. Fixing coins
is legitimate for a zero-error finite input family. For any non-affine
legal family the same lower uses log_Q cardinality of its visible phase
projection in place of r_c (choose the proof's prior uniform on distinct masks).

For achievability each c buys up to K independent visible coordinate pivots
of W_c, leaving an affine uncertainty space for its opposite payload of
dimension d_c=e_c+(r_c−K)_+. Fix one k×m matrix H injective on the resulting
residual linear spaces, k=max d_c. Over F_Q, a random H fails for one
residual space with probability at most 1/(Q−1) by union-bounding its
one-dimensional subspaces; Q−1>#cases suffices. Seal (A+B,HB). To obtain A,
recover B from its affine ticket class and HB; to obtain B compute
HA=H(A+B)−HB and invert the opposite case. The code chooses no late phase
until the label is given and does not buy both sides. Matrix installation,
addresses, audit transmission and solve scratch are not included in “archive
words.” ■

**Exact overwrite corollary.** Let m=2t with old phase in two t-word halves;
h may be *any* payload-independent certificate of at most b field words
about that old phase, available to both encoder and receiver. After sealing
an adversary can overwrite either half; c tells which. With full visible
masked ticket, the exact worst archive size over any field is
    m + (m−floor(b/2)−K)_+ .
If the half-to-be-overwritten is disclosed before even issuing the same
size certificate, the optimum is
    m + (max(t,m−b)−K)_+ .
Indeed some certificate fiber S has |S|≥Q^(m−b). The two half-projections'
sizes multiply to at least |S|. An overwrite therefore makes at least one
legal mask family have size at least Q^(t+(m−b)/2), proving the rounded
bound including nonlinear certificates. When c is already known, the
unaffected projection of a largest fiber has size at least
max(1,Q^(t−b)). Report floor(b/2) old words from each half in the late case,
or concentrate certified words in the surviving half in the early case.
The two remaining coordinate uncertainty spaces admit a common injective H
over every field: give independent rows to their intersection and pair
exclusive coordinates in two spaces on remaining rows. For t=1,K=0,
either individual early certificate alone has zero worst-case benefit; both
together save one word. This is a concrete failure of diminishing returns,
not an assertion about submodularity of average Gaussian observations.
Knowing which half is safer **after** certification does not let one
retroactively move the spent certificate to that half.

## 3. Where the trusted certificate comes from
A qualification result is not a production reference. Two relevant
scoped results establish this distinction.

- **Identifying persistence (Gaussian calibration).** Each fresh root's
  standardized pair (Y,U) is normal with correlation θρ, nuisance-only U,
  where θ is either one fixed unknown sign across roots or an independently
  redrawn fair sign each root. Under a fair prior on the stable sign, an
  entire single matched root has exactly the reset mixture distribution;
  unmatched single-channel roots are uninformative in every world. Correlation
  of paired sign-products identifies persistence: their means are ±(2/π)
  arcsinρ versus 0; Hoeffding yields O(ρ⁻² log(1/δ)) matched independent
  roots. A matching KL lower for 0<ρ≤1/2 follows from
  D(P_+||(P_++P_−)/2)≤ρ²/(1−ρ²) and testing the declaration event.
  Matching chosen before opening each root is required. In R136 this
  determination genuinely changes which legal one-bit comparator has lower
  deployed signed error. A qualification log cannot predict arbitrary drift
  after the last audited root.
- **Selective historical tags (grouped polarity).** In a known grouped
  model a fair independent hidden sign S_g applies to every opposite ticket
  in group g. Ticket vector U itself is independent of S. A tag returns one
  true historical S_g, possibly selected after seeing its own U tickets,
  not archive contents. Conditioned on U and known tags, unaudited groups
  are independent, each contributes additional entropy
  I_g(U)=I(S_g;opposite signs in g|U_g)≤1 bit beyond its known-polarity
  conditional entropy. Therefore buying the K largest I_g after ticket close
  exactly minimizes remaining entropy; tag outcomes cannot improve that
  ranking under independent groups. A common bin decodes with either
  legal side contract at rate 1+max(mode conditional entropies per record),
  by the opposite-decoder simulation on truly recovered signs and standard
  binning. A wrong per-record-reset approximation can demand 2 bits/root
  despite identical individual marginals, while unknown coherent polarity
  costs only one extra bit per group. This is separate from spending true
  tags to learn the grouped law: for K distinct qualification tags,
  groups max length L and grouped false withholding at most α, the
  best reset false-certification is (1−α)·2^(−K+ceil(K/L)) when quota can
  pack size-L groups. Each compatible within-group repeated independent
  position doubles likelihood; arbitrary past-adaptive allocations cannot
  use fewer than ceil(K/L) distinct groups. Testing requires independent
  histories and exactly trusted matched tags; production tags still cost.

## 4. Positive noise: exact one-shot result, and a block counterexample
Let A,B be independent fair bits, late side U=opposite bit xor P, with
P independent of payload given context H=h. One optional paid noisy flag
W=P xor Bernoulli(ε); context supplied either before a **single one-shot**
archive bit or only after sealing. Both protocols get the same H before
decoding, and no other payload or phase evidence. Write δ_h for the post-seal
MAP phase error given H,W, averaged over W at h. A fixed BSC tag gives
δ_h=min(p_h,ε) for p_h=P(P=1|H=h)≤1/2. Both late tasks have identical
cost and are evaluated by separate expected sign error.

**Theorem 2.** Exact best one-shot worst-task risks:
    early-H: E_h min(δ_h,1/4),
    late-H:  min(E_h δ_h,1/4).
Two payload bits are sufficient for zero without an audit.

**Proof.** A deterministic binary archive is a constant, copy, parity,
or singleton/complement. Constants give .5 error both tasks; copies give
(0,.5) or (.5,0). XOR has δ_h on both tasks. For singleton M=1 iff A=B=1,
on M=0 the more likely desired bit is zero whatever paid opposite-sign
confidence, and its average error is 1/4; same for the other task.
Average of these two risks lower bounds the max, and even revealing independent
encoder/decoder coins cannot improve the optimum over these maps. Early H
can choose the best symmetric map at each h, late H can only choose the map
independently of h. At p_h∈{1/16,3/8} equally, with no audit this gives
5/32 versus 7/32; a weak ε=3/10 tag yields 5/32 versus 29/160, a stronger
ε=1/8 yields 3/32 either way. This separates quality from timing without
comparing different root laws. ■

**Adversarial refutation of a block interpretation.** Those minima do
**not** extend from “one bit before the next root” to “rate 1 over a later
block,” even if the mode stays fixed across the whole block. In a block of
four, seal two bits per source: majority of its first three entries and its
exact fourth entry. Four stored bits total, no H or phase ticket needed.
For either mode reproduce three copies of its majority then the fourth.
A fair triple has one mistake with probability 3/4 and otherwise none.
Hence mean bit risk is 3/16 < 7/32. If baseline mandates an opposite read,
read and ignore it; no additional side observations are needed. The four-root
codec waits for all four and needs transient majority counters, so this
comparison does not invalidate the per-root deadline theorem.

Even the early 5/32 is not a block converse: at m=64 use separate
32-bit indexes into a Hamming random covering code for each sign stream.
For any fixed input, a uniform candidate is within distance 9 with
probability V/2^64, V=Σ_{i≤9} C(64,i)=32,671,244,073. For 2^32 candidates
the probability of no hit is ≤exp(−V/2^32)<exp(−7)<1/1000. Therefore a
deterministic installed-code **existence** bound is 9/64+1/1000<5/32 for
each stream (the same fixed code can be reused by the two independent
uniform streams). This is not an evaluated codebook, economical installation
or negligible working buffer. Asymptotically the same Hamming ball argument
gives h₂^−1(1/2)≈.11003 at rate 1 by separate source codes. It does not show
whether the optimal **early-vs-late** block frontiers themselves coincide.

**Scoped block lower, without lossy simulation.** For iid roots and stationary
side law conditional on H, let Q_B=(U_B,H,W_B) and Q_A similarly. Let R be
common bits/root, and D_A,D_B mean bit errors≤1/2. Set
h_eff=H(P|H,W) (or omit W). Independence gives
H(A^m,B^m|Q_B^m)=m(1+h_eff), whether H is supplied before or after seal.
Receiver A's actual predictor bounds H(A^m|M,Q_B^m)≤m h₂(D_A). For the other
term, condition on **true** A^m,H^m in the entropy proof, not a decoded
approximation. Given them, the counterpart side law carries no information
about B^m beyond (M,A^m,H^m) because it depends only on A^m,H^m and a
payload-independent nuisance. Thus
    H(B^m|M,A^m,Q_B^m) ≤ H(B^m|M,A^m,H^m)
                        ≤ H(B^m|M,Q_A^m) ≤ m h₂(D_B).
This is a mathematical conditioning argument (side not pooled). Therefore
    R ≥ 1+h_eff−h₂(D_A)−h₂(D_B).
The bound is valid when early code can depend on legitimately supplied H;
it fails as a proof strategy if paid control output itself depends on archive
or target and no longer satisfies conditional independence. It recovers
the classical crossed lossless bound at D_A=D_B=0 but does not claim
sharpness in positive-risk blocks. The timing gap at optimal block
rate, arbitrary feedback-selected context, and worst realized-root tails
are open in this draft.

## 5. Paired adversarial refutation and real admission gate
In R140 two paired faults make observed U and consequent outputs identical
root-by-root. One selects the wrong opposite root B' and has valid
U=B' xor P relative to the actually used source; another selects correct
B but an invalid phase abstraction produces U=B xor P xor (B xor B').
The bare trace, any ensuing output, and pooled 1/2 errors cannot distinguish
these worlds. Independent source lineage and a private check of
U xor B_selected xor P discriminate the controlled faults. Correct-value
coincidences do not prove lineage; without the trusted variables use
NO_COVERAGE, not causal attribution. This is a necessary falsifier to include
before inferring what component to retrain or replace.

**Minimum prospective offline admission (not executed).** Require fresh held-out
same-root I/Q pairs with instrument-independent target truth, actual selected
source IDs, separately matched phase/timing marks, and access to one frozen
sealed state per root without replaying discarded raw inputs. Preregister
the signed projection, permitted reference-mode change, and paid read/pilot
caps, and do not tune on blind roots. Use both valid known reference
transforms and wrong-root/stale/off-grid controls; validate algebra against
the actual source *before* ascribing task error to the archive or native
inference. Check conditional reset and relative phase behavior, not just
equal marginals. Positive noise acceptance should use independently refreshed
root counts, uncertainty and predeclared abstention. Calibration/data access,
clock, working memory, installed code, source truth, physical energy and
inference cost are not collapsed into one score. No physical, native, I/Q,
training or deployment claim is made.

## Reproduction and lineage
Run `python3 reproduce.py | cmp - expected.json` in this packet.
It independently evaluates the one-shot error identities by finite
Boolean classification, exact block construction by exhaustive fair
sources, integer existence proof, and width and diagnostic countercontrols.
The main proofs are analytic; this replays scoped witnesses, not all finite
state controllers or theorem verification in a proof assistant.
Source reports, each frozen separately:
[R136 qualification](https://github.com/20171806011/EM-FloatFormer/commit/41ee631e696e0c372e14135fb1e5b5cc44db9e32),
[R137 crossed private tickets](https://github.com/20171806011/EM-FloatFormer/commit/c3fcb0dc3440d2c301257f197f1c849436ed2030),
[R138 selective tags](https://github.com/20171806011/EM-FloatFormer/commit/2845ba760ddecee1e9adb01ef867e05636deba3d),
[R139 overwrite frontier](https://github.com/20171806011/EM-FloatFormer/commit/33ccce832561d4b0898c93dde4f084ea6f4f265d),
[R140 positive-noise paired benchmark](https://github.com/20171806011/EM-FloatFormer/commit/f4d4e8be189c5f4c06887d85196d2a9be3c1557a).
