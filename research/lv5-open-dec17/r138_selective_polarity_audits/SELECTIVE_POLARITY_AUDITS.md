# R138｜用一次可信极性验收，究竟能省多少封存？
## Fixed model, legal order and costs
Use R137's independent fair signs A_i,B_i as early comparator payloads; decode
one stream after the seal. Receiver A only receives analog tickets about
the opposite B signs, receiver B only its own tickets about A. Write the
opposite stream in either receiver as D_i=sgn(X_i), X_i iid standard normal.
A public, ordered superblock of m roots is partitioned into known groups
G_1,…,G_g (e.g. known coherence windows), with independent fair hidden
S_j∈{−1,+1}, one polarity shared across each group. A contracted opposite
ticket per root is U_i=S_j(ρ X_i+sqrt(1−ρ²)N_i) for i∈G_j, 0<ρ<1,
independent standard N_i. No original magnitude was stored by the encoder.
Groups and superblock boundaries are known exogenous metadata, not payload;
different independent superblocks draw fresh signs and X,N.

At late time, once a receiver has all **m paid ordinary tickets** of its own
superblock, it can buy at most K trusted electronic-model tags, each giving
the *true matched historical* polarity of one chosen group. Such recall is
an explicit experimental primitive; if the original polarity cannot be
verified later, this model's upper bound is inapplicable. Candidate group
size, phase boundary and original provenance are not inferred from U's
marginals; no free repeat produces a trusted tag. Restrict the tag selector
to U and prior bought tag outcomes, not the archive M, the requested true
signs, or the other receiver's tickets. This avoids an archive-dependent
side channel whose rate would need a different converse. A policy can wait
until side-ticket close; this is not a guarantee for immediate per-root answers.
Cost ledger: m ordinary pilots, ≤K additional tags, known group manifest,
separate query/selection record, transient buffer and seal rate. Two modes
never pool those purchases. Decoder gets its own tag transcript, not an
instruction with concealed payload.

## Exact optimal selective audit under a known law
For a realized ticket u set
    h_i(u_i)=h₂(Φ(ρ u_i/sqrt(1−ρ²))),
    I_j(u_j)=I(S_j; D_{G_j} | U_{G_j}=u_j).
The bits of uncertainty in a group conditioned on polarity and tickets are
Σ h_i(u_i), since the Gaussian posterior is independent across roots and the
entropy is unchanged by a common sign flip. Importantly U as an entire
vector is iid standard normal **independent of S**: every conditional law
of U given the signs S is the same symmetric product. Given U=u, each
audit choice is a deterministic function of u, known independent coins and
previously revealed S; conditioning on the transcript leaves all unaudited
group signs independent fair. Each group error is conditionally independent
of other groups (given its own u and tag if any). Hence conditional entropy
given u and the transcript is precisely
    Σ_i h_i(u_i) + Σ_{j unaudited} I_j(u_j).
The mutual information term ranges in [0,1] **per group, not per record**.
For each realized u, spending the K tickets on the K largest I_j(u_j)
minimizes remaining entropy. Choosing a later audit based on previous tag
signs cannot improve this bound: they contain no information about any
other group's unknown S. This conclusion holds for expected entropy and a
hard audit count at this timing, not for model-unknown adaptive qualification
or low-delay streaming inside an unfinished group.

For symmetry both modes have the same optimal normalized conditional side
entropy
    h_eff = ( E[Σ_i h_i + Σ of unaudited smallest I_j] ) / m.
The exact common archive rate for vanishing requested-signed-bit block error
over independent superblocks is **1+h_eff** bits/root. If legal mode contracts
differ, use 1+max(h_eff,A,h_eff,B) with each receiver's own cap and audit rule.
Converse for any joint archive and any side-only audit selector: give the
verifier only (M, legal opposite side transcript). Once it recovers its
requested A stream, it can emulate the other receiver's side transcript
using the known conditional law given these recovered A signs: draw the latent
magnitudes conditional on the signs, sign groups and instrument noises
independently from the B stream, run the other receiver's side-only selector.
This is a mathematical synthesis, not a second physical ticket. Conditional
on true A that distribution is independent of B and the first receiver's side
transcript. Union-bound decoder failures, then Fano lower bounds archive
rate by H(A,B|side transcript) per root. For achievability, a single fixed
random binning code of both signs above the maximum corresponding conditional
entropy decodes at both receipts using their own side, without pooling;
see [Slepian–Wolf](https://doi.org/10.1109/TIT.1973.1055037) and
[complementary delivery](https://arxiv.org/abs/0802.1567). This is an application
of those ingredients, not a new general multi-decoder theorem.

A fixed selector with known group lengths but no analog influence ranks
E I_j. In the iid within-group model this increases with length:
I(S;D^l,U^l)=I(S;D^l|U^l) and adding observations cannot decrease information.
Actual grouping qualification and selector computation are separate:
evaluating I_j can enumerate 2^L opposite sign sequences in a group of length
L, so no uniform efficient implementation is implied. One possible staged
finite implementation buffers m quantized analog confidence values, scores
groups after close and keeps K selected IDs (up to K·ceil(log₂ g) bits plus
count and order/control), measured tag bits and decoder scratch; known
group manifests and lookup tables are installed and explicitly separate
ledgers. Finite side ADC precision achieves an arbitrarily close entropy
using convergence of finite-grid conditional probabilities on the fixed
finite binary payload. Selector changes at ties can be fixed deterministically;
an approximation within ε for each score and ranking loses at most twice
Kε in the entropy per superblock. No free raw decoder lookup.

## Why an effective independent sign-error model fails
Without audits, every single-root U marginal is standard Gaussian and carries
zero information about the opposite **sign** when S_j is fair. Yet
    1+h(ρ) ≤ R_no_tags ≤ 1+h(ρ)+g/m,
where h(ρ)=E h_i and the upper can be capped at 2.
For one coherent block, unknown polarity costs at most one total seal bit,
so the excess is O(1/m), even though classifying each marginal as an
independent fair polarity flip would prescribe rate 2. For ρ>0, h(ρ)<1,
so that prediction can be separated by a constant. If the sign actually
resets every root and no tags are bought, 2 is the correct answer. With
selective audit even independent polarity can benefit from buying tags
where the noisy ticket magnitude is strongest. For equal two groups with one
root each, I(U)=1−h₂(Φ(ρU/sqrt(1−ρ²))) strictly increases with |U|;
top-1 has residue E min(I(U1),I(U2))<E I(U1) for 0<ρ<1. Thus it is not
only a clever averaging over fixed calendar audits.

Exact reliability-flag control (finite alternative, not physical):
a ticket reports a strong/absent flag, independent fair; strong reports
S_j D_i exactly, absent provides no sign. Conditioned on tag, opposite
entropy = #absent; I_j=1 if any strong in group, else 0. If Z counts groups
with any strong, optimized residual is E[(Z−K)_+], with independent group
indicators of probabilities 1−2^−L_j. For two equal groups and K=1,
fixed scheduling leaves one expected penalty 1−2^−L; adaptive penalty is
(1−2^−L)². L=1 thus gives common rates 7/4 vs 13/8; L=2 gives 27/16
vs 105/64. Same pilots, audit tag counts and source, but different timing
of selection. The strong flag certifies its channel type in this fixture;
it does not itself reveal D or S.

## Unknown grouping: exact spent-truth qualification, separate from seal rate
Before committing a deployed archive, declare qualification candidates:
H_G one fair polarity per known candidate group; H_R fresh independent
fair polarity per root. Buy true polarity at selected distinct positions in
fresh qualification groups of maximum size L. Raw unlabeled U pilot vectors
do not help this particular discovery policy: their entire Gaussian product
law is the same for every S pattern. Do not reveal opposite sign labels
during qualification unless separately paying for a different experiment.
An exact repeated tag at a position produces the same latent value and adds
no second qualification observation; count distinct valid audit positions.
Qualification groups and deployment groups are independent. No historical
profile is retested on production outputs with the same source root.

For any causal qualification selector (including side-only pilot observation
and private coins), on a compatible audit transcript the likelihood ratio
H_G/H_R is exactly 2^(k−r), where k is distinct audited positions and r is
distinct touched groups. First tag of a group is fair under both; each
additional within-group compatible tag has probabilities 1 vs 1/2.
Incompatible transcripts have H_G probability zero. Thus with total hard cap
K≥1 and max group size L, every rule that certifies grouped law with
probability ≥1−α when grouped has reset false-certification at least
    (1−α)·2^(−K+ceil(K/L)).
Indeed r≥ceil(k/L) and k−ceil(k/L) is nondecreasing in k; marginalize the
likelihood bound over its grouped declaration set. When enough fresh groups
of length L exist, pack K distinct audit positions into the minimum number
ceil(K/L) of groups; then certify grouped iff all within-group tags agree.
This attains the bound for α=0, or additionally use independent coin to
withhold with probability α for exact tradeoff. These audited truth bits
are paid **once** to learn a profile; the ongoing budget K in an independent
production superblock is a distinct variable and not credited by qualification.
A later arbitrary group-to-reset switch is invisible in prior qualification,
and an irreversible seal below current side entropy cannot be rescued by
claiming historical qualification. Exact binary qualification assumes true
trusted tags, not weak signs or a noisy device thermometer. No real signal,
model, hardware, energy or deployment experiment was run.
