# R143｜付费读数完全相同，早知道哪些会擦除仍能省掉分块封存
## Identical invoices, different disclosure time
Each block contains m signs A and B, 2m independent fair bits, and a
random mask G ⊂ {1,…,m}, uniform over sets of exactly k coordinates, independent
of signs. Let γ=k/m, 0<γ<1 (rational along asymptotic block sizes). One
fixed late mode wants the whole A block or the whole B block. Every
requested root has one paid opposite ticket attempt. Mode A receives
B_i exactly for i∈G and an erasure flag otherwise; mode B gets the analogous
A_G and erasures. No pooling across the two modes, no extra recalls,
no source rewind. Both receivers know G (e.g. via ordinary ticket flags).
The **early** encoder gets exactly the same G before sealing a common archive;
the **late** encoder does not get it until after irreversibly sealing, so M
is independent of G jointly with the two payloads and independent coins.
Pay the same one mask message (up to ceil(log₂ binom(m,k)) bits if sent as
a separate rank), and the same m opposite ticket attempts; the only changed
information resource is time of supply to the encoder. This is an exogenous,
precommitted validity pattern, not permission to infer future signal quality
from an arbitrary hidden process. Physical placement needs either a public
timed flag stream or space for its mask; both are explicit.

Mean 0–1 error is constrained separately **within good and erased
positions**, averaged over this source law, mask and codec randomness,
in each mode. Latent payload error bounds are d_g,d_b∈[0,1/2].
The receiver must issue estimates on both strata, unless d_b=1/2, where
a data-free guess satisfies the looser requirement. As an optional genuine
positive noise task, score T^A_i=A_i xor Z_i and T^B_i=B_i xor Z'_i for
independent Bernoulli(κ) flips, κ<1/2, never observed by any controller.
This gives scored errors κ+(1−2κ)d_g and κ+(1−2κ)d_b exactly because the
hidden label noise is independent even conditioned on all legal data. This
explicit target-noise model is not a statement about noisy analog side reads.
For κ=0 it is the direct signal-sign task. Error is per-stratum mean, NOT
simultaneous recovery of every realized coordinate unless its distortion
bound is zero. Late mode is fixed within each block, not data-dependent.

## Exact early optimum and late separation
Define r(d)=1−h₂(d). The asymptotic early archive optimum (bits/source root)
is exactly
    R_early = γ r(d_g) + 2(1−γ) r(d_b).
The late optimum obeys
    R_late ≥ max{R_early, r(d_g)}.
When d_b=1/2, the late lower is attained, so both early and late optima are
exact for every d_g and γ. This is a positive-noise, nontrivial endpoint:
γ fraction of roots must be recovered to user-specified accuracy using
actual paid opposite readings, and γ is the exact early/late rate ratio.
Moreover a **strict separation persists when every erased record must
be estimated strictly better than chance**. At γ=1/2, d_g=1/16, d_b=1/4,
    R_early = 0.520076842…  <  0.662709933… ≤ R_late.
We do not assert the exact late optimum at the interior example. For d_g≤d_b,
one independent-of-mask late upper is min{2 r(d_g), r(d_g)+2r(d_b)}:
either encode both streams directly at d_g or keep a full-stream parity
description at d_g for good and two coarse descriptions at d_b for erased
positions. Redundant labels are truly stored and installed rather than
asserted available for free.

### Proof, including arbitrary nonlinear and shared-random archives
Work conditional on independent shared coins if any, and H=G. By symmetry
it suffices to use ordinary entropy for signs. Receiver A gets (M,B_G,G).
Its two per-stratum conditional entropies are bounded by k h₂(d_g) and
(m−k)h₂(d_b) from binary reconstruction entropy and Jensen over coordinates,
masks and coins. In the converse give true A_G (NOT a lossy estimate) to
the counterpart entropy calculation. Decoder B's legitimate inputs then are
precisely reproducible along with M,G; it achieves at most d_b on B_{G^c}.
Therefore
    H(A,B|M,B_G,G)
    ≤ k h₂(d_g)+(m−k)h₂(d_b)+H(B_{G^c}|M,A_G,G)
    ≤ k h₂(d_g)+2(m−k)h₂(d_b).
The first step expands by A, drops conditioning on B_G and A_{G^c} from
the remaining uncertainty, then separates A's two lists. It is neither
pooling both tickets nor synthesizing from an inaccurate reconstruction.
As H(A,B|B_G,G)=2m−k, the entropy of M must cover the difference,
even when the encoder sees G early. For the upper, process G and its
complement separately with ordinary binary rate-distortion codes. On G
keep one parity stream A_G xor B_G at distortion d_g; decoder's paid
opposite bits yield its desired bits. On the complement retain two
independent descriptions at distortion d_b, each recoverable alone.
Fixed k gives fixed sublabel positions and costs. Source coding uses
classical binary rate distortion (e.g. the Hamming balls argument in R141);
no new general many-decoder theorem claimed. Positive slack and finite block
subcodes can buffer known subsets to group bits once, freeze sublabels, and
release originals; working buffers, codebook storage, erasure flags, and
latency are counted separately from the displayed rate.

For the **late-only** converse, grant decoder A the entire opposite
stream B as a mathematical genie (not an achievable read strategy).
For each coordinate i, draw an independent synthetic mask from the public
law conditioned on i∈G, then emulate decoder A with (M,G,B_G) and read its
i-th estimate. Since the true G was independent of A,B,M and i has
inclusion probability γ, this process generates all m estimates at mean
latent error no greater than d_g. The synthetic masks may be different for
each i; this only constructs a vector of estimators, not a legal outage
pattern, and no side information about A was added. Formally their random
coins can be included as independent of A given M,B; their entropy
does not reduce H(A|M,B). Thus H(A|M,B)≤m h₂(d_g), and as A is fair
independent of B, R_late≥r(d_g). This fails if the late mask is correlated
with source/encoder state, or if the encoder already knew it. At d_b=1/2
a fixed code of the full parity A xor B at distortion d_g attains r(d_g):
on G use the paid opposite signs, elsewhere output an agreed constant.
Adding independent scored-target noise preserves the exact bounds after
the linear score reparameterization above, not by claiming noiseless records.
For d_b<1/2 the same simulation gives a lower, not the full joint optimum.

### Finite strict witness, no large code required
Take m=16,k=8, κ=1/32. Demand scored errors 1/32 on G and 17/64 on G^c,
equivalent to latent d_g=0 and d_b=1/4. Early keep eight good parity bits.
For the eight bad coordinates of each stream, store two majorities of
disjoint triples, the seventh bad sign exactly, no eighth sign (default 0).
The expected total mistakes in the eight bad bits are 2·(3/4)+0+1/2=2,
so the scored metrics meet their budgets. Total archive 8+3+3=14 bits.
At late sealing every code with same target scores requires ≥16 bits,
independent of workspace and even if both scorers are allowed any randomized
codec. This lower follows from the finite late converse with d_g=0, not
an asymptotic approximation. The early explicit implementation can operate
in order of arriving good/bad sites; each pending triple needs only a
counter, an agreed clock and current flags. Both consume their own m
paid opposite attempts and the same declared mask index. Unknown late mask
cannot be treated as an extra preseal storage field. The finite early 14
is an achievable witness, not a tight finite minimum given the .25 bad
allowance.

## Barrier and evidence conditions
The gap is not explained by having more ordinary reads, different true
Gaussian noise, or a different collection of tasks. It arises because
positive-rate high-fidelity sites are random at late encode, yet can be
excluded or allocated specifically when the same flag arrives before seal.
Unlike R142's lossy joint-code bound, one endpoint has matching converses;
unlike the R140 one-record comparison, the late lower remains valid for
arbitrary joint block archives. A single pooled mean error constraint without
separate good/erased requirements gives a different problem, where an algorithm
may trade the two strata; neither the lower’s d_g nor the exact early formula
should be imported as though the targets were automatically separated.
Likewise unlabeled noise replacing visible erasure and endogenous requested
masks are not covered. A possible engineering test would require an independently
set matched mask and held-out known signs, equal paid attempts, source/root
lineage, and preregistered stratum error bars; it would first test whether
“good” really gives the opposite sign and an “erased” read really is
uninformative, not infer either from a waveform marginal. This packet runs
no actual sensor, I/Q or native model and prices no energy.

Replay `python3 audit.py | cmp - audit.json`: exact rational calculations
of finite Hamming risk, small late conflict witness, and entropy enclosures.
Earlier foundations [Slepian–Wolf](https://doi.org/10.1109/TIT.1973.1055037)
and [complementary delivery](https://arxiv.org/abs/0802.1567) concerns
decoders' side data; the claim here is changing flag arrival at an already
stipulated encoder while paying the same opposite tickets and scoring both
strata.
