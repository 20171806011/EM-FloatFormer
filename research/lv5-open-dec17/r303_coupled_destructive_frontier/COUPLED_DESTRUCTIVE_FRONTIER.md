# R303 — Coupled destructive archive frontiers

## Result and accounting

R302's single scalar fusion penalty is invalid when quality and polarity are
not authenticated. A replaces it by a multi-world risk vector, and gives
an exact asymptotic pilot/destruction comparison for a paired symmetric
subclass. B embeds the R301 routing exponent in a destructive two-bank
storage task; unlike just juxtaposing two results, the matching converse
applies to every B-bit archive, including nonlinear archives that select
the route and hedge by preserving target bits. C prices the convex hull
at a genuine persistence cut. These contracts are distinct specializations,
not a general theorem for unknown dynamics, finite working space and
unconstrained within-group noisy reads all at once.

Charge B retained payload bits; W live bits wherever explicitly bounded;
every named diagnostic/physical read; route and query address transmissions
if external; any persistent policy tag; and installed codebooks separately.
Two-bank XOR can be formed pairwise using one pending bit, with paired
arrival; arbitrary whole-bank order requires buffering. The noisy source
codes below need block workspace and installed codebooks (no constant-W
claim). Qualified public metadata is stated, not hidden inside memory.
All analysis and replay are civilian synthetic, not device, energy,
real I/Q, or host claims.

## A. Uncertified fusion, matched pilot and destructive certification

### A1. Vector replacement for R302

Use R302's banks of n fair bits, exogenous final coordinate within the
named bank, finite hard-budget control tree before coordinate delivery,
no source reread, and feedback independent of payload conditional on
world and control. At the end, a single binary ticket is a BSC(eta_w)
with eta_w in [0,1], potentially dependent on the actual state, action
and public prefix. No authenticated quality tag is supplied. An erasure
is its own public outcome. A decoder may hedge but must use the SAME
rule in all worlds compatible with a public history.

Write x for the archive MAP error of one coordinate conditional on a
message. Relative to its archive MAP sign, each deterministic binary
fusion rule has error vector equal to one of: x (ignore ticket), 1-x
(reverse archive), eta_w (follow ticket), 1-eta_w (reverse ticket).
Reverse archive is dominated. Choose a *profile* mapping each public
terminal prefix (prior to the binary ticket) to one of the three
remaining rules; on erasure use archive. Mixtures of the profiles cover
randomized decoders. For fixed control tree g, let Phi(w,g,j,x,profile)
be the resulting expected error times the indicator of requesting bank
j, averaged over public branches in world w. This keeps distinct
state/branch probabilities and never minimizes separately in each world.

Exact asymptotic risk region at a fixed early public history: take all
laws nu_j on (x,profile) satisfying sum_j E_nu[j](1-h2(x))<=lim B/n;
their risk vectors are sum_j E_nu[j] Phi(w,g,j,x,profile). Take the
upward closed convex hull over legal hard-budget trees g. Minimize the
maximum coordinate for minimax. The theorem grants independent public
randomization (C prices removing it). The same proof works with a prior:
minimize a weighted sum instead.

Proof: A typical message of a B-bit archive has probability at least
2^(-B-n*epsilon), except on total probability at most 2^(-n*epsilon).
For uniform input of dn bits, P(X=x|M=m)<=2^(-dn)/P(M=m), hence
H(X|m)>=dn-B-n*epsilon on every typical fiber. Entropy subadditivity
implies sum_{j,i}(1-h2(x_ji(m)))<=B+n*epsilon. After m and independent
coins are fixed, the control is a legal tree, and each coordinate has a
common decoder profile. Before the binary ticket the public path has
not changed its payload posterior. Apply the three-rule identity,
average over the empirical coordinate laws, then over messages.
Message probabilities given the early public history agree in all
worlds because the input law agrees and the encoder sees no world
label. Compactness, bounded loss and vanishing epsilon give the lower
region. For attainment, discretize the allocation laws, predeclare
coordinate subblocks with their profiles, and separately Hamming-code
the blocks by the Bernoulli rate-distortion theorem. A profile ignoring
the ticket has the corresponding average block distortion; following
or inverting the ticket has exactly the declared channel error in each
world. Location/format is installed, not data-bearing side metadata.
Time sharing between finite plans uses only the granted independent
public choice. Endpoints are understood by fixed-width coding limits.
This does not cover a controller that sees the binary response and
then chooses a new experiment.

Strict failure: without archive and with global silent flip w=0 or 1,
the received fair source bit has the same marginal in both worlds.
Following it is exact on one and wrong on the other. Every decoder has
sum of the two risks exactly 1; the minimax risk is 1/2. Even allowing
unbounded prior-only training on unlabelled roots cannot infer polarity.
The invalid coordinatewise minimization using the two world-wise
certified channels would predict zero.

### A2. Three exact regimes with matched pilot or destructive certification

In this submodel X is one n-bit bank, queried uniformly. A fixed hidden
W is the polarity in all tickets of this record. Intact target ticket is
X_i xor W xor E, E~Bernoulli(eta), eta<=1/2. A companion bank of m fair
pilot bits P_l is independent of X,W; P_l is known ONLY to the writer.
A paid matched pilot ticket is P_l xor W xor E_l with independent
Bernoulli(zeta) noise. Each pilot requires its own read plus its archive
bit in the construction; repeated access to one latched reply is not
fresh. The reader also has one target-read attempt. Alternatives:
1. blind: no usable pilot or qualification. Under uniform prior on W,
   the ordinary ticket is independent of X and M. Thus minimax
   asymptotic error is exactly d(R)=h2^{-1}((1-R)_+) at R=B/n, attained
   by ignoring ticket; no pilot bits are needed. A simulated wrong-root
   pilot whose mask is independent fair is equally useless.
2. paired: fix m and make those m tickets available. With B>=m and
   B/n->R, the exact asymptotic error is the lower convex envelope at R
   of f(r)= E_T min(d(r), eta+(1-2*eta)*rho(T)), r in [0,1].
   Here T is the m-bit calibrated-pilot vote vector (raw tickets xor
   their actual pilot truths) and rho(T) is the smaller posterior
   probability of W under a fair prior. For a lower bound grant all
   pilot truths free to the decoder, condition on them, and use the
   fiber entropy argument. Under the fair polarity prior the calibrated
   votes are exogenous to payload and M. Correcting the target ticket
   by the MAP polarity gives precisely the certified crossover above,
   and it is conditionally independent of payload. For attainment seal
   the m truths, then divide the remaining hard bits among predeclared
   coordinate subblocks, implementing the stated envelope. Vote-based
   decoding has equal risk for either fixed W (randomize vote ties),
   so Bayes lower bound is also minimax. A clean pilot (zeta=0) needs
   one trusted paired read and one archived truth bit; a wrong-root
   read, even with the truth bit, is not a substitute.
3. destructive certification: buy one declared action that certifies W
   but burns a fixed fraction delta of coordinate addresses (no pilot
   in this alternative). The exact asymptotic error is the minimum of
   delta*d(r0)+(1-delta)*conv[min(d(r1),eta)] under
   delta*r0+(1-delta)*r1<=R, 0<=r0,r1<=1. Apply the same conditional
   entropy bound and code the burned and retained blocks separately.
   Cutoffs and experiment prices are separate from these curves. For
   example at R=0, eta=0, buying a clean matched pilot with one charged
   archive bit gives limiting error zero, destructive certification
   gives delta/2, and blind hedging gives 1/2. Without that one bit the
   raw pilot ticket alone cannot determine W.

Finite exact fixture, n=2,B=1,eta=0: enumerate all 256 Boolean functions
of X0,X1,P and exact MAP under a fair polarity prior. Minimum errors:
blind 1/4, wrong-root 1/4, clean paired 0, paired noise 1/8 gives 1/8.
With B=0 even clean paired gives 1/2. If certification burns both targets
the minimum is 1/4. Achievers are one target literal for blind/erased,
and P itself for clean/noisy matched (xor the two replies). Their risks
are equal across W, certifying finite minimax. This is not an exact
finite optimization for arbitrary n or adaptive mixtures of the three
hardware alternatives. Nor does it claim general pilot and source coding
can always be separated when the calibration observations depend on
production payload beyond these independent pilot lanes.

## B. Destructive cross-bank recovery with genuinely adaptive routing

### B1. An exact rate and strict comparators

Two independent n-bit banks X0,X1. After sealing, the mandatory unlock
destroys a uniformly chosen bank D, and publicly reveals its identity
(D is exogenous loss metadata; pay one returned address bit if it must
be sent). Task is a uniform coordinate in that bank. A subsequently
requested helper port either reads the surviving bank at the named
coordinate or returns a marked NULL. A fair hidden bit W maps which
of two ports works, independently of banks and D. Hardware has one
helper attempt, whether it succeeds or not; a wrong port cannot be
retried. Qualification receipts do not contain payload.

Three-call instance: unlock also reads a fair switch U; buy exactly
one of two addressed diagnostic bits; then buy the one-shot helper.
Diagnostic i returns W if i=U and independent fair noise otherwise.
Everything is same-root within this declared session. Exact routing
reads U and then diagnostic U. A fixed diagnostic address, even if
chosen using archive or D before U, is right on only half the U values.
Grant it U and the diagnostic before its port choice: optimal route
hit is still exactly 3/4. This is a stronger comparator than requiring
the helper port also be open loop. No hidden test observes U before the
address choice being compared. The unlock does not deliver a second
audit vote: D's public identity is explicitly counted separately.

For adaptive routing the exact asymptotic error is d(R) with R=B/n.
Necessity: grant the entire live bank and the world to the decoder.
Since the dead bank is independent of the live bank before sealing,
H(X_D | M,X_(1-D),D)>=n-B, and binary Fano plus Jensen lower-bounds
uniform coordinate error by d(R). This covers every nonlinear encoder
and any adaptive route. Sufficiency: compress the XOR bank X0 xor X1
at rate R and recover the target by XOR with the helper's surviving
coordinate, without replaying either full bank. At R=1 the archive
holds the XOR directly, giving exact finite zero error for every input.

For the target-only interface (R302 restriction), the bank is always
gone. The exact asymptotic error is d(R/2), by H(X0,X1|M)>=2n-B and
separate equal-rate coding. A literal-subset archive cannot use the
surviving helper to infer any unarchived coordinate of the independent
dead bank; at width B its Bayes error is at least (1-B/(2n))/2 (B<=2n). For a fixed diagnostic, even allowing the
helper selection to use all received evidence, a miss occurs with
conditional probability >=1/4 for every M,D,i. Conditional on M,D,i
the miss and diagnostics are independent of payload. Thus the error
contribution on misses alone is >=(1/4)*d(R/2), by the same entropy
bound. At R=1 the two comparator lower bounds are strictly positive;
coded adaptive recovery is zero. More generally adding BSC noise
eta<=1/64 to successful helpers still gives a strict positive-error
separation at R=1: XOR returns error eta, below (1/4)*d(1/2).
For example h2(1/16)<1/2, so d(1/2)>1/16. No exact adaptive optimum
is claimed for that noisy-helper variant.

Finite n=1,B=1 independent enumeration of all 16 Boolean archives
gives exact Bayes errors 0 adaptive plus helper, 1/8 fixed diagnostic
with optimal helper choice, and 1/4 target-only. Fixed-diagnostic
route reliability is 3/4 regardless of M,D because W,U are independent
of both. Taking the best port pointwise is optimal: a hit adds side
information and the hit indicator carries no payload given M,D. One
can therefore enumerate with a marked hit of probability 3/4 and
exact MAP. The symmetric XOR achieves the fixed-diagnostic score,
with a fair independent diagnostic tie-break in the uninformative
case if a matching worst-W score is required.

### B2. R301 really transfers: exact end-to-end error exponents

Replace the two-way diagnostic with the following independent sessions
under the same W, independent of payload. The unlock still burns D;
it no longer provides U. Only subsequent diagnostics cost t physical
coordinate reads; count one unlock and one helper in both systems.
Within each diagnostic session, choose an odd m>=3. Under W=0 the
vector is uniform on {0^(m+1),1^(m+1)}. Under W=1 it is uniform over
x_1 xor ... xor x_m=0 with x_0 free. Sessions can interleave, be
revisited and stop under the same hard t. A fixed diagnostic chooses
all coordinate sets open loop; in both systems the one-shot helper
port is selected with all available diagnostic evidence. D is
independent of the diagnosis.

For a fixed set A, define d_h(A) = dim(proj_A S_h) -
dim(proj_A S_0 intersect proj_A S_1). Across independent fixed sets
the equal-prior route error is 2^(-1-max_h sum d_h(A)). This is the
literal overlap of uniform projected supports. If s<m+1 coordinates
are read, max d_h is s-1: a complete parity support reduces both the
rank and common-support size by one; otherwise S_1 projects freely
and S_0 has rank one. At s=m+1 the deficit maximum is m. Hence open
loop has exact leading exponent m/(m+1) per diagnostic read.
For any adaptive strategy the all-zero stopped trace has probability
>=2^(-t) under each hypothesis (sum of projected ranks bounded by t),
giving exponent <=1. A tree starts with x_1. If it is 1, read all
remaining constrained coordinates, which cannot be all ones under
W=1. If it is 0, read x_0 and m-2 other constrained coordinates,
independent under W=1. The sole common trace then has W=0 probability
1/2 and W=1 probability 2^(-m). Independent repetitions attain exponent
1. These are R301's scalar inequalities, restated to fix units.

Now take B=n and perfect helpers. For ANY archive M and address i,
and each D, the new diagnostic world has fair prior independent of
M,D,i. Conditional on M,D,i, a policy with budget t cannot route
better than the corresponding R301 class optimum: indeed fixing
these values defines a legal policy for that very experiment. Given
miss and the transcript, the target bit's archive posterior is
unchanged. Let e_route^*(t) denote the optimum Bayes routing error
for that class. End-to-end risk is therefore >=
e_route^*(t)*d(1/2), since E archive-only error >=d(1/2), even though
a sophisticated archive may use both banks and change the route on
different messages. The single XOR per pair gives end-to-end error
exactly (1/2)*e_route^*(t): hit recovers perfectly and on miss the
target is independent fair given the XOR bank. Those multiplicative
constants are independent of t and n, so both end-to-end exponents
match precisely, also when the total cost is t+2. A target-only
decoder has an error floor >=d(1/2), exponent zero. This proves an
exponential separation that does not disappear on jointly optimizing
the archive, and uses genuinely destructive adaptive multi-read
rather than simply composing two unrelated scalar scores.
The claim keeps the stipulated one-shot helper, no payload-visible
diagnostics, no source extra side channel, and does not generalize
to arbitrary noisy within-session linear read models.

## C. Priced randomization across an actual persistence cut

There are m>=2 worlds, each with its own eventual requested library
of independent fair bits. B=0. All histories at decision time are
identical; the eventual task is revealed only after an irrevocable
action i that preserves library i and destroys all others. The
action costs one in every case. If target library survives a qualified
read succeeds; otherwise the target is fair and unavailable. Free
mixture risk vector is e_w=(1-lambda_w)/2 with action distribution
lambda. Minimax is (1-1/m)/2 and requires uniform lambda.

To price persistence, allow a seed to be generated BEFORE a barrier;
no work after it except deterministic control with at most 2^W live
states until the irreversible selector is applied, and no fresh coin,
payload, side signal, state-machine trace, action-effect register or
input-dependent clock crossing the barrier. Actions cannot be committed
before the barrier. The emitted action may be known afterwards;
it is not free pre-barrier storage. With fewer than m states at
execution, at least one world has lambda_w=0, forcing worst risk 1/2.
With m states and an arbitrary m-symbol distribution, every point of
the free convex hull is realizable, including the optimum, and the
exact necessary/sufficient state capacity is ceil(log2 m) bits.
If the only seed is at most s independent fair bits, initially fixed,
the optimum is instead (1-floor(2^s/m)/2^s)/2 when 2^W>=m, and 1/2
otherwise. Pigeonholing seed atoms gives the lower bound and balanced
allocation attains it. Padding variable consumption to s bits is
safe. If m does not divide a power of two, no finite hard fair-bit
cap recovers exact uniform mixing; arbitrary real hull points in
general cannot be reproduced with dyadic atom probabilities. An
unbounded rejection sampler is a different time/cost contract.
If a free fresh coin can be sampled just at execution or a physical
pre-barrier action can persist, this W bound does not apply.
This construction prices the precise timing cut of R230 and avoids
mistaking terminal width or installed pseudorandomness for a
payload-dependent live state. It is a selector example, not a lower
bound on approximating the R302 block compressors at general fixed W.

## Primary literature and scope audit

- [Blackwell (1953)](https://doi.org/10.1214/aoms/1177729032): comparison
  of experiments by garbling at a declared decision interface. Does
  not compare a bare signal gain against destroying future evidence.
- [Smallwood–Sondik (1973)](https://doi.org/10.1287/opre.21.5.1071):
  finite-horizon partially observable control. It provides belief
  planning, not a hard archive fiber converse or a realizable
  many-coordinate rate frontier.
- [Permuter–Weissman](https://arxiv.org/abs/0904.2311) (2011 journal;
  2009 preprint): rate/distortion/action-induced side information,
  hence actions are not claimed new. A specializes to hard pathwise
  control, unknown common receiver polarity and multi-world risk;
  B explicitly meters adaptive destructive reads with global archival
  hedge, rather than assigning a free conditional side information law.
- [Nitinawarat–Atia–Veeravalli](https://arxiv.org/abs/1205.0858)
  (2012 preprint; 2013 journal): binary controlled sensing's
  fixed-sample independent response regime differs from conditioning
  coordinate readings within a live latent linear session. B2 imports
  R301's exponent and proves its operational transfer to every
  admissible archive, not an exponent priority claim.
- [Tamo–Barg (2014)](https://arxiv.org/abs/1311.3284): local recovery
  and distance-optimal codes. Two-bank XOR is elementary, not novel
  coding theory; the joint hard-cost lower and coupled routing
  exponent are the objects compared here. No claim about LRC distance.
- [Shannon (1959)](https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf):
  classical Hamming rate–distortion used only for constructive limits.
- R195 antecedent audit, R230 resource contract, R298 projected overlap,
  R300 finite local trap, R301 exponents, R302 certified-quality
  frontier: inspected at the supplied pinned base. A1 extends fusion
  profiles; A2 retains limited independent calibration; B2 is an exact
  application of R301 plus a new coupled converse; C is the explicit
  seed persistence-cut specialization. Do not claim scientific firstness.

## Verification

Run python3 audit.py | cmp - audit.json. The finite audit enumerates
A/B codecs and exact rational optimal readouts, checks routed versus
fixed diagnostic quality, and verifies a finite B2 rank fixture.
Lean imports Lean only. Its finite core verifies the blind
fusion obstruction, known-polarity inversion, XOR shielding,
routed selection and the seed support/cap inequalities; it does
not formalize the asymptotic entropy or Chernoff claims. Run
lean CoupledDestructiveCore.lean and inspect LEAN_CHECK.txt.
