# One-round evidence addresses: memory versus fresh physical observations

Fixed baseline: 4cb53b06884b4f37e94c91902df390a8c65ffbca.
This is the ONE newly authorized round. It does not continue interpolation/rank
constants. Delivery freezes the branch; no NEXT_TASK or subsequent agenda is created.

## 1. Model and timing

Fix integers N,M>=1. The past source is independent A uniform on {0,...,N-1}
and X=(X_1,...,X_M) uniform independent signs. A single physical location A
contains the persistent latent block X. The encoder knows exact A,X, and emits
C in a fixed alphabet of size B<=2^b BEFORE the query. It may encode address
and content jointly, arbitrarily, and may randomize. All sample-dependent agent
memory, including any changed weights or persistent real-valued coefficients,
must fit this b-bit message. There is no additional old-waveform access.
Public algorithms/weights and source-independent randomness cost no source bits.

Then independent uniform J in {1,...,M} is revealed. The target is the PAST
symbol X_J. A legal fresh action is (a,u), a a window in {0,...,N-1}, and a real
vector with ||u||_1<=1. The ONE shared sensor returns

    Y = 1_(a=A) <u,X> + nu Z,

with fixed known nu>0 and fresh independent standard Gaussian Z at every raw
call. We specialize to nu=1 for the matched constant-risk tradeoff. All actions
use the same response template, translated to the chosen location; no window
has a different private decoding rule. The amplitude is <=1 for every legal
u and source. The constructions use only u=e_J; allowing every legal linear
mask in the lower makes it stronger. At a nonmatching window the entire law
is N(0,nu^2), independent of A,X,J,u, not merely mean zero.

A decoder may adapt every action to C,J, its independent random seed and all
previous observations, using unrestricted measurable computation. Its total
raw calls have a deterministic upper K (early stopping may be padded).
All repetitions, failed windows, confirmation and final sign calls count.
The output is a sign and risk is the unconditional probability of error over
the stipulated source, query and all randomization/noise. The upper bounds
below are actually uniform in A,X,J. We make no hardware, continuous-low-
dimensional source, measured-data or physical-field-realization claim.

The latent block's persistence is an EXPLICIT resource: the world still contains
M old symbols. We are not recreating vanished information or granting a database
lookup that returns an answer for free. Every access is this noisy linear sensor.
A refreshed independent block is a separate countermodel in Section 7.

Source-independent public seed R can include encoder and decoder random bits;
granting extra independent random bits cannot invalidate a lower. Conditional
on R the encoder can be taken deterministic. For private seeds, include them
in the analyst's conditioning/granted information. Conditioning on C need not
preserve independence of A and X; no step below assumes that it does.

## 2. The all-miss path bounds ANY joint code and adaptive policy

Couple the actual experiment to a virtual one with the same A,X,C,J,R and the
same innovations Z_1,...,Z_K, but replace every sensor response by nu Z_i.
The virtual path uses only C,J,R,Z. Fix J,R,Z. For EACH possible message c,
run that virtual path and form its visited window set V_c, size at most K.
The sets do not depend on X except through which c is selected. For every x,

    {a : a in V_(C(a,x))} subset union_(c=1)^B V_c,
    cardinality <= min(N,BK).

Thus, after averaging uniform A and then X,J,R,Z,

    P(H) <= min(1,BK/N),                            (A1)

where H is the event that the virtual path hits the true A at least once.
This statement includes content-dependent messages and arbitrarily close or
repeated actions; linear masks do not change the window count. It does not
condition on a fixed message and assert that its address is still uniform.

Until the first hit, the two coupled histories and therefore actions agree.
If H never occurs, complete histories and outputs agree. Conversely the first
virtual hit, if any, is also the first actual hit. Only the no-hit implication
is needed for the error bound. For actual error epsilon and virtual error e0,
pointwise disagreement of the two error indicators is at most 1_H, hence

    e0 <= epsilon+P(H).                            (A2)

This is an UNCONDITIONAL coupling argument. It never claims that X conditioned
on no hit remains independent or uniform. The virtual decoder is a legal zero-
observation random-access decoder: it can generate its own independent noise.

A simple counterexample to the invalid conditional shortcut: take A and X_1
as independent bits and C=A xor X_1; probe window C. The no-hit event is exactly
X_1=1. Extend to any larger M by ignoring the remaining symbols. Thus the content
is not uniform after conditioning on no hit, although the unconditional source
is a product and the message is just one bit. This does not reveal a miss flag
to the actual decoder. Core.lean checks the actual Boolean identity.

## 3. Zero-observation random access with an arbitrary joint encoder

For fixed independent randomness (and even after granting independent A), each
of the B messages specifies a sign-prediction vector w_c in {+/-1}^M. For uniform
X and any encoder-selected c, write S(X)=sum_j X_j w_(C(X),j). The average error
of this deterministic code is e0=(1-E S/M)/2.

For every real lambda and every fixed sign vector w,

    E_X exp(lambda sum_j X_j w_j) = cosh(lambda)^M
                                  <= exp(M lambda^2/2).    (A3)

The identity factors the finite uniform product source. The inequality is the
standard real cosh(lambda)<=exp(lambda^2/2), available in pinned Mathlib and
used by the checked proof. Jensen and exp(lambda S_selected)<=sum_c exp(lambda
S_c) give, for lambda>0,

    lambda E S <= ln B + M lambda^2/2.

This also holds for randomized encoding/decoding by fixing their independent
seeds, and for C(A,X) by fixing independent A first. No independence of X from
C is used. If E S>0 choose lambda=(E S)/M; otherwise its upper is immediate.
It follows that E S<=sqrt(2M ln B), including B=1. Since ln B<=b ln 2,

    e0 >= 1/2 - sqrt(b ln 2/(2M)).                    (A4)

The bound is conservative relative to the binary-entropy rate-distortion
formula, but needs no unproved entropy calculation and suffices here.
It proves that zero fresh reads at error <=1/4 require

    b >= M/(8 ln 2) >= M/8.                         (A5)

In particular, unbounded readout computation cannot replace missing information.
The result already allows every measurable zero-observation decoder and every
sample-dependent choice of the finite message alphabet.

## 4. Joint memory/observation exchange

Combining (A1),(A2),(A4), every arbitrary joint encoding and arbitrary adaptive
K-call decoder in this model satisfies

    epsilon + min(1,2^b K/N) + sqrt(b ln 2/(2M)) >= 1/2.  (A6)

The statement is an average-risk lower for the stipulated uniform source and
query, not a separate lower for every source point or every J. It holds at ANY
nu>0; even noiseless hit identification cannot circumvent the pre-hit bound.
The noisy upper still pays for its noise.

For example, epsilon<=1/4 and b<=M/32 imply, using ln 2<=1,

    2^b K >= N/8.                                   (A7)

The same assumptions prohibit K=0 by (A5). More generally at every fixed risk
below 1/2 and b=o(M), 2^b K is bounded below by a positive constant times N.
This is the requested joint-code result, not a theorem about pure address codes.

## 5. Address endpoint and an honestly counted matching search upper

Storing A exactly costs ceil(log2 N) bits. Read u=e_J at a=A eight times when
nu=1, average, and return its sign. The Gaussian error is at most exp(-4)<=1/16.
Thus an address plus O(1) fresh physical reads replaces Omega(M) cache bits at
constant error, whenever that location still contains the old block.

For a general b, let B0=min(2^b,N), partition locations into B0 groups of size
at most L=ceil(N/B0), and cache only the group index. No X bits are cached.
A one-shot scan with a uniform confidence bound costs O(L log(L/delta)); we do
NOT incorrectly omit its false-positive cost. The following adaptive elimination
removes that extra logarithm for fixed noise and confidence. Successive elimination
is a standard PAC bandit idea; see Even-Dar, Mannor and Mansour (2006),
[Action Elimination and Stopping Conditions](https://jmlr.org/beta/papers/v7/evendar06a.html).
We give the complete absolute-score argument and raw-call accounting below;
we do not claim the generic elimination principle is new.

Set delta in (0,1/2]. Initially retain the indicated group. At phase l=0,1,...
while n_l>=2 windows remain:

1. Take q_l=1+ceil(8 nu^2 ln(24*2^l/delta)) FRESH samples at EACH remaining
   window, always with mask e_J. Score it by the absolute average.
2. Retain the ceil(n_l/2) largest scores, with a fixed measurable tie rule.

After one window remains, take q_fin=1+ceil(2 nu^2 ln(2/delta)) NEW samples there
and return the sign of their average. In particular we do not reuse the selected
large score as an uncharged confirmation. Sizes n_l depend only on the initial
group size, not observations, so total call count is a deterministic budget.

Condition on ANY previous history on which the true window is still retained.
Its mean is +/-1 and the other means are zero. At this phase, each average noise
exceeds 1/2 in magnitude with probability at most

    p_l=2 exp(-q_l/(8nu^2)).

If the true score is >1/2, eliminating it requires at least ceil(n_l/2) false
windows with score >=1/2. The EXPECTED number of these false scores is at most
(n_l-1)p_l. Markov therefore bounds this event by 2p_l. Together with failure
of the true-window guard, conditional elimination probability is <=3p_l,
which is <=delta/2^(l+2) by the stated q_l. This uses no union bound over all
windows and no conditional independence shortcut. Fresh phase samples ensure
the Gaussian bound remains valid at every such history.

Sum over the phases: probability of ever losing the true window is <=delta/2.
Conditional on retaining it to the end, independent final sign reads cost
error <=delta/2. Hence total error <=delta over the ENTIRE Gaussian law.
There is no favorable-event-only risk or expected-stopping-time budget.

Let s be the number of elimination phases for an actual group of length L0<=L.
For l<s, n_l=ceil(L0/2^l)<=2L0/2^l. The integer q choices give

    q_l <=2+8nu^2 ln(24/delta)+8nu^2 l ln 2,
    q_fin<=2+2nu^2 ln(2/delta).

Since sum 2^-l=2 and sum l 2^-l=2,

    K <=4L [2+8nu^2 ln(48/delta)] +2+2nu^2 ln(2/delta).  (A8)

This is a valid upper; no constant optimization is claimed. At fixed nu=1 and
fixed delta<=1/4, it is O(ceil(N/2^b)) when 2^b<=N and O(1) otherwise.
With (A7) and the impossibility of K=0, this yields the MATCHING order

    K_min = Theta(max(1,N/2^b)),                    (A9)

for b<=M/32 and error target 1/4, uniformly in N,M,b, with absolute constants.
The upper is a concrete coarse-address code; the lower permits arbitrary joint
codes. The claim is about fixed positive noise and constant risk. We do not
claim matching dependence on vanishing delta or on nu over all regimes.

## 6. A bounded-leakage robustness check and its limitation

For e>=0, if a perturbed sensor has uniform mean difference <=e from this ideal sensor
for EVERY legal action and source, the already established complete Gaussian
comparison gives TV<=sqrt(K)e/(2nu), using the SAME cache and policy. In detail,
condition on the source, seed and each common history. The one-step Gaussian KL
is the squared difference of means divided by 2nu^2, at most e^2/(2nu^2).
The conditional chain rule gives full joint-transcript KL<=K e^2/(2nu^2);
Pinsker and projection to the error event give the stated TV/risk bound. This
includes adaptive actions and outputs, not just a comparison of their means. Therefore

    epsilon_perturbed + min(1,2^bK/N) + sqrt(b ln2/(2M))
        +sqrt(K)e/(2nu) >=1/2.                     (A10)

This is a quantitative robustness statement for small crosstalk at the relevant
budget, not an assertion that exact misses remain independent. No continuous
smooth fixed-domain realization is claimed in this discrete first fixture.

The scale restriction matters. Suppose the sensor instead has mean
(1_(a=A)+e)<u,X>, with known e>0. This changes every legal mean by at most e.
Using u=e_J, its return is (1_(a=A)+e) X_J+nu Z. At any fixed window, its mean has the target
sign and magnitude at least e, so q=O(nu^2 e^-2 ln(1/delta)) repeats predict it
with no cache, independently of N. Thus arbitrary fixed leakage destroys a
uniform BK/N lower once K reaches the leakage-detection scale. This is a true
countermodel to an unqualified address-necessity claim, not a better decoder
for the exact-miss model. The bit-prediction task benefits from the leaked sign
without learning A. The comparable measurement template remains shared.

## 7. What the address can and cannot replace

- If b=M, storing all X gives zero-error answers with NO future read and no
  address. Thus an address is not universally necessary; (A6) explicitly allows
  direct content storage outside its small-b regime.
- If the future physical block is an independent fresh X' instead of old X,
  an address alone cannot recover old X_J. Even grant the decoder the ENTIRE
  A,X' and all future-noise seeds: these are independent of old X before the
  message, and there remain at most B prediction vectors. The same (A4) holds
  for every K. Granting A may help decode content mixed with A in C, so we do
  not falsely claim observations have zero conditional information given C.
- If old X persists, but b is small and BK is below the bound, arbitrary
  computation cannot manufacture the missing address/content information.
  Source-dependent weights belong to C and are charged; shared weights only
  implement the decoding/search operator.

These separate a persistent environment, an encoded address, and an algorithm.
They do not establish a guarantee for actual learned models or real recordings.
Only the mathematical fixture, its finite simulations and explicit proof scope
are delivered. This authorized round then freezes; no further task is proposed.
