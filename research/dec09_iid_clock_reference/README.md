# Which clock ambiguity survives infinitely many noisy references?

A repeat can reduce uncertainty about an observable clock offset, but it cannot recover a phase distinction the measurement law never makes. Here the distinction is exact: the one-report noise symmetry determines the identifiable quotient; the original phase tolerance determines whether that quotient is enough; the old and new message budgets determine whether the answer fits through the two wires. A binary-quotient example gives the exact failure probability even before taking a limit.

This is the iid counterpart to the [adversarial repeated bridge](https://github.com/20171806011/EM-FloatFormer/blob/4c3ef63218009f279cd2cef399a0fd40b0d566c2/research/dec09_noisy_clock_reference/README.md), not a claim that one noise model describes a hardware recording.

## 1. Identifiable quotient

Let x and y range independently over the integer circle Z/M (M≥2). The old encoder knows x and sends one of C messages. The bridge sees q reports Z_i=y+E_i mod M and sends one of D messages; the E_i are iid with a known probability mass function μ on Z/M. The decoder receives only the two messages and must estimate x+y to within circular distance r. Rates below are worst-case over x,y, not a prior on the physical state. Both encoders are separate and noninteractive. Unless otherwise stated, private or shared randomization independent of the state and reports is allowed.

Set H={d : μ(u+d)=μ(u) for every u}. This is a subgroup (closed under sum and negation). Write h=|H|, n=M/h. Then H consists of multiples of n. Two offsets give the same one-read law iff their difference is in H, hence exactly the same joint law at every q≥1. Offsets in different cosets have distinct one-read laws; their cosets can be consistently identified by repeated readings.

Equivalently let S be the support of the ordinary length-M discrete Fourier transform of μ (include k=0). Then h=gcd(M,S). A shift by d multiplies coefficient k by a unit complex phase, so by Fourier inversion it fixes μ iff M divides kd for every k∈S. Bézout's identity gives the equivalent condition M divides h d, or n divides d. “Fourier support” here means exact nonzero coefficients of the known law, not a numerical threshold imposed on an empirical FFT.

## 2. Exact old-cache/new-reference frontier for vanishing risk

If 2r+1≥M the whole circle is accepted and no messages are needed. Otherwise let J=M−(2r+1)≥1 be the length of the excluded arc. For fixed C,D, a sequence of protocols with worst-case failure probability tending to zero as q grows exists **if and only if**

    ceil(n/C) + ceil(n/D) ≤ n−J+1 = 2r+2−(M−n).

Thus with unlimited messages the smallest radius permitting vanishing risk is ceil((M−n)/2), including the full-circle convention. For M=16 and n=8, this radius is 4 and achieving it needs at least 8 possible messages at each end; r=5 admits 4 messages at each end. The number of old messages is not governed by the original M at all once a fixed identifiable quotient is specified.

**Geometry with an exact quotient observation.** For a given decoder answer, its excluded interval projects to an interval of J consecutive residues in Z/n if J<n and to the whole quotient if J≥n. All lifts of a projected target are acceptable exactly when the projected target avoids this projected excluded interval. If J≥n there is no acceptable coset. Otherwise the projected acceptable interval has length L=n−J; any interval of that length in Z/n lifts to a permitted original answer arc, because we can choose the start of the original excluded arc arbitrarily. Restrict old inputs to one canonical representative of each residue mod n for necessity; use only x mod n for sufficiency. Both encoders now solve the exact two-input quotient problem: every sum of inputs yielding any fixed pair of messages must lie in a quotient arc of length L. The [noiseless coding proof](https://github.com/20171806011/EM-FloatFormer/blob/cf7591b333aeb7924f198411aa960bba2678c790/research/dec09_clock_bits/README.md) works for arbitrary positive integer arc length L, not just odd L: apply its complement-growth proof for the lower bound and consecutive bins for the upper bound. This gives the displayed criterion.

**Converse for stochastic measurements and possible randomization.** For every coset t draw one independent report vector with the common law of that coset. Couple all x and all aliases of t to the same drawn vector; sample one set of protocol random tapes, including for the encoders and decoder, and reuse them for each input in this counterfactual coupling. Every individual input has its required marginal law. There are nM input pairs using the canonical old representatives. For worst-case failure ε<1/(nM), the union bound gives a realization on which none fails. Fixing those tapes, old outputs, decoder map and one bridge message per coset gives a deterministic exact quotient protocol. Therefore below the quoted budget the worst-case failure is at least 1/(nM) at every q, even if the protocols change with q.

**Achievability and rate.** Use the exact quotient protocol with a maximum-likelihood coset estimate from the full tuple at the bridge. If p_s and p_t are the one-read masses for two different cosets, the chance (under t) that s attains likelihood at least t is ≤[sum_z sqrt(p_s(z)p_t(z))]^q: sum the true likelihood over that event, bounding it pointwise by the geometric mean likelihood and factorizing. The affinity is strictly below one by Cauchy–Schwarz, since the laws differ. Thus for n≥2 the worst-case failure is at most min(1,(n−1)ρ^q), where ρ is the maximum distinct-coset affinity. This controls repeat count, but does not consume any extra old or bridge messages. For n=1 there is no estimation error about the quotient and the feasibility condition still applies.

**Finite zero-error caveat.** If μ is positive everywhere and J>0, strictly zero failure at finite q is impossible. Indeed, fix x, take y uniform and condition on all random tapes. At each of M^q possible transcripts the decoder excludes J true targets. Each such transcript has probability at least (min μ)^q for every true y. Summing shows worst-case failure at least (J/M)(M min μ)^q. This does not contradict vanishing error.

## 3. Exact finite-q result when only parity is observable

Let M=2h. For an even error residue, μ gives each such residue mass (1−p)/h; for odd error residues it gives each p/h, with 0≤p<1/2. The bridge can measure only parity: the q observed parities are iid BSC(p) reports of the true parity, and the choice of individual residue within each observed parity is conditionally uniform and carries no further information. Let τ_q be the exact majority-vote error with a fair tie:

    τ_q = Pr[Binomial(q,p)>q/2] + (1/2) Pr[Binomial(q,p)=q/2].

For proper tolerance 0≤r≤h−1 the optimal worst-case *success* probability is exactly

    (r+1−τ_q)/h          if C≥2 and D≥2,
    (2r+1)/(2h)          if C=1 or D=1.

Private tie randomness at the bridge and private phase randomization at the decoder are allowed. The formula includes q=0 if τ_0=1/2. It extends to p=1/2 with τ_q=1/2, where even parity is not identifiable. At r≥h every phase is accepted and success is one.

**Upper bound with both messages.** Give the decoder the entire old x and all reports, and take y uniform. Conditional on the transcript, let P be the posterior of the more likely true parity. Each parity class is internally uniform. Every arc of 2r+1 points covers r+1 points in one parity and r in the other; hence no answer, even randomized, has posterior success greater than (r+P)/h. The Bayes parity accuracy E[P] is 1−τ_q by likelihood ordering: for 0<p<1/2 majority picks the larger likelihood, ties are indifferent, and either true parity has the same majority error with fair ties. At p=0 read parity exactly whenever q≥1. The uniform average is an upper bound on the worst-state success.

**One bit per end attains the upper bound.** Old sends parity(x), bridge sends its majority estimate of parity(y). Their sum mod 2 is the estimated target parity. Choose uniformly among the h possible accepted arcs whose first point has that parity. Success conditional on a correct parity guess is (r+1)/h at every target in that class, and r/h for an incorrect guess, by rotational symmetry within each class. This uniformization is why parity accuracy alone is not a proof of minimax success for a deterministic decoder. With C=1, a uniform x hides the sum regardless of bridge data; with D=1 a uniform y does likewise. A uniform random answer attains the baseline in either case.

At M=12, r=4, p=1/4, the 1-bit + 1-bit protocol improves from 19/24 success after one read to 155/192 after three, but cannot pass 5/6 even with unlimited separate messages, reads and computation. Under these same physical noise statistics, r=5 instead permits success tending to one (the quotient theorem). The distinction is task tolerance, not a claim that the noise variance went away.

## 4. What changes if the next pilot is genuinely different?

For two known pilot families with noise stabilizers H₁,H₂ and independently sampled reports from both families, the indistinguishable offsets become the intersection H₁∩H₂. If each family's repeat count tends to infinity, estimating each coset by likelihood and combining them gives the quotient for that intersection, of size lcm(n₁,n₂). Apply the same cache/tolerance criterion with the enlarged quotient. For instance, on 12 ticks a law with repeating profile of least period 4 and a second with least period 6 each hide distinct aliases; together they identify all 12 ticks. Each alone has nonzero minimum radius for vanishing failure (4 and 3 respectively). Repeating a single pilot cannot effect that change. This is an exact mechanism in the model, not evidence that a particular pilot or headset has such a law.

## Reproducibility and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true IIDReference.lean | cmp - lean-axioms.txt

Lean 4.19.0 kernel checked 15 declarations, including period closure, equivalence of product laws for all report lists, quotient excluded-arc projection, a no-safe-coset certificate, likelihood majority ordering for rational weights, parity counts and mass calculations. The full probability argument, complex Fourier analysis and coding theorem assembled from these lemmas are written proofs, not end-to-end Lean statements. The full axiom report is recorded. Exact Python separately checked 69,790 arbitrary partition pairs on small quotients, 3,305 quotient arc incidences, 4,444 binary noise profiles by an invertible finite-field Fourier transform, and 840 rational likelihood parameter cases covering every true phase. This model uses no recorded signal, assumes known stationary iid laws within each pilot family, and does not address learning an unknown noise law or transfer between recording sessions.
