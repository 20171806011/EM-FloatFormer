# R137｜晚到的参考会变，为什么两个单独最优的一位码不能共用？
## Contract: crossed, non-degraded receivers
Each root contains two independent standard Gaussian signed coordinates X_A,X_B.
Early instrumentation exposes their signs A,B in {−1,+1}, not their magnitudes.
Seal a **single** common archive before knowing which legal reference/task
mode remains valid, and discard the original comparator stream. Afterward a
trusted control bit names the mode. Mode A asks for X_A (or its sign in the
second performance contract) and obtains only a paid noisy ticket U_B about
the OPPOSITE coordinate X_B; mode B asks for X_B and gets only U_A. A valid
ticket has U_j=ρ_j X_j+sqrt(1−ρ_j²)·N_j with fresh independent standard N_j,
0≤ρ_j≤1, one paid ticket of the named modality per queried root. Target
correlation with its own ticket is zero, in both modes. These receiver
side channels are not in a common degraded ordering except at degeneracies:
they concern different independent bits. No pooling the two paid ticket
sets, no per-mode encoder after payload disappearance, and no unlogged
side control carrying source values. For block results the late mode is fixed
for the whole batch m and independent of realized payloads. The this-or-that
late choice models fallback after a reference validity change; it does not
assert all engineering fallbacks must request different latent coordinates
or prove the same-signed-scalar problem under arbitrary Gaussian encoding.

If the demanded mode were announced before the seal, retaining the requested
sign alone is optimal for proxy MSE using these observables and exact for sign
recovery in one bit. The no-free-late-task condition is the substantive cost.
Signed amplitude estimates remain noisy even given exact signs: explained
variance for perfect sign is c²=2/π, where c=E|X|.

## Finite exact deterministic one-bit order, and seed scope
Use a single root with one deterministic archive bit M of (A,B).
For standard normal z define
    u_ρ(z)=2Φ(ρ z/sqrt(1−ρ²))−1,
at the endpoint ρ=1 interpret as sign(z), and
    g(ρ)=E[u_ρ(Z)²]=(2/π)arcsin(ρ²),
    f(ρ)=E[(3+u_ρ(Z)²)/(9−u_ρ(Z)²)].
Here u is the posterior mean of the ticket's own sign given the ticket,
and g uses the sign correlation of two independent conditional copies,
jointly Gaussian with correlation ρ². Normalize each mode's explained
variance by c². Among all Boolean maps (any labels renamable) the possible
gain pairs are:
    constants → (0,0);
    retain A or B → (1,0) or (0,1);
    XOR/equality → (g(ρ_B),g(ρ_A));
    singleton/complement (e.g. M=1 iff A=B=+) → (f(ρ_B),f(ρ_A)).
These are all 16 Boolean maps, not an optimizer restricted to one family.
Since requested sign's magnitude is conditionally independent of the archive
and opposite ticket given that sign, optimal output mean is c times its
posterior sign mean. If the ticket's + posterior probability is p, the
singleton gain conditional on ticket is p/(2−p) (apply the two binary
posterior numerators; labels have masses p/2 and 1−p/2). Symmetry pairs p and
1−p, giving (3+u²)/(9−u²). Parity reveals the target sign times the opposite
sign, and achieves the other formula. Both f,g nondecreasing. Hence with
ρ_min=min(ρ_A,ρ_B) exact worst deterministic normalized gain is
    max{ f(ρ_min), g(ρ_min) }.
At high noise the singleton is optimal, even though XOR is best for perfect
cross-sign revelation; a valid singleton always carries some common helpful
data. There is exactly one crossover: x−(3+x)/(9−x) is strictly increasing
for x in [0,1], starts negative, ends positive, and |u_ρ(z)| grows strictly
with ρ at every nonzero z. Gaussian continuity yields a unique root.
Choosing an individually optimal code before knowing the mode (e.g. copy A)
loses **all** gain for the other mode; a dedicated mode code cannot simply
be reread as though validated for both tasks.

With independently randomized public seed known at both ends, the optimal
gain pairs are the convex hull of the deterministic ones (conditioning on the
seed does not change the source). Singleton is dominated by the balanced
mixture of the copy bits because f≤1/2. Let x=min(g(ρ_A),g(ρ_B)) and y=max.
The exact seeded minimax normalized gain is
    max(1/2, y/(1+y−x)).
The second term is the intersection of the parity vertex-to-strong-copy edge
with the equal-gain diagonal (assign the copy to the parity-weak mode);
if x+y≤1 the copy-copy edge is better. Symmetric formula:
max(1/2,g(ρ)), with crossover at ρ=2^−1/4. Report the independent seed choice
or installed public timing: balanced switching needs one fair public bit per
independently selected seal if implemented randomly; an arbitrary mixing
weight may need finite precision/rejection, not free encoded metadata. If
task fixed across a batch, deterministic time-sharing can approach the same
average per-root MSE, but that is not a deterministic single seal minimax
guarantee. Private unknown seed cannot beat the public-seed upper; whenever
deterministic XOR reaches that upper (e.g. symmetric g≥1/2) it is optimal
even over all stochastic encoders. We do not assert the low-correlation
private-seed optimum. For any genuinely noisy symmetric ticket ρ<1, both
seeded and deterministic optima are strictly below the individually known-mode
gain1, a rigorous obstruction independent of private optimization.

## Exact common block rate for sign fidelity
For vanishing probability of any requested sign error across m roots,
define h_j=H(j-sign|U_j) (base 2), with 0 at perfect reference and 1 when
the ticket gives no opposite-sign information. The exact common archive
rate is
    R* = 1 + max(h_A,h_B).
**No ticket pooling converse.** Give a verifier precisely (M,U_B^m), same
as decoder A. It can recover A^m with the prescribed small error. If this
recovery were exact, it could *synthetically sample* U_A^m from its known law
conditioned on A^m (independent of B,M,U_B given A^m) and apply decoder B.
This simulated read is not a legal acquisition or an extra X-dependent source;
it is a mathematical randomized function of the first decoder's recovered
payload. Its distribution on correct recovery couples to the true decoder
B, so the verifier can decode **both** signs with joint error bounded by the
sum of the two errors. Fano then requires rate ≥H(A,B|U_B)=1+h_B; swap
roles for the second bound. The independence conditional on A is why this
argument cannot be used to combine arbitrary side modalities, correlated latent
payload or a hidden orientation not covered by the chosen protocol.

**Achievability.** A single random bin of the complete pair at rate
max{H(A,B|U_A),H(A,B|U_B)}+ε permits each decoder to recover both using
its own Slepian–Wolf typical list; union over two error events, fix a good
bin as installed code. A constructive alternative sends the m parity bits
plus one fixed binary syndrome of B^m: in mode A decode B^m from U_B and
that syndrome; in mode B derive the syndrome of A^m by xor with the syndrome
of the archived parity vector, then decode A^m from U_A. A linear random
syndrome above max(h_A,h_B) is certified by uniform hash collisions and the
two conditional typical sets. Every decoder only needs the *one* paid
side ticket per root. At any positive rate slack, finite quantization of
the analog side approaches H(sign|U) by bounded posterior entropy and
convergence under finite refining grids. Process a finite block with
explicit input/sign buffer and installed syndrome arithmetic; no assertion
of efficient decoding or free confidence precision. This special
non-degraded complement case uses classical
[Slepian–Wolf](https://doi.org/10.1109/TIT.1973.1055037),
[complementary delivery](https://arxiv.org/abs/0802.1567) and the
[many-decoder side-information framework](https://doi.org/10.1109/TIT.1985.1057103);
it is not a general many-receiver Gaussian rate-distortion theorem.

**Timing and validity controls.** A block-global known late polarity flip of
a ticket can simply be undone; no extra payload bit needed. If it is
block-global but unknown, the decoder can include the typical lists for U^m
and −U^m: union adds at most a factor two to the collision bound (one extra
hash bit at fixed typical-list budget); achievable asymptotic rate is unchanged,
and genie revealing polarity gives the converse. In contrast, a fresh
unlogged fair polarity flip per root gives U and −U equally likely conditional
on either sign, preserving the exact analog marginal and erasing all
opposite-sign evidence. If this late valid/invalid gate makes even one
possible decoder have such a useless ticket, the common archive rate is
exactly **2**; if either named target had been known before sealing it still
would need only **1**. Merely disclosing “this channel is invalid” late
does not produce the missing opposite sign. No archived samples are rewound.

The finite zero-error criterion is stricter: if at least one permitted
mode has noisy full-support conditional ticket densities, then for a finite
m every collision of archives with different targets of that mode has
shared positive-density observations and is impossible. Thus each seal
class already fixes that mode's sign vector, say A^m. The other decoder's
ticket law is identical for the same A^m regardless of B^m, so it also
requires each class fix B^m, even if that other ticket is perfect. Thus
2m bits are necessary for exact zero error; when both tickets are perfect,
m parity bits suffice and m are necessary. This is not a contradiction of
the vanishing-error rate at positive noise. No actual waveform or host was
observed, no real sample timing was evaluated.

Exact audit fixture: at ρ=1/sqrt(2), the conditional sign probability Φ(Z)
is uniform. Its entropy integral is h=1/(2 ln 2), and integrating
p/(2−p) gives singleton gain 2 ln 2−1; XOR gain is 1/3. This yields common
rate 1+1/(2 ln 2)≈1.72135; digitizing the ticket down to its sign yields BSC(1/4)
and rate ≈1.81128. A confidence-bearing analog ticket and one recorded sign
should not be treated as the same observation.
