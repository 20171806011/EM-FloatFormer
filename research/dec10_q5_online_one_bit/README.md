# Q5: one terminal bit is not one bit between blocks

**Strict, matching separation.** Three atomic observation blocks arrive
in order: an old pilot sign, a noisy short-event sign, then a late pilot
sign and its newly revealed calibration-quality mode. With one **terminal**
bit and two cross-block work bits, the exact optimum mean answer accuracy
is **11/16 (68.75%)** in the smallest worked example. With only one data
bit across **both inter-block boundaries**, the exact optimum is
**5/8 (62.5%)**, even with arbitrary within-block computation. The
respective optima for getting **both answers** correct are **7/16** and
**3/8**. No real receiver, measurement datasets, conditional onset
detections, or BRAMS parameter choices are involved in this follow-up.

The cause is the time of arrival of **which evidence deserves the bit**.
Before the final block one bit may retain the old sign or the short sign,
but it cannot wait until the late mode is known and then retroactively
select the most valuable of the two. The final read sees only this bit
and its own block, not the original two inputs. The result quantifies
this in the declared finite Bayesian fixture, rather than assuming a
particular memory update or extrapolating a measured RF gap.

## Three atomic blocks, two late questions, no hidden clock channel

The block schedule and error laws are public fixed constants. Conditional
on a random late mode $G$ of finite support, let the visible signs
$X,B,C$ be independent and uniformly distributed on $\{-1,1\}$, and
independent of $G$. The three blocks are:

1. $X$, the old pilot's reported sign.
2. $B$, the quantized evidence for the short-event answer, e.g. which
   of two possible slots contains a burst.
3. $(C,G)$, the later pilot's reported sign and a calibration-quality
   indication. In the concrete example these are **two revealed bits**,
   one sign and one ultimately known quality flag. This flag is not a
   free early preview or an encoded copy of the first two observations.

Let $E_0,E_s,E_1$ be private sign-error variables, independent of
$X,B,C$ and of each other conditional on $G$, with expectations
$a$, $r_G$, and $g_G$ respectively, in $[0,1]$. Equivalently choose
the underlying fair physical signs first and pass them through
independent calibrated flip channels. The old and late pilot signs
are $XE_0$ and $CE_1$. The questions, issued only after the final
bit is written, ask for
$$ S=BE_s,\qquad R=(XE_0)(CE_1). $$
The long answer is equality/inequality of the two true signs, not
the raw late sign or a report that the old pilot is still valid.
Write $\ell_G=a g_G$ for its posterior reliability if both signs
were retained. Truth pairs are jointly fair conditional on $G$.
The main example uses fixed $r_G=r=1/2$, $a=1$, with
$g_G=0$ or $1$ equally often. Thus the short observation is correct
with probability $3/4$ in both modes, the late sign is useless about
its own latent truth in one mode, and exact in the other. Its observed
value is fair in both modes, so there is no leak of the future mode
from either earlier sign.

- **Terminal-one-bit comparison:** the encoder is allowed to hold
  both old signs until block 3 while processing. It seals **one** bit;
  a decoder receives only this bit and the eventual question. In this
  fixture two cross-block bits suffice, not an unmetered archive.
- **One-bit across blocks:** after each atomic observation block there
  is at most one stored data-dependent bit before the next arrives,
  and still one after sealing. No input-dependent public ticket,
  adaptive delay, early output, observation-action side channel,
  source rewind, raw background recorder, free externally readable
  scratch, or old/future input retained outside this cut is allowed.
  Within a block do arbitrary computation with its atomic input,
  independent public randomness, the fixed schedule and incoming
  state. This prices the **state crossing blocks**, not the number of
  gates, wires, a physical ADC or temporary processor working bits.
  An idle gap between blocks does not change either bound.

Below the main statement uses a fixed decoder codebook across $G$.
Even if one supplies the genuinely late quality mode to the decoder
for free after sealing, the upper proofs below work conditional on it
and the two formulas do not improve in this fixture. Neither case
lets it travel backwards in time to the middle write. Independent
shared randomization is permitted: fix the whole independent seed
and all scalar expected bounds apply to that deterministic scheme;
then average. Private instrument errors are never supplied to the
coder by that random tape.

## Exact optima

For arbitrary finite independent mode law and the reliabilities just
declared, let
$$ V_{\mathrm{term}}=E_G\max(r_G,\ell_G),\qquad
   V_{\mathrm{cross}}=\max(E_G r_G,\ E_G\ell_G). $$
The matching optimal **mean accuracy** for an equally weighted,
unknown later question and the separately optimal **both-correct
probability** are:
$$
\begin{array}{c|cc}
 & \text{mean per question} & \text{both correct}\\ \hline
\text{terminal one bit} & \frac12+\frac14V_{\mathrm{term}} &
                          \frac14+\frac14V_{\mathrm{term}} \\
\text{one bit across blocks} & \frac12+\frac14V_{\mathrm{cross}} &
                              \frac14+\frac14V_{\mathrm{cross}} .
\end{array}
$$
The same respective policies attain the two objectives. A table of
the concrete rates and independent exact enumeration appears in
[EXACT.json](EXACT.json). The gap is
$\tfrac14\min\{E(r_G-\ell_G)_+,E(\ell_G-r_G)_+\}$, strictly positive
exactly when each question has the larger reliability in some
positive-probability modes. For constant $r$, it is at most
$r(1-r)/4\le1/16$ and the stated $r=1/2$, $\ell=0$ or $1$ equiprobable
example attains **1/16**, i.e. 6.25 percentage points. To see the
cap use $\max(r,\ell)\le r+(1-r)\ell$ and subtract
$\max(r,E\ell)$, considering $E\ell\le r$ and $E\ell\ge r$.
This cap is **for the fixed-short-reliability family**, not
for arbitrary two-task streaming problems.

## Proof and minimal mechanism

At fixed mode, the two possible final labels specify two codewords
in the four candidate ordered answer pairs. A given final input can
select either codeword. Write $M=f(X,B)$ for any deterministic
one-bit state just before block 3. Every Boolean partition of the
four equally likely $(X,B)$ inputs is possible (store $X$ after
block 1); if block 1 lost information, it only rules out some choices.
Let $u=E[X\mid M]$, $v=E[B\mid M]$, $w=E[XB\mid M]$ for an
occupied cell. The marginal posterior signs of the two answers
have means $r_Gv$ and $\ell_G C u$, and their product moment is
$r_G\ell_G Cw$. It is important not to assume posterior independence
after the bit partition: the product need not equal the product of
the two conditional means.

**Mean objective.** A diagonal codebook (the two answer pairs are
opposites) uses the larger of two opposite linear posterior scores.
Averaging their absolute score over the fair late sign $C$ gives the
exact marginal gain term
$$ D_G(f)=E_M\max(r_G|v|,\ell_G|u|). $$
A codebook changing only the short coordinate yields gain at most
$r_G E_M|v|$, and one changing only the long coordinate yields
at most $\ell_G E_M|u|$; either is at most $D_G(f)$.
Identical codewords cannot help. Thus comparing the four prefix
profiles via $D_G(f)$ suffices even though the
writer may use both inputs of the last block arbitrarily.

**Joint objective.** For any output signs $\sigma,\tau$ at the last
input, the conditional probability of getting both answers right is
$$
 \frac{1+\sigma r_Gv+\tau\ell_G C u+\sigma\tau r_G\ell_G Cw}{4}.
$$
For an opposite pair the last term is common to both answers; its
expectation over the independent signs $C$ is zero. The best diagonal
then yields $1/4+D_G(f)/4$. For an adjacent pair with fixed long
sign $\tau$, maximizing over the short sign gives absolute term
$r_G |v+\tau\ell_G Cw|$. Since
$$ |E[B(1+\tau\ell_G C X)\mid M]|
       \le E[1+\tau\ell_G C X\mid M] ,
$$
the average contribution is at most $r_G$. With the short sign
fixed the analogous tilted estimate
$|u+\sigma r_G w|\le 1+\sigma r_G v$ averages to at most one
before multiplying by $\ell_G$. Thus each adjacent codebook is
bounded by the corresponding static specialist, with absolute
z-score not a second retained state. Taking expectations over mode
gives the joint upper formula once the diagonal bound is known.

**Exhaust the bottleneck at the only relevant cut.** The four equiprobable
prefix sign pairs partition into two cells. Empty/full gives no
marginal information. With a two/two split, the bit either preserves
$X$, preserves $B$, or preserves their product; the respective
$D_G$ are $\ell_G,r_G,0$. A singleton versus triple has
$|u|=|v|=1$ on the singleton and $|u|=|v|=1/3$ on the triple, so
$D_G=\tfrac12\max(r_G,\ell_G)$. Its average is at most
$(E r_G+E\ell_G)/2\le V_{\rm cross}$.
This covers all sixteen Boolean partitions including complementary
or constant labelings. It also covers an arbitrary independent
randomized update by seed fixing, not just the tested hard routing code.

**If the decoder is also told the late mode:** even choosing a different
codebook per mode does not improve these two values. The prefix is still
fixed before that mode. For the mean score the conditional diagonal bound
already dominates every adjacent pair. For the joint score, the empty
or pure-axis partitions cannot improve on their axis reliability. The
parity split has $u=v=0, |w|=1$ and conditional best gain $r_G\ell_G$;
it helps the joint score without helping either marginal accuracy, but
its average gain is at most $V_{\mathrm{cross}}$. For a singleton split
all three conditional absolute moments coincide (1 or 1/3);
hence the two adjacent gains are bounded by $r_G/2$ and
$\ell_G(1+r_G)/2$, respectively, by the preceding exact absolute-value
formulas and triangle inequality. Both, and the diagonal's
$\max(r_G,\ell_G)/2$, are at most $(r_G+\ell_G)/2$. This proves the
same overall upper bound even after allowing a mode-specific codebook.
The concrete parity-only strategy illustrates why ignoring the
conditional product moment would be wrong: its best joint score is
$5/16$ despite mean score $1/2$, strictly better than guessing both
($1/4$ joint) but worse than either static specialist ($3/8$ joint).

**Attainment.** With two working bits, keep $X,B$ separately and at
the last block write $B$ if $r_G\ge\ell_G$, otherwise write $XC$;
both requested signs use that one bit. Its averaged accuracy
and joint correctness achieve the two terminal formulas by the same
diagonal calculation (before partition, $|u|=|v|=1$). No one-bit
terminal strategy can beat these: conditional on mode each coordinate's
static gain is at most the diagonal's $\max(r_G,\ell_G)$, by the
same mean/joint arguments. With a one-bit work state, write the
better fixed specialist, selected **before** data using the mode law:
either keep $B$ or keep $X$ until $C$ arrives and write $XC$.
Use the same diagonal decoder for both. Because the unserved truth
is independent and fair in this model, the mean and simultaneous
values match the two cross-block formulas.

The minimum conditions are transparent. If the relative ranking
never switches, even if numeric reliability varies, the better
static specialist already gives the terminal rate. If the mode
is previewed **before** the middle write and is available again
with block 3, one bit is sufficient to keep $B$ or $X$ as appropriate
and the gap vanishes. This preview is a genuinely extra revision of
the observation contract, not an assertion that a clever original
transducer learned a latent future mode from fair earlier signs.
Equivalently, the distinction is at the cut that separates the
two old signs from the late mode; one could expose $(X,B)$
together as a prefix block and the same cut obstruction remains.
No claim that three is the minimal number of arbitrary abstract
block labels is needed.

## Verification and connection

[OnlineOneBit.lean](OnlineOneBit.lean) covers 17 declarations including the finite partition cases,
attaining axis profiles, the weighted mixed-profile upper bound,
tilted moment bounds for adjacent joint codewords, diagonal joint
calculus, the constant-short maximum-gap inequality, and a direct
finite natural-integer check of all prefix/codebook bucket optima
at the concrete parameter point. The surrounding probability model,
public randomness reduction, conditional codeword derivation and
observation/decoder contract are the written proof. Standard Lean
axioms only; exact module kernel replay output in [LEAN_CHECK.txt](LEAN_CHECK.txt).

```sh
python3 -B verify.py | cmp - EXACT.json
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
```

The executable builds inputs/truth from primitive sign-flip tables,
exhausts 65,536 reduced concrete protocols (16 middle partitions,
256 final one-bit transition tables, 16 decoder pairs), checks
analytic formulas again on 162 finite reliability menus (including 38 strict and 124 equality cases), repeats the mode-visible decoder comparison on those menus plus the main case, and
tests the early-preview and two-working-bit attaining codecs. It
does not infer detector-noise distributions from a waveform.

The immediately preceding [BRAMS Q5 one-terminal-bit audit](https://github.com/20171806011/EM-FloatFormer/commit/24d2702c44ae8c6c580275ccaa6012ef64ec28b9)
processed earlier features before encoding and did not measure one-bit
peak work. The earlier [online versus replay result](https://github.com/20171806011/EM-FloatFormer/commit/12b54473d773db79f8a2299a04387f9ffdb46176)
used long vectors and exact/approximate window correlation.
This is a finite, matched **one versus two** cross-block distinction
for two binary questions with the same one-bit terminal budget,
driven by late reliability information. It does not extend to
arbitrary radio dynamics, memory retention periods, or empirical
independence of receiver noise.
