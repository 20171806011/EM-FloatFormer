# The setup and matched frontier

## 1. World, probe access, clock and score

Fix \(d\ge1\), a public horizon \(T\), and \(X=(X_1,\ldots,X_d)\) with
independent uniform coordinates on \([0,1)\). The **same** realization
persists throughout the experiment. Known coordinate-wise monotone instrument
charts can change at a known tick without changing the model: command the
images of the same windows and score in the fixed latent coordinate frame.
There is no renewal of the latent between measurements.

The old instrument supplies only \(Z_j=\lfloor2^{n_j}X_j\rfloor\) for known
nonnegative integers \(n_j\), not \(X_j\) or future noise. Define
\(n_\bullet=\sum_jn_j\) and \(0\le b\le n_\bullet\) an integer. The initial encoder
writes at most \(2^b\) old labels. For each tick \(t=1,\ldots,T\), an action
chooses **one coordinate** and the union of at most \(J\) disjoint half-open
intervals of that coordinate, \(J\ge1\), from a finite, predeclared menu.
The corresponding membership bit is passed through a fresh independent
binary symmetric channel with known rational crossover \(p_t\in(1/5,1/3)\).
The clock may change \(p_t\) but it is the same for every action at that tick.
A skip is also allowed, including irrevocable early stopping, but the query
still arrives at the fixed end. A stop flag may not become uncharged storage.

At a tick the previous finite label and current clock determine the chosen
command, and the label update sees the chosen command and current binary
response in that tick. Only the new finite label crosses the boundary. The
decoder receives the final label, the query \(j\), and public specifications.
There is **no** accessible command log, unchanged copy of \(Z\), analog phase,
past-receipt pointer, or information encoded in query timing. The action ROM
and public clock are fixed in advance and do not change with the hidden
episode except through their permitted label inputs. This measures persistent
label capacity, not time- or ROM-optimality; the constructive ROM can be
large. Bit counts round \(\log_2 L\) up for \(L\) labels.

For the convexified region a single public schedule seed \(U\), sampled
independently of the latent and all channel noise before the old encoding,
is available at each stage and to the decoder. It is **read-only** and cannot
be an input-dependent route, observation, or writable scratch. Its finite distribution may have real
weights; a hardware sampler with finite rational weights would implement
the corresponding approximated gains. The seedless
claims below and the exact total-capacity width lower do not require this
resource for attainment. Any other policy coins can be revealed
to a lower-bound decoder as an independent frozen tape: conditioning on
that tape makes the policy deterministic and can only help its score.
Algorithms with their own hidden coins are not thereby given an advantage
in the construction or presumed to use the seed for free.

After all reads, \(j\) is requested. The output is a forecast density for
\(X_j\); score is expected base-two log gain over the uniform prior, or
equivalently negative expected logarithmic loss with that baseline. All
targets are required **separately** on the declared prior, not on subsets
selected by receipt, earlier answers or truth. These are prior-average
risks, not worst-case-realization guarantees or zero-one classifications. Let
\(G_j\) be the expected gain. At any label an arbitrary predictive density
can only do worse than the correct conditional density, in expectation.
Finite grid endpoints (including the coarse old grid) form a common
partition; inside each product atom every admissible transcript likelihood
is constant, even under feedback. Thus scoring the conditional continuous
density against uniform is exactly scoring fine-atom posterior probabilities
against the corresponding uniform discrete prior, with a fixed volume
term. Nonuniform density inside such atoms cannot help by Jensen's
inequality. The information proof below may equally be read on those
finitely many atoms.

We fix a fair full-history reference by retaining all coarse \(Z\), with
the same predeclared menu, horizon, clock/skip rights, seed rules and
noise law. It receives neither the hidden \(X\), independent ground truth
nor extra measurements. In comparing a particular policy to full history
we may replay its commands after computing its old label from \(Z\). This
does not assume the reference must choose those commands. If a reference
allocation of the new gain \(a^\star_j\), \(\sum_j a^\star_j=C\), is fixed
before testing, its gains are \(G^\star_j=n_j+a^\star_j\). To impose per-task
regret tolerances \(\varepsilon_j\), use \(g_j=\max(0,G^\star_j-\varepsilon_j)\)
below. Allowing extra observations relative to a fixed benchmark changes
\(C\) but does not change what the benchmark sees.

## 2. Exact simultaneous gain region

Let \(C_t=1-h_2(p_t)\), \(C=\sum_t C_t\), with binary entropy in bits.
Assume the menu contains the quantile constructions in §3 and the working
label budgets can accommodate the width stated in §4 (or the reduced
width in [BLOCKS.md](BLOCKS.md)). A nonnegative target vector \(g\) can be
attained, \(G_j\ge g_j\) for every \(j\), precisely when

\[
\boxed{\quad\sum_j g_j\le b+C,\qquad
        \sum_j(g_j-n_j)_+\le C.\quad} \tag{1}
\]

The exact off-frontier region in (1) uses the declared finite public
schedule seed; it is not the unsupported convexification of a seedless
controller or an average write budget. In particular, for given \(C\),
\(\max(0,\lceil\sum_j g_j-C\rceil)\) is the exact minimum old bit budget
provided (1)'s overflow test passes and \(b\le n_\bullet\). For fixed \(b\),
the least horizon with this numeric frontier uses the first clock prefix
with \(C\ge\max(\sum_j g_j-b,\sum_j(g_j-n_j)_+,0)\), assuming the shared
menu and width are feasible for that horizon. If no reads are needed,
\(C=0\) and the formulas have their usual meaning.

### Converse for arbitrary controls, coding and optional stopping

Work conditionally on an independent random tape and denote the old label
\(M_0\) and intermediate label \(M_t\). Log-score properness gives
\(\mathbb E G_j\le I(X_j;M_T)\) for a fixed tape (with expected gain notation
here and below). Independence of prior coordinates implies
\(\sum_j I(X_j;M_T)\le I(X;M_T)\): the difference is the expected divergence
of the joint posterior from the product of its marginals. Any active probe
increments \(I(X;M_t)\) by at most \(C_t\), since conditioned on the current
label the only new input from the world is its BSC output and the update is a
function. A skipped slot adds zero. The old gain is at most \(H(M_0)\le b\),
giving the sum bound. These information bounds remain true after averaging
over the tape.

For the second bound, run the same controller on a complete transcript
\((Z,Y_{1:t})\), with its old label computed from \(Z\) and the same
tape. Conditional on one such transcript, the posterior is a product:
the prior given \(Z\) is a rectangular law, and each predetermined
action along that path multiplies only one coordinate's likelihood.
The action itself adds no information because it was derived from the
past. Thus a read of coordinate \(j\) increases only that coordinate's
full-transcript gain, by at most \(C_t\). Data processing gives

\[
G_j\le n_j+\sum_t C_t\,\Pr(\text{query coordinate }j\text{ at }t).
\]

Consequently \(\sum_j(G_j-n_j)_+\le C\). This second argument conditions on the
**true old coarse record for the bound**, not just on \(M_0\). An arbitrary
nonlinear cache can correlate coordinates, so it would be false to claim
that read \(j\) cannot help \(k\ne j\) in a controller that sees only \(M_0\).

### Constructing the allocations without enumerating policies

Put \(v_j=\min(g_j,n_j)\). The least old contribution required is
\(\max(0,\sum_j g_j-C)\). Conditions (1) say this number is no greater
than both \(b\) and \(\sum_j v_j\). Allocate that mass within
\(0\le x_j\le v_j\) (scale \(v\) if its sum is positive), and use
\(y_j=g_j-x_j\) as the fresh requirements. We can increase \(x,y\) to
fill exactly their respective budgets \(b,C\), preserving
\(0\le x_j\le n_j\), \(y_j\ge0\), and the componentwise lower targets.

The box \(\{x:\ 0\le x_j\le n_j,\,\sum_j x_j=b\}\) is the convex hull
of its integer points: if there is a fractional coordinate there are
at least two (the sum is integral), and a two-coordinate perturbation
splits the allocation into two whose expectation is the original and
with one fewer fractional entry in each child. Repeat. Each such integer
allocation stores exactly \(x_j\) leading coarse bits of coordinate \(j\).
A fresh \(y\) is attained by mixing whole coordinate lists (for example,
choose one coordinate \(j\) with weight \(y_j/C\), then use all \(T\)
reads on that coordinate; if \(C=0\), do nothing). Do **not** move or
delete slots by random billing: every realized controller uses the same
prescribed integer clock count \(T\) and fits \(b\) old bits. Reading
coordinates is only the resource allocation. How to set the actual
probes in each realization is genuinely feedback-dependent.

All deterministic saturation allocations used here have total \(b+C\);
the gain vectors lie in a \(d-1\) dimensional affine hyperplane.
Using an affine dependence to perturb mixture weights while preserving
their gain vector, iteratively removing zeros, leaves at most **\(d\)**
schedule seed values. This support bound is sharp in general: at \(T=1\),
\(b=0\), with \(g_j=C/d\), there are \(d\) coordinates that must be selected
with positive probability. A seedless one-read deterministic controller
cannot split that one whole observation. If the seed register must instead
be charged, \(\lceil\log_2 d\rceil\) extra read-only bits suffice for the
construction. In that same one-read example a fresh private coordinate draw
can attain \(g\) with \(2d\) **terminal** labels, and cannot do it with fewer
without a public seed: at capacity each used probe is balanced, its two
posteriors are distinct and nonconstant in that one coordinate, and cannot
coincide with the two from a different coordinate; if the decoder stores
less than this it strictly loses information. This counts the chosen command
during its own read tick, not as free memory between ticks.

## 3. Compute actual probes on a finite, shared action menu

The posterior has a product law for the prescribed old integer prefix
allocation. A probe targeting coordinate \(j\) with prior mass \(m\) in the
chosen window has output positive mass \(p_t+(1-2p_t)m\).
Thus its fresh information is \(h_2(p_t+(1-2p_t)m)-h_2(p_t)\), maximized
exactly for \(m=1/2\). Choose by the **current** posterior CDF, either
the lower half or the middle half. Both are legal single intervals, and
disagree on positive prior mass. After each received bit, weight the probed
coordinate by \(p_t\) and \(1-p_t\) on the opposite/agreeing regions, then
normalize. Other coordinates do not change. Every branch achieves \(C_t\),
and the conditional receipt is fair even given the entire earlier
received path. This chooses optimal probes from a real menu; there is no
preselected feedback table that has to be reconstructed before one can
use the theorem. The old label and actual bits give one natural
construction. For example the first median probe with \(p=2/9\) leads to
next median endpoints \(9/28\) and \(19/28\), not the same action. Even
though the received bits are *marginally* independent fair coins along a
successful policy, their likelihoods and probe choices share the same
latent and are not independent episodes.

For rational \(p_t=A_t/(A_t+B_t)\), fix \(D_0\) divisible by the original
dyadic old grids and all dyadic static scan grids up to the prescribed
horizon; e.g. a sufficiently large power of two. After \(t\) balanced reads,
every positive marginal slope is an old density (a power of 2 for the
construction) multiplied by a subproduct of \(2A_i/(A_i+B_i)\) or
\(2B_i/(A_i+B_i)\), \(i\le t\). Choose common integers \(P_t,Q_t\) divisible
by all these slopes' reduced numerators and denominators respectively.
If breakpoints are on the grid \(1/D_t\), cumulative masses there have
denominator dividing \(D_tQ_t\). A quantile of desired mass \(v/s\) inside
one positive-slope segment has endpoint \(a+k(v/s-F(a))/u\), slope \(u/k\);
its denominator divides \(sD_tQ_tP_t\). Set \(D_{t+1}\) accordingly (for
ordinary prefix/middle half quantiles take \(s=4\)). Include endpoint
plateaus using the first valid boundary, up to null points. All controllers
may use the one shared final grid \(1/D_T\) and the same window cap. This
is finite and independent of the realized true state or selected strategy.

A smaller sufficient *library* need not include every rational-grid
window: for each coordinate build candidate posteriors from all coarse
dyadic prefix bins, all subsets of the \(T\) read times, both possible
outcomes and both quantile options at each included read. Include the
two intervals generated at each such belief, and ordinary dyadic
threshold scan windows. At most \(O(\sum_j 2^{n_j}5^T+dT)\) positive-read
commands suffice (by summing \(\binom{T}{k}4^k\)); alternatives are still
available across every controller and phase. This is an offline enumeration
of possible rational chart parameters of a simple grammar, **not** a search
over all feedback maps. No codebook entry is updated by a hidden state.
For the resonant construction replace the quantile masses with its
predeclared finite list of rational targets. The universal grid argument,
with their common denominators, remains sufficient.

## 4. Exact information forces memory: rectangle, prefix width, positive gap

Write \(F_t=(M_0,Y_{1:t})\), reconstructing all previous chosen commands
from the fixed tape and simulated updates. This full receipt is a proof
variable, not additional controller storage. Pad skipped ticks with a
fictional independent fair bit, which the servo ignores and never stores.
They allow one common space of \(N_t=2^{b+t}\) potential transcript values.
With all statements conditional on a fixed tape,

\[
b+\sum_{s\le t}C_s-I(X;M_t)
=D_2(P_{F_t}\Vert U_{N_t})+\sum_{s\le t} C_s\,\Pr(\mathrm{skip\ at\ }s)
   + I(X;F_t\mid M_t). \tag{2}
\]
The first term is \(b+t-H(F_t)\). The identity follows by the entropy
chain rule and \(H(Y_s\mid X,F_{s-1})=h_2(p_s)\) on a read and 1 on a skip.
The score deficit at the terminal total capacity bounds (2) for **every**
prefix: the suffix can add at most its own capacities even when the
controller changes all its later probing. At exact terminal saturation,
all terms in (2) vanish. The old label is uniform over all \(2^b\) bins,
each read uses a balanced active channel, and each state's label must
retain the full posterior (if multiple histories go to it their posteriors
must be equal). Conditioning on a frozen seed at exact saturation leaves
the same conclusions almost surely. Private random choices, arbitrary
soft writes, or clever future scheduling cannot recover a *positive*
prefix deficit at this boundary.

**Old rectangle rigidity.** For individually scored marginals, exact total
saturation also forces product posteriors given every complete receipt.
Indeed \(\sum_j I(X_j;M_T)\le\sum_j I(X_j;F_T)\le I(X;F_T)\le b+C\),
and the second inequality subtracts expected total correlation. Conditional
on a fixed old label, the old support is a union of \(Z\)-atoms. Every
realized positive-noise read along a path gives strictly positive
likelihood everywhere on that support. A product posterior on the
finite coarse atoms must have rectangular support. Thus every old cell is
a Cartesian product of subsets of coarse coordinate bins and has the
same volume \(2^{-b}\). Its side cardinalities are integer powers of two:
their product is \(2^{n_\bullet-b}\); a prime factor other than two cannot
occur in any side. The side sets need not be consecutive or the same
size for different cells. This is an actual necessity for the **contents**
of the old representation, not just an entropy bound. One cannot infer
the conclusion from mutual information of separate early tasks.

For example an old parity of the two one-bit coarse bins couples their
states. With one more coordinate read it can transfer that read's
information to the other marginal as well, but each marginal obtains at
most \(C\) (old parity alone is independent of that coordinate; conditioned
on the old parity the one BSC reply has information at most \(C\) about
anything). Measuring its half-bin attains \(2C\) through that symmetry.
Storing one bin and reading the other attains \(1+C\). The gap is the
strictly positive \(h_2(p)\), which vanishes in the noiseless control.
This counterexample is not claiming that generic nonlinear encodings
always fail outside the saturation goal.

**Exact memory with separated read ratios.** Take
\(\lambda_t=B_t/A_t=(1-p_t)/p_t\), where \(B_t\) are distinct odd primes and
\(A_t\) are powers of two chosen so \(2<\lambda_t<4\); an odd prime
\(q\) and \(A=2^{\lfloor\log_2 q\rfloor-1}\) suffice. Thus the series of
formed instances stays strictly noisy with \(p_t\in(1/5,1/3)\) for arbitrary
finite \(T\). Same-old histories that first differ at tick \(s\) chose
the identical probe there; for any hidden \(x\) in their old cell,
their correctness indicators differ at that tick. Their unnormalized
likelihoods are products with the same denominators and numerators
\(\prod_{i\le t}(B_i\text{ if it agreed, otherwise }A_i)\).
Unique prime factorization recovers the complete agreement word;
the two products therefore disagree pointwise. At saturation the
histories are equiprobable, so this difference does not disappear
through normalization. Histories with different old labels have
disjoint old supports. Hence all \(N_t\) possible prefixes have distinct
posterior laws; the exact minimum crossing alphabet is \(2^{b+t}\)
at every prefix. It is achieved by the above controller, and gives a
coded bit minimum of \(b+t\). Different action choices attaining one-step
capacity cannot help evade this minimum.

**A uniform (small) positive margin.** In the separated-ratio model, let
\(\mu_t=1/\prod_{i\le t} B_i\), \(N=N_t\), and
\(\varepsilon_t=\mu_t^2/(1024N^2)\). If \(|\mathrm{label}_t|<N\) at any
\(t\ge1\), terminal sum gain is at most \(b+C-\varepsilon_t\).
There is no small-positive general performance formula away from this
boundary. This gap is **uniform over all allowed menus and encoders**,
not an empirical minimum over sampled tables.

To prove it, assume the deficit in (2) is \(<\varepsilon_t\) for one tape.
Let \(\alpha=\mu_t/16\). Use \(D_2(P\Vert Q)\ge\|P-Q\|_1^2/4\),
the elementary Hellinger bound proved in Lean in natural units and
weakened since \(\ln2<1\). All \(F_t\) masses lie within
\([(1-\alpha)/N,(1+\alpha)/N]\). A skipped branch would contribute
\(>1/(72N)\) in (2), since every leaf has mass \(>1/(2N)\) and
\(C_t\ge(1-2p_t)^2/4>1/36\). This is larger than \(\varepsilon_t\).
Thus all ticks on these positive prefixes really read. If the label
width is short, two prefixes must collide. From separate old cells their
posterior \(\ell_1\) separation is 2. From the same cell, any nonunit
unnormalized numerator ratio differs from 1 by at least \(\mu_t\):
its denominator is a positive integer at most \(\prod B_i\).
The posterior likelihood ratio multiplies this by a mass ratio in
\([1-2\alpha,1+3\alpha]\), and is still pointwise away from 1 by at least
\(\mu_t/2\). The two posteriors therefore have \(\ell_1\) separation at
least \(\mu_t/2\). Their contributions to \(I(X;F_t\mid M_t)\), using the
common posterior of their merged label and triangle/Cauchy, are at least
\(\mu_t^2/(64N)\), a contradiction. For \(t=0\) use the direct positive
entropy gap \(b-\log_2|\mathrm{label}_0|\) if the old alphabet is short.
The same lower applies after averaging over tapes because it holds for
each deterministic conditioned policy with the given label cap.
No claim of a uniform-in-\(T\) positive accuracy gap is made.

**Seedless exact top face for \(b=0,1\).** At each tick \(t\), all
\(2^{b+t-1}\) full prefixes carry equal probability, so the gain allocated
to coordinate \(j\) must be an integer count \(m_{tj}\) of those prefixes
times \(C_t/2^{b+t-1}\). Counts are nonnegative and sum to \(2^{b+t-1}\)
across the coordinates. When \(b=0\) there is no old part. When \(b=1\),
by rectangle rigidity the two old cells partition the coarse product
into a rectangle and its complement. A rectangle with two proper
coordinate sides cannot have a rectangular complement: replace each
of the two coordinates of an inside point separately by an excluded
value, producing two outside points whose coordinate projections also
force the original point into any rectangular complement. Therefore
one whole old information bit goes to a single allowed coordinate.
Conversely, use that rectangular old split (or no old split) and assign
the desired integer counts to arbitrary ordered prefix labels at each
tick, using balanced posterior probes. This gives the exact seedless top
face in these two cases with the uncompressed prefix width. We do not
claim the convexified polytope for arbitrary seedless b or the entire
suboptimal frontier at a smaller working alphabet.

## 5. Preset and finite-menu obstructions; a sharp leading preset rate

A preset controller may choose its whole read list after the old label
and seed but before receiving any new bit; later updates and decoders
can be arbitrary, unlimited if desired. In one seed/old cell, if \(t_j\)
presets use coordinate \(j\), their noiseless membership word changes
at no more than \(2Jt_j\) interval endpoints. It has at most
\(2Jt_j+1\) values. All new replies are a noisy function of the product
of these cell ranks, whatever the old codec. By sum capacity and
the coordinate prior, the total marginal gain is thus at most

\[
 b+\min\left(C,\ d\log_2(1+2JT/d)\right).
\]

This holds even for a preset controller storing all observations, even
when its old encoder correlates the coordinates, and conditional action
lists are allowed. The log upper rate is not an artifact of the proof:

* Store any \(b\)-bit product prefix and allocate roughly \(T/d\) reads to
  each coordinate; use \(m=2^k-1\) evenly spaced internal dyadic
  thresholds in its old cell, with \(2^k\le 1+\lfloor T/d\rfloor\) maximal.
  The uniform conditional changepoint \(K\in\{0,\ldots,m\}\) is corrupted
  by the independent bounded flips. Maximize the simple unweighted
  prefix score \(\sum_{i\le s}(2Y_i-1)\) to estimate it. The earliest
  maximizing \(s\) uses three integer counters, for current prefix score,
  highest score and best index. Previously finished indices are retained,
  at most \(b+O((d+2)\log(T+1))\) bits, with a known preset schedule.
* At error displacement \(\ge u\) on one side, some wrong extension of
  length \(\ge u\) has at least as many flips as correct bits. The
  exponential of its score difference with exponent
  \(\theta=\tfrac12\ln 2\) is a positive supermartingale in the extension
  length, starting at 1, with factor at most
  \(a=2\sqrt{2}/3<19/20\). Its crossing probability at lengths \(\ge u\)
  is bounded by its mean at \(u\), \(\le a^u\), via the elementary stopped
  supermartingale inequality on the finite remaining window. Each side is
  covered, independence may have unequal \(p_i\le1/3\), so
  \(\Pr(|K-\widehat K|\ge u)\le 2(19/20)^u\).
* The conditional log-loss for this cell index is at most a universal
  constant: allocate output masses by the symmetric geometric distribution
  proportional to \((19/20)^{|K-\widehat K|}\), normalized on the valid
  \(m+1\) cells, then put constant density within each cell. It has
  expected code length at most
  \(\log_2 39+38\log_2(20/19)<9\) bits from the tail bound.
  As a result the summed gain is at least
  \(b+d\log_2(1+T/d)-O(d)\) with the indicated finite working memory,
  within \(O(d)\) of the upper bound at fixed \(J\).

Thus at fixed \(d,J\), adaptive finite-label acquisition gives
\(\Theta(T)\) fresh gain whereas any preset has only \(\Theta(\log T)\);
increasing command reuse precision without using feedback cannot remove
this difference. A finite strict gap follows even before the asymptotics:
if \(m\) probes with fixed at most \(J\) windows each fall on one coordinate
and \(2^m>2Jm+1\), some noiseless binary patterns are impossible. The
unconditioned BSC tensor is invertible and sends uniform to uniform;
its inverse \(\ell_1\) operator norm is
\(\prod_s(1-2p_s)^{-1}\). The missing pattern mass implies output
\(\ell_1\) distance at least \(2(1-(2Jm+1)/2^m)\prod_s(1-2p_s)\)
from uniform, hence a strictly positive entropy gap. The selected
fixed-schedule subset can depend on the old class/seed. Each leaf arm
with enough preset reads has such a subset by the pigeonhole principle,
so a uniform lower certificate follows using \(p_s<1/3\). For example
\(J=1,m=3\) works at \(T>2d\). No statistical action-selection
advantage is claimed if the probe set can use exponentially many
windows **in one command**.

Finally, a **fixed finite library cannot sustain linear gain for
arbitrarily long**. If the whole available menu has \(A\) non-skip
commands, there are at most \(2JA\) relevant coordinate endpoints.
Even with feedback, all future receipts depend on the latent
conditionally on the old label only through this menu membership
signature. Fresh information is at most
\(d\log_2(1+2JA/d)\). In particular \(A\ge d(2^{C/d}-1)/(2J)\) for
exact saturation. The grammar upper bound in §3 shows \(\log A=\Theta(T)\)
at fixed coarse model, \(d,J\) and noise band, over horizon-indexed
menus; it is not a sharp exponent constant claim. Analytic closure
here is an arbitrary finite concatenation with its one predeclared
menu, not an unlimited promise with a frozen menu of finite size.

## 6. Prior art and boundaries

Posterior-balanced queries and one-step entropy capacity are classical:
[Jedynak, Frazier & Sznitman (2012), Theorems 1–2 and §4](https://people.orie.cornell.edu/pfrazier/pub/2011_JedynakFrazierSznitman_20questions.pdf)
already give the full-history entropy-optimal median and a different
nonadaptive dyadic strategy with increasingly many intervals in one
query. Their separate marginal objectives in §5 are also relevant.
The bounded-window restriction here is essential, rather than a
general adaptivity claim. [Kaspi, Shayevitz & Javidi](https://arxiv.org/abs/1611.08959)
study search resolution for measurement-dependent noise with different
allowed sets and performance criterion. [Kara & Yüksel](https://www.jmlr.org/beta/papers/v23/20-1152.html)
study finite-memory approximation under filter stability in POMDPs,
not this sharply saturated finite-label profile. No priority claim
for the combined effects was established.

This work is distinct from the frozen EM-FloatFormer release
[01 ordered](https://github.com/20171806011/EM-FloatFormer/blob/de92108516093110db5b3c6415af99852baf3c77/research/lv5-causal-memory-dec14/01-ordered/README.md)
(staged calibration bands, independent episodes),
[02 selection hardness](https://github.com/20171806011/EM-FloatFormer/blob/de92108516093110db5b3c6415af99852baf3c77/research/lv5-causal-memory-dec14/02-complexity/README.md)
(finite graph-induced conflict predicates), and
[07 factor frontier](https://github.com/20171806011/EM-FloatFormer/blob/de92108516093110db5b3c6415af99852baf3c77/research/lv5-causal-memory-dec14/07-valued-frontier/README.md)
(given a bounded-width factorization). No contradiction of generic hardness
or claim that those theorems arise by specialization. The shared path uses one continuously
conditioned hidden state, no independent episode product recipe, and
the optimal vector need not be found by dynamic programming. The
terminal risk is a proper density score with fresh independent
coordinate-local noise. Discrete atoms can make half-mass cuts
unavailable, e.g. a simple four-state threshold experiment; a finite
0–1 oracle cannot validate this theorem. Arbitrary coupled dynamics or
non-coordinate sensors can change both implications in the rectangle
argument. Selection after observed truth, unbounded shared storage,
charged randomness policies not covered above, and clipped absolute
errors need separate work. [PREREG.md](PREREG.md) is a prospective,
unexecuted independent-truth test.

