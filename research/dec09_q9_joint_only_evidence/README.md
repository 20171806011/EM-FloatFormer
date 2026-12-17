# Q9: a new observation can resolve the joint answer without changing any fact forecast

**Result.** A genuinely new one-window report can improve the chance of getting
an entire binary answer right even when, **at every observed report**, every
individual posterior and even every pair posterior equals its old value.
For four unresolved fair binary facts with all pair posteriors protected,
the exact optimum at allowed alphabet sizes $K=1,2,3,\ge4$ is
**$1/16,1/8,5/32,1/6$**. With a deterministic report, the maximum is only
$1/8$ for any $K\ge2$. With the same fully used 16-symbol alphabet,
two reports that preserve all pairs and give *identical mutual information*
can nevertheless give **$1/31$ versus $1/62$** success on the whole vector.
A third report strictly reverses the Shannon ranking.

## 1. The relevant decision and the memory boundary

Fix a pre-read shared-cache stratum. The residual answer $X$ consists of $n$
unresolved genuinely uniform bits, $X\sim\mathrm{Unif}(\{0,1\}^n)$ **given that
stratum**. Already known facts need not be part of $X$. A candidate new window
uses one report $Y$ from a finite specified conditional law $P(Y\mid X)$,
with at most $K$ outputs. It is acquired after the cache is sealed. There is
no raw reread, extra source-dependent side field, post-inspection selection
among reports, or access to the sensor's internal coins. Think of a design
where a later independent civilian pilot transmits a masked relation of the
old facts under this registered law. This is an exact abstract channel test,
not evidence that arbitrary RF apparatus produces that channel.

An **individual** forecast stays fixed when
$P(X_i=1\mid Y=y)=1/2$ for every $i$ and positive-probability $y$. The stronger
**pairwise** protection requires each $P(X_i,X_j\mid y)$ to be the uniform
four-entry table, in addition to the singles. Under these protections all
truthful marginal forecasts literally coincide before and after the report,
so any proper marginal loss (including Brier or marginal log score) stays
unchanged **on each realized case**, not just on average. Fixed-tie
per-coordinate decisions also stay unchanged. The actual joint likelihoods
are allowed to change.

A separate, explicitly typed **all-correct** decision has optimum
$$
V(Y)=\sum_y P(Y=y)\max_x P(X=x\mid y)
    =\sum_y\max_x P(X=x,Y=y).
$$
This decision need not concatenate the separately reported per-coordinate
MAP decisions. If the benchmark requires the joint answer to be exactly
the concatenation of those same unchanged answers, improvement is
logically impossible. The distinction is between unchanged marginal
forecasts and a **new structured joint action**, not permission to change
irrelevant stored facts.

For any old prior $p$, not necessarily uniform, the improvement relative to
a fixed prior MAP $x_0$ is exactly
$$
V(Y)-p(x_0)=\mathbb E_Y[
          \max_x P(X=x\mid Y)-P(X=x_0\mid Y)].
$$
It is strictly positive iff $(P(X=\cdot\mid Y))$ dislodges that old MAP
(on a positive-probability set). Equivalently, zero gain means some,
hence **every**, old MAP remains a posterior MAP almost surely
(ties count as remaining a MAP). This condition is about the physical
target and the chosen decision head, not raw signal variance. For
identically priced windows and an all-correct decision, compare these
gains; with priced reads use the externally fixed loss/fee. Exact
one-guess probability versus Shannon information is a standard distinction
(e.g. [Smith's opposite-order examples](https://cs.au.dk/~askarov/lbs-course/2017/reading/fossacs09.pdf));
the additions here are the **same-cache, low-order posterior constraints
and sharp alphabet budgets** under which the difference can arise.

## 2. Sharp alphabet accounting

Under the uniform pre-read prior,
$$V(Y)=2^{-n}\sum_y \max_x P(Y=y\mid X=x)\le K\,2^{-n}.$$
In the deterministic case this is equality with the number of realized
outputs in place of $K$: one possible true state per label can be guessed
correctly and all states started equally likely.

**Singles protected, all $K$.** An atom probability in a posterior
cannot exceed $1/2$, since each whole answer is contained in one of its
single-bit events. Pair each state with its bitwise complement. A report
can group these $2^{n-1}$ complement-pair classes arbitrarily into
$\min(K,2^{n-1})$ nonempty groups. Each group has uniform single bits,
and the deterministic label-count argument attains
$$V_{1,n}(K)=\min\{K/2^n,1/2\}.$$
This holds even when stochastic reports are allowed.

**Pairs protected.** Let $D$ be Hamming distance to any one chosen guess.
Within any posterior with uniform pair marginals, $E[D]=n/2$ and
$E[D(D-1)]=n(n-1)/4$. Consequently $T=n+1-2D$ has $E[T^2]=n+1$.
An exact hit has $T^2=(n+1)^2$. If $n$ is odd the smallest $T^2$ is zero,
so the hit probability is at most $1/(n+1)$. If $n$ is even all $T$ are
odd, hence $T^2\ge1$, improving the bound to $1/(n+2)$.
Writing $d_n=n+1+1[n\text{ even}]$,
$$V_{2,n}(K)\le\min\{K/2^n,1/d_n\}.$$
The underlying atom problem is the $k=2$, fair-bit case of the
[known $k$-wise independent maximum-atom problem](https://arxiv.org/abs/0801.0059).

**Attainment of the pair cap and of the label-limited branch.**
The cap $1/d_n$ is feasible under a single report with $K\ge2^{n-2}$
for $n\ge2$:

- For odd $n=2j-1$, the noise $E$ has probability $1/(2j)$ at zero
  and the remaining mass uniformly on distance-$j$ bitmasks.
- For even $n=2j$, use mass $1/(2j+2)$ at zero, $1/2$ uniform mass on
  the distance-$j$ layer, and $j/(2j+2)$ uniform mass on the distance-$(j+1)$
  layer.

The first two distance moments in both cases are the fair pair moments,
so exchangeability implies every noise bit and pair is fair. Choose $Y$
uniform on the subcube varying $n-2$ bits and fixing the other two to
zero, independently of $E$, and set $X=Y\mathbin{\oplus}E$. The two
unshifted prior bits are uniformly distributed together, and the remaining
ones have independent uniform XOR masks from $Y$, so the overall prior
is uniform. This joint law defines a valid forward channel $P(Y\mid X)$.
Given $Y=y$, the exact posterior is the translated noise law; its maximal
atom attains the cap. No extra side-read sees $E$.

For the small-alphabet branch, let $k=\lceil\log_2(n+1)\rceil$ and take
the binary linear code of length $n$ formed by $n$ distinct nonzero
linear forms of a uniform $k$-bit seed, including a basis. The code
has $2^k$ points and each pair of linear forms is independent. Every
coset and union of cosets is pairwise fair. Partition the $2^{n-k}$
cosets into $K$ groups to attain $K/2^n$ for $1\le K\le2^{n-k}$.
If $n=2^k-1$ or $n=2^k-2$, then $d_n=2^k$ and this proves the
**complete curve** $V_{2,n}(K)=\min(K/2^n,1/d_n)$ for all $K$ in these
lengths. It does not assert the simple upper envelope at other
intermediate alphabets.

## 3. The exact four-fact exception, including the three-symbol gap

For $n=4$, fair pair projections require every nonempty deterministic
cell to have a multiple of four elements. The atom bound requires at
least six elements, hence each cell needs at least eight. The known
coset construction gives exactly two cells of eight, so deterministic
reports hit $1/8$ and cannot do better for any larger permitted alphabet.
This does not say that adding noise to that same deterministic observation
improves it: the stochastic read is a **different legal channel**, not
a garbling of the old one.

Stochastic $K=1,2$ attain the label bound. $K\ge4$ already attain
$1/6$ by the subcube construction. For $K=3$, the exact rational
certificate checks a strict gap below the atom bound:

1. Write $p_y(x)=P(Y=y\mid X=x)$. The constraints are $p_y(x)\ge0$,
   $\sum_y p_y(x)=1$, and $\sum_x p_y(x)\chi_m(x)=0$ for the ten
   single/pair Walsh signs $\chi_m(x)=(-1)^{\mathrm{popcount}(x\mathbin{\&}m)}$.
   For fixed guesses $g_y$, score is $\sum_y p_y(g_y)/16$.
   Repeated guesses cannot exceed the two-guess bound $2/16$ by the prior
   masses of the guessed states.
2. Any distinct guess triple reduces by XOR translation, coordinate
   permutation and report relabeling to one of six classes. In each
   coordinate either all three bits agree or exactly one of the three
   people differs. Counts $a_i$ of coordinates where guess $i$ differs
   satisfy $d_{ij}=a_i+a_j$. The three distances, up to permutation,
   determine the unordered counts and also the number of common
   coordinates. That proves the class reduction; all 560 triples are
   additionally checked by an explicit symmetry orbit enumeration.
3. For a representative, `certificates.json` gives scaled integer functions
   $\lambda_x$ and $\mu_{y,m}$ satisfying
   $\lambda_x+\sum_m\mu_{y,m}\chi_m(x)\ge8\,1[x=g_y]$.
   Multiply by $p_y(x)\ge0$, sum over $y,x$, and cancel the Walsh contributions.
   The resulting bound is $\sum_x\lambda_x/(8\cdot16)$.
   The respective exact numerators for distance triples
   $(1,1,2),(1,2,3),(1,3,4),(2,2,2),(2,2,4),(2,3,3)$ are
   $20,16,20,16,16,16$. A half-integer primal channel in the
   $(1,1,2)$ file matches $20/128=5/32$.

A numerical search located the weights; the deliverable relies only on
the independently checked **exact** feasible weights, not on a numerical
optimizer, external LP tolerance or empirical frequency.

## 4. Full-support, same sixteen symbols, equal Shannon information and reversed ranking

Use $n=7$ and the 16 cosets of the eight-point pairwise-fair linear
code. Their label $L$ is uniform. Read $Y=L+N\pmod{16}$ with independent
registered $N$. Every conditional $X$ within each coset is uniform, so
for every report each pair posterior is a mixture of pairwise-fair
cosets and stays exactly fair. All report probabilities are $1/16$,
the channels have all positive $P(Y=y\mid X=x)$, and they have the same
one-report cost and alphabet. The truths and input prior are identical.

Choose the two positive noise weight lists (entries divided by 31):

| Law | 16 weights (value × count) | Whole-vector Bayes success |
|---|---|---:|
| A | $8\times1$, $2\times8$, $1\times7$ | $1/31$ |
| B | $4\times5$, $1\times11$ | $1/62$ |

For both, $H(N)=\log_2 31-40/31$ because the weighted sum of dyadic
exponents is exactly 40. Thus $I(X;Y)=4-H(N)$ is exactly equal, while
$V(Y)=\max_z P(N=z)/8$ differs by a factor two. For a strict reversal,
replace A's noise law with its half-mix with the uniform 16-symbol law.
Its entropy strictly increases, so its mutual information is **lower**
than B's. Its whole-vector success is still $159/7936>1/62$.
Even perfect joint log-score improvement ranks these two differently
from the decision's success criterion. This is not inconsistent with
Blackwell comparison: an information scalar is not an ordering over
all fixed losses.

## What to score next

Use a same-parent independently labeled *joint* target vector and
prespecify score types before revealing each candidate report. Retain
(1) per-fact and selected pair calibration/answers, (2) joint exact-match
or task-specific structured loss, and (3) independently supplied one-read
costs. Explicitly score a dependence-only positive control and an
independent-control report at equal budgets. A reported vector must not
be assembled from unrelated successful per-fact trials, and coupling in
already sealed truth cannot be reconstructed by changing answers after
the fact. For real signals, check the conditional laws on pre-read
strata, not just pooled marginal accuracy. The synthetic side report
here is actually drawn from a conditional joint law, not obtained by
relabeling the old cache. Whether a lawful independently calibrated
physical window behaves this way remains to be tested.

This does not diagnose the measured decline in
[the Wi-Fi single-bin versus whole-panel replay](https://github.com/20171806011/EM-FloatFormer/blob/330c452f9d0c7e4f237b981796f853c7df2bf5af/research/observation_to_operator/real_replay/README.md).
It is distinct from [Q13's invalid edits and integrity](https://github.com/20171806011/EM-FloatFormer/commit/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26),
[Q20's score-incentive mechanism](https://github.com/20171806011/EM-FloatFormer/commit/9a81ca9205ad4ee4e0755041f2cb4e636b58b027),
and the [earlier Q6 higher-order source-law cache test](https://github.com/20171806011/EM-FloatFormer/commit/c82e5d0f775ea7a87f567e790c54b25249c643af).
Here the old law and cache strata are the **same**, the observations
are lawful new conditional experiments, and the change is in posterior
dependence and complete-answer utility, not in one field's proper score.

## Reproduce

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --version
lean --trust=0 -DwarningAsError=true JointEvidence.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The checker uses only Python's standard library, exact fractions and
integer Walsh signs. Lean 4.19 verified 12 declarations: scaled
odd/even atom algebra, both layer moments, nonnegative weighting,
all finite guess classes after translating one guess to zero, six
dual certificates, three-report primal columns/moments/gain, and the
equal-entropy integer ledgers. The stochastic model reduction, Walsh
and entropy interpretations, affine symmetry argument and decision
semantics are proved in prose, not formalized end to end. No
`sorryAx`, hidden real RF acquisition, host run, or new spend.
