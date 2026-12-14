# The support geometry of a late parity question

## 1. World, resource model, quantifiers

A history is any $s\in H=\mathbb F_2^N$. Before any task or mode has
been revealed, one deterministic encoder must lock a label $E(s)$
from an alphabet of size at most $K$. A late task names a mode $r$
from a fixed nonempty finite list and a mask $q\in H$, and asks for
$q\cdot s$. Mode $r$ supplies a known binary linear map $T_r$ of rank
$d_r$, written in independent coordinates. **A probe, not a free
observation**, returns

$$
                  \ell\cdot T_r s \oplus Z,
          \qquad Z\sim\mathrm{Bernoulli}(p),\quad 0\le p\le 1/2 .
$$

Any $\ell\in\mathbb F_2^{d_r}$ is selectable. Each use has independent
noise, including repetitions. A zero mask is harmless and can be
simulated with a private coin. The post-lock controller sees only the
label, public design, mode, task and its own fresh coins and probe
receipts. In a parallel round all masks are chosen before any receipt.
In a sequential round a later mask may depend on earlier receipts.

Minimize the **maximum over $(s,r,q)$** of the error probability;
only the private decoder randomness and channel noise are averaged.
Coins are independent of the hidden history. The adversary need not
choose its task independently of the history. No running-time,
read-only codebook, or post-lock work-space charge is imposed.
A query is one output bit; success is not simultaneous recovery of the
history. The source does not change during the probes. We optimize the
encoder and one controller together. In particular, a different old
encoder for each possible late task is not allowed.

The assumption of a *deterministic* locked label is substantive. For
example, in §4's seven-mode problem, let decoder and encoder share a
uniform random choice of a mode to omit, hidden from the adversary.
Use the punctured code of §4 on the other six modes and guess on the
omitted one. This needs three old bits and at most one probe, and has
risk at most $1/14+6p/7$, already smaller at $p=0$ than the
deterministic-encoder optimum. This variant is **not** our theorem.

## 2. General cell theorem and a sharp one-probe obstruction

### 2.1 A task-derived feasible cell

Treat $C\subseteq H$ as a proposed old label. Fix a mode $r$, task
$q$ and nonnegative, unnormalized weights $\mu_s$ on $C$. Write
$y_s=q\cdot s$. Define the following functions of the weights:

$$
 L_0(\mu)=\min\left\{\sum_{s:y_s=0}\mu_s,\sum_{s:y_s=1}\mu_s\right\},
\qquad
 L_j(\mu)=\min_\ell\sum_{i=0}^1
       L_{j-1}\big((\mu_s P(i\mid\ell,T_rs))_{s\in C}\big).
$$

Here $P(i\mid\ell,z)$ is $1-p$ when $i=\ell\cdot z$, else $p$.
This is a Bayes decision recursion: the two child measures already
include each branch's probability. Randomization cannot improve a
linear Bayes objective over deterministic decisions. Parallel access
uses a single minimum over a mask tuple followed by a sum of $L_0$
over the corresponding product-likelihood branches. Fewer probes can
be padded by ignored observations.

For either rule put
$V_j(C)=\max_{r,q}\max_{\mu\in\Delta(C)} L_j(\mu)$.
By finite minimax, for each $(C,r,q)$ this maximum over priors is the
minimum worst-source error using randomized query-time rules. Indeed,
fixing the entire post-lock random tape gives a finite deterministic
tree, and conversely a mixture of trees is implementable. The
maximizing prior supplies a policy-independent lower bound. The
recursion gives a Bayes best response without enumerating whole
feedback trees; a finite matrix game or a constraint formulation with
these best responses yields an attaining mixture. Distinct triples
$(C,r,q)$ select branches of one decoder; no old bits are needed to
choose between late tasks.

**Theorem 1 (cover, composition, and rate).** For tolerance
$\varepsilon$ let $\mathcal C$ consist of all nonempty cells with
$V_j(C)\le\varepsilon$. The exact minimum old alphabet is the least
number of such cells covering $H$. If instead there are $m$ blocks,
one *index* is disclosed late along with its mode and task, and every
probe concerns that index only, the exact old alphabet is the least
number of boxes $C_1\times\cdots\times C_m$, $C_i\in\mathcal C$, covering
$H^m$. In particular with $a=\max_{C\in\mathcal C}|C|$ and
$F=2^N$, the minimum number $K_m$ satisfies

$$
 (F/a)^m\le K_m\le
    \left\lceil(1+m\ln F)(F/a)^m\right\rceil,\qquad
 \lim_{m\to\infty}m^{-1}\log_2 K_m=N-\log_2 a .
$$

*Proof.* Every old fiber projects to a feasible cell in every block:
any projection point has a witness in that fiber, and for its named
index the decoder sees no other block. This also gives the volume
lower bound. Conversely, take the first containing box in a fixed
cover as the label. Its named factor has an attaining controller,
which is valid on the actual subcell. Feasibility is hereditary and
translation invariant: a known shift changes target and mask
responses by known flips, including inside a feedback loop. Translate
one largest cell independently in each factor. A random translated
box covers each point with probability $(a/F)^m$. With the displayed
number of independent boxes the expected uncovered count is at most
$F^m \exp(-(1+m\ln F))<1$. Hence a fixed deterministic cover exists.
This is not an efficient construction claim. The exact one-block
examples below have explicit codes. ∎

### 2.2 When a nonlinear one-probe encoder provably cannot help

Let $d=\max_r d_r$, let $D$ be the largest even integer at most $d+2$,
and let

$$
 h=\max\{\dim U:U\le H,\ U\cap\ker T_r=\{0\}
             \text{ for every }r\}.
$$

If $D\ge4$, take $m_D$ to be the largest odd integer at most $D/2$,
$g_D=D-m_D$, and define the threshold

$$
 \Psi_D(p)=\min\left\{p+\frac{1-2p}{D},\
             \frac{1+(g_D-2)p}{g_D+1-2p}\right\}.
$$

If $D<4$, set $\Psi_D(p)=1/2$.

**Theorem 2 (one-probe kernel regime).** When
$p\le\varepsilon<\Psi_D(p)$ the minimum alphabet is exactly
$2^{N-h}$, even without restricting the encoder to be linear. In the
block problem the exact number is its $m$th power. For a linear or
affine encoder alone the same conclusion holds for *any* positive
probe allowance when $p\le\varepsilon<1/2$.

*Proof.* Cosets of a maximizing $U$ suffice. In a given coset write
$s=s_0+u$ using a known representative. Each $T_r|_U$ is injective,
so every target linear form on $U$ factors through it. The decoder
takes one corresponding parity and corrects the known offset.
A same-label pair with identical view but opposite requested bits
forces worst risk at least $1/2$ by identical transcript laws. Such a
query always exists for distinct histories. This proves the affine
lower bound by applying it to the encoder kernel; for several blocks
each kernel projection has dimension at most $h$.

Consider any feasible cell $C$ with distinct views within each mode.
If the difference span of $C$ includes a nonzero vector in $\ker T_r$,
there is an even subset of $C$ whose sum is nonzero and whose views
sum to zero. Extract a minimal dependent set of the augmented columns
$(1,T_r s)$ with nonzero original sum: repeatedly split any nonminimal
dependence into disjoint dependences, retaining a nonzero original
sum. Its size $c$ is even, $4\le c\le D$, and its original points are
affinely independent (any proper relation would descend to the
views). Thus linear target queries, up to a global flip, realize
**every** binary truth pattern on these points. Affine functions of
the views realize exactly the even-weight words, by rank $c-1$.

Here is the exact local one-probe game on this circuit. An odd pattern
with minority size $b\le c/2$ and majority size $g=c-b$ has value

$$
 A\wedge B,\qquad A=p+\frac{1-2p}{c},\qquad
 B=\frac{1+(g-2)p}{g+1-2p}.
$$

For $A$, pick uniformly one input on which to flip the target into an
even word and measure its affine realization; any constant sensor can
be simulated with noise. For $B$, with probability $g/(g+1-2p)$ do
the same but choose the erroneous position uniformly among majority
points, otherwise return the majority value. This equalizes risk.
For the lower bound every nonconstant one-probe rule is a noisy affine
bit disagreeing somewhere; a constant answer misses one class. When
$A<B$, the uniform prior works since $b/c\ge A$ (multiply through the
denominators). Otherwise put total mass $B$ uniformly on the minority
and $1-B$ uniformly on the majority; $B\le1/2$ and
$B/b\ge (1-B)/g$, and $p+(1-2p)(1-B)/g=B$. Both rule types have risk
at least $B$. The completely noisy endpoint follows by guessing.

The worst odd pattern has largest possible odd $b$. As $c$ increases
through even integers, the corresponding $g$ is nondecreasing, so
the worst circuit value is nonincreasing and at least $\Psi_D(p)$.
Below that threshold every difference span is admissible for $h$.
Thus every projected cell has size at most $2^h$, completing the proof.
This threshold is derived from an exact local game; the converse above
the threshold is not asserted for every collection of menus. ∎

If $\varepsilon<p$ and there are at most two probes, a stronger
pair bound in §5 forces full retention. No statement about three or
more repetitions follows from that pair bound.

## 3. Seven late linear menus

Now $x,y\in V=\mathbb F_2^3$, $s=(x,y)$ and all
$u\cdot x\oplus v\cdot y$ are targets. The seven nonzero $r\in V$
specify the menus

$$
 T_r(x,y)=(x\bmod\langle r\rangle,\ r\cdot y)\in\mathbb F_2^3 .
$$

Use two quotient coordinates by clearing the highest nonzero pivot
of $r$ in $x$ and removing that coordinate. Equivalently sensors can
measure any parity of $x$ orthogonal to $r$, any multiple of $r\cdot y$,
or their sum. For mode $r$ the kernel is
$\langle r\rangle\times r^\perp$. Write $Q_0(x,y)=x\cdot y$.

A same-label pair is separated by every menu exactly when

$$
       Q_0(s+s')=(x+x')\cdot(y+y')=1 .
$$

Indeed, if $x+x'\ne0$ the only possible collision is in mode
$r=x+x'$. If $x=x'$, a nonzero mode orthogonal to $y+y'$ exists.
Call a set satisfying this pair condition a **packet**. Any cell
of risk below $1/2$ is a packet, regardless of how many probes it
uses. Both coordinate projections of a packet are injective; hence
its size is at most eight. At least eight labels are necessary.

A linear subspace that is a packet has dimension at most two. For
three independent vectors in it, all three must have $Q_0=1$ and
each pair must have polar product
$B(s,t)=Q_0(s+t)+Q_0(s)+Q_0(t)=1$. The sum of the three then has
$Q_0=3+3=0$ in $\mathbb F_2$ and is nonzero, a contradiction.
Equality holds: set $L(a,b,c)=(a+b,b,0)$ and use

$$
               E_4(x,y)=(x_3,\ y+Lx).
$$

Its kernel is the graph of $L$ on $x_3=0$, a packet since
$a+ab+b=1$ there for $(a,b)\ne(0,0)$. By Theorem 2 this encoder
needs only one target-dependent probe of risk $p$. Here $D=4$ and
$\Psi_4(p)=(1+p)/(4-2p)$.

## 4. One missing mode and nonlinear rigidity

If any nonzero mode $d$ is removed, put
$E_d(x,y)=y+A_dx$. Choose the matrix so that

$$
 r\cdot A_dr=1+\prod_{i=1}^3(1+r_i)
                 +\prod_{i=1}^3(1+d_i+r_i).
$$

The right side vanishes at $0,d$ and is one elsewhere. The two cubic
terms cancel and the constant term is zero, so it is a binary
quadratic form (diagonal terms supply linear monomials). An explicit
upper-triangular choice has diagonal entries $d_j\lor d_k$ with
$j,k\ne i$ distinct, entries $(12,13,23)=(d_3,d_2,d_1)$, and zeros
below. On the kernel of $E_d$ the only possible nonzero alias in
mode $r$ has difference $(r,A_dr)$, ruled out for $r\ne d$. Thus
three linear old bits and one probe suffice on every nonempty proper
subfamily. No fewer bits work because each rank-three view has
eight histories per view value.

For all seven modes there is instead a nonlinear code with eight
labels. Write $x=(a,b,c)$ and define

$$
 Q(x)=(bc+a+b+c,\ ac+b+c,\ ab+c),\qquad E_3(x,y)=y+Q(x).
$$

Expansion gives
$t\cdot(Q(x+t)+Q(x))=1+\prod_i(1+t_i)$.
Thus every fiber is a packet of size eight. For fixed label $m$
and mode $r$, the hypothetical view $z=T_rs$ parametrizes this
whole fiber bijectively. To reconstruct a hypothetical history from
$z$, use the two possible lifts of its quotient coordinates, which
differ by $r$. Exactly one satisfies $r\cdot(m+Q(x))=z_3$.
This enumerates a public truth table from $m,r,u,v$, **not**
from an observed full view. Only the chosen masks see the history.

Any full packet, translated to include the origin, is the graph
$y=f(x)$ of a permutation with $f(0)=0$. Put $A=f+Q$. Subtracting
the pair identities gives $x\cdot A(x)=0$ and
$x\cdot A(t)=t\cdot A(x)$. Testing against every $t$ yields
$A(x+x')=A(x)+A(x')$. Thus all full packets come from $Q$ plus an
alternating linear map, up to translation.

At eight labels every feasible cell must have size eight. In the
fiber of $(0,0)$ fix the public mode $r=(0,0,1)$ and ask for $x_3$.
The three hypothetical view coordinates are
$(a,b,c+ab+\lambda a+\nu b)$ for known $\lambda,\nu$.
Conjugating probe masks by an invertible linear change of coordinates
reduces the task to

$$
                         F(z)=z_3+z_1z_2 .
$$

Hence this same late mode and target, not an inferred linear
encoder, supply the hard witness at every feasible three-bit code.
For nine labels a full packet still occurs by counting; translate
the fiber first. Affine input offsets are known flips at the decoder.

## 5. Binary-budget minimax proof, including strictly noisy probes

### 5.1 Construct one decision rule from the late question

On any full packet both $x$ and $y$ are permutations of the
hypothetical view $z$. Thus every coordinate of the original history
has even truth weight, and so does every parity question. A Boolean
function on three bits has even weight exactly when its algebraic
normal form has degree at most two: XOR its eight values to extract
the cubic coefficient. Write the question as a function of view bits
$(a,b,c)$:

$$
        k+A a+B b+C c+D ab+E ac+G bc .
$$

If $D=0$, read $c$ first; conditioning on it leaves an affine form.
If $D=1$, read $t=a+G c$. Replace $ab+Gbc$ by $tb$ and $ac$ by
$(t+G)c$. The conditional answer is
$k+A a+(B+t)b+(C+E(t+G))c$. In either case we have an exact clean
plan with first mask $a_0$ and conditional answer
$b_t\cdot z+k_t$.

**Random tilt.** On receipt $t=a_0\cdot z\oplus Z_1$, draw a private
fair bit $\rho$. Read the mask $b_t+\rho a_0$ and correct the second
receipt by $k_t+\rho t$. When $Z_1=0$, only the second noise matters.
When $Z_1=1$, the output is fair, because $\rho$ occurs with coefficient
one. The pointwise error is $(1-p)p+p/2=3p/2-p^2$. With only one
probe, guess $t$ privately and uniformly instead of using a first
probe. Apply the same tilt and correction with an independent $\rho$;
error is $p/2+1/4$. The latter also works with a parallel budget of
two. The rule uses no knowledge of $p$.

### 5.2 A matching distribution against all depth-two trees

On the hard eight-point task $F$ of §4, use uniform view $z$. Fixing
all private coins yields a first parity $a(z)$, a second parity
$b_t(z)$, and a binary output function $d_t$ of the second receipt,
where $t$ is the first receipt. Parallel means $b_0=b_1$. Define
$e_{ij}$ to be the number of mistakes over the eight inputs if
the two noise flips were $i,j$.

For each input all four flip pairs produce all four transcripts
exactly once. Since $F$ is balanced, $\sum e_{ij}=16$. To compare
the two diagonal counts, define

$$
 g_t(z)=
 \begin{cases}
 d_t(b_t(z)),& a(z)=t,\\
 1+d_t(1+b_t(z)),& a(z)\ne t .
 \end{cases}
$$

If $d_t$ is constant this is affine in $a$; otherwise it is simply an
affine function of $b_t$. Every affine function has Hamming distance
at least two from the balanced nonaffine $F$ (weights are even). At
each input the sum of the two disagreement indicators for $g_0,g_1$
is one plus the clean mistake minus the double-flip mistake.
Consequently $8+e_{00}-e_{11}\ge4$.

For parallel probes $e_{00}\ge2$ as well. A deterministic function
of two binary linear probes on the cube has even truth weight. If
it were this balanced task, either the ranks collapse to at most
one or the resulting two-bit function is balanced; both imply an
affine function. One probe is a special case.

Set $n=p,\ w=1-2p$ or use proportional nonnegative weights and
normalize by $(2n+w)^2$. The numerator of the uniform expected
error multiplied by $8(2n+w)^2$ is

$$
\begin{aligned}
 &(n+w)^2e_{00}+n(n+w)(e_{01}+e_{10})+n^2e_{11}\\
 &\qquad =16n^2+nw(16+e_{00}-e_{11})+w^2 e_{00}\\
 &\qquad \ge 16n^2+12nw+
           \begin{cases}0&\text{adaptive},\\ 2w^2&\text{parallel}.\end{cases}
\end{aligned}
$$

The witness does not depend on the random tape or on $p$. Averaging
over the tape and passing from average to maximum proves the matching
lower bounds. The feedback gap is $(1/2-p)^2$.

**Fewer or more old bits.** Below eight old labels some two
histories in one cell have identical full view in a mode; ask a
parity separating them to force at least half error. An affine code
with fewer than four old bits has the same defect for all seven modes
taken jointly. With fewer than 64 labels, take any two distinct
same-label histories and ask for a separating parity. Even if their
views differ, the sum of their four-flip mistake counts is four, and
$e_{11}\le2$ on this pair. Substituting four in place of 16 in the
preceding identity gives at least $4n^2+2nw=2n(2n+w)$, so worst
error is at least $p$ with at most two probes. §3 attains this at
16 labels. No measurements and a noninjective cache force half
error; 64 labels retain the exact history.

## 6. All alphabet sizes, not just powers of two

For fixed $K$ let $k$ refer to the least possible *maximum packet
size* in a cover (except the row $16\ldots63$, where 4 denotes a
sufficient cap, not necessarily the smallest). Set

$$
 S=\tfrac14+\tfrac p2,\qquad A=\tfrac32p-p^2,\qquad
 B=1+4p-4p^2 .
$$

The exact frontier for all queries is:

| $K$ | $k$ | one | parallel | adaptive |
|---:|---:|---:|---:|---:|
| 1–7 | – | $1/2$ | $1/2$ | $1/2$ |
| 8–9 | 8 | $S$ | $S$ | $A$ |
| 10 | 7 | $S$ | $(1+2p)(2+6p-9p^2+2p^3)/(11+10p-16p^2)$ | $A$ |
| 11–12 | 6 | $S$ | $B/(6-4p)$ | $A$ |
| 13–15 | 5 | $(1+p)/(4-2p)$ | $(2p-p^2)B/(1+8p-8p^2)$ | $(4p-2p^2)/3$ |
| 16–63 | 4 | $p$ | $p$ | $p$ |
| ≥64 | 1 | 0 | 0 | 0 |

This section uses **finite exact computational certificates** in
addition to the written derivation. It is not claimed as Lean-checked.

### 6.1 Why the local game is controlled by size at five points and above

Translate a packet of size $k$ to include zero and name the remaining
vectors $v_i$. Their polar Gram matrix has zeros on the diagonal and
ones off it. A binary dependency among them has coefficient vector
constant in all coordinates: pair with each $v_i$ to see that each
coefficient equals their sum. A nontrivial relation can only be the
all-ones relation, and only when $k-1$ is odd. For $k=5,7$ the
vectors are independent. For $k=6$, the putative sum of all five
would have $Q_0=5+\binom52=1$, impossible for zero. For $k=8$ the
seven vectors span six dimensions with exactly that one relation.
Thus at $k=5,6,7$ the original parity queries, up to an output flip,
realize **all** colorings. At $k=8$ they realize all even colorings.
The projections in any one mode are $k$ distinct points of the
binary cube.

For $5\le k\le7$ the complement has at most three points, all
affinely independent. An affine change can therefore take the
projected support to any prescribed $k$-subset. Such changes cost
nothing: pull each mask back through the linear part and account
for the translation by flipping the relevant branch and/or output. The CPU verifier checks all 1,344 affine cube
maps with either output sign on each active recipe prototype,
including all four noise-flip combinations.
In particular every five-point set contains a four-point affine
plane (the parallel plane opposite the three missing points).
The following hard games, with view indices little endian, are thus
available for lower bounds:

| Game | Support indices | Target list in index order |
|---|---|---|
| 4 (inside a five-point packet) | 0–3 | 0001 |
| 6 | 0–5 | 000111 |
| 7 | 0–6 | 0001011 |
| 8 | 0–7 | 00011110 from $z_3+z_1z_2$ |

Indices are $z_1+2z_2+4z_3$; game 8 is the truth table of the
explicit polynomial in §4.

A four-point AND on a quotient plane suffices for other tasks
of smaller minority size: on a cube a two-point exception set is
a coset of a line. Its indicator is an AND of two affine bits.
For an incomplete support with only one exception, extend it by a
second exception at a missing point. An affine task is already
solved by one probe. A balanced nonaffine task on six points or a
three-against-four nonaffine task on seven points is a relabeling
of the corresponding hard game. To avoid relying on a recognition
heuristic, `oracle.py` checks **every** partial table and each
claimed affine reduction. For one or adaptive probing on a nonaffine
6/7 game a balanced eight-point completion suffices. After excluding odd-weight full-cube tables, all 6,432
remaining nonempty partial tables are covered, calculated as $3^8-1-128$. The hard lower at six also
holds at seven by restriction for one and adaptive probing.

### 6.2 Explicit primal and dual checks for the noisy games

`controllers.py` uses tuples $(a,b,c,d)$ to read parity mask $a$,
then $b$ or $c$ according to the first receipt $i$, and output
bit $2i+j$ of $d$ after second receipt $j$. Parallel requires $b=c$.
One-probe trees use $a=0$, $b=c$ and identical halves of $d$;
the first receipt is ignored and need not be taken. This gives
8,192, 1,024 and 32 deterministic table entries respectively, with
harmless repetitions in the parametrization. Zero or one real probes
are included by padding.

For transparency, here is the exact certificate format. Set $n=1$
and let $w\ge0$, so $p=1/(2+w)$. For one tree and one input write
its four binary mistake indicators as $a,b,c,d$, now in flip-pair
order $00,01,10,11$. Its weighted error numerator is the polynomial

$$
             H_z(w)=(a+b+c+d)+(2a+b+c)w+aw^2 .
$$

- Each `CERT` record lists polynomials in **ascending** powers of
  $w$. The first array is adversarial mass per input orbit under the
  affine automorphisms preserving the table up to complementation.
  Divide each orbit mass evenly among its members. Their total $D$
  has positive constant and leading terms.
- A claimed value is $R(w)/(D(w)(2+w)^2)$, with $R$ the final
  array. For **every** deterministic tree the verifier checks that
  $\sum_z\mu_z(w)H_z(w)-R(w)$ has nonnegative coefficients, where the
  orbit masses sum to $D$. Integer scaling by 24 clears all orbit
  sizes. Thus no randomized tree can beat the claimed value.
- Each listed tree has a nonnegative polynomial weight. The weights
  sum to $D$. Mix uniformly over each tree's automorphism orbit
  (including the compensating output flip); the verifier checks
  the mixed numerator equals $R$ **at every input**. This constructs
  an attaining controller. The two dual-only six-point entries use
  the common eight-point upper bound. No seven-point one/adaptive
  entry is needed.
- The endpoint $p=0$ follows by leading homogeneous coefficients
  or continuity, with nonzero leading $D$; $p=1/2$ uses $w=0$.
  All comparisons are integer polynomial identities and coefficient
  inequalities, not numerical optimization. The closed forms in the
  table are independently checked by exact polynomial interpolation
  after clearing denominators (degree at most ten; thirteen distinct
  finite nodes and a check at zero noise). The row ordering is tested
  by polynomial cross multiplication.

For example, in the six-point parallel game the two input orbits are
$\{0,1,4,5\}$ and $\{2,3\}$, with masses $4+4w$ and $4+2w$.
Mix the orbits of $(0,4,4,10)$ and $(1,4,4,14)$ with weights
$2w$ and $8+4w$. They give
$R=16+24w+10w^2+w^3$ and $D=8+6w$, which yields $B/(6-4p)$.
At zero noise this is $1/6$: randomization helps on six-point
fibers but cannot make a parallel pair exact there.

### 6.3 Packing and sharpness

The codebooks `PART` in `controllers.py` partition the 64 histories
into respectively 8, 10, 11, 13, 16 packets with maximum size
$8,7,6,5,4$. Checks enforce the full underlying set exactly once,
the size cap and the pairwise $Q_0$ condition. In particular the
13-label code contains twelve pentads and one tetrad. In each of
the first four nontrivial rows the pigeonhole lower bound
$\lceil64/K\rceil$ forces a packet of at least the displayed size
unless an alias already forces risk $1/2$. The local lower games and
the matching codebooks therefore give the exact table. For smaller
subcells, even if their points are not affinely independent, every
task falls into one of the same upper games or is affine. For the
16-label code every target is affine on its view. The pair bound
settles the full 16–63 row.

The single callable `distribution` takes a locked index and public
design, mode, query, access type and BSC weights. It returns integer
ticket counts over trees for rational noise. The potentially large
truth table is **compiled from the public cell indexed by the old
label**, never from the unknown source member. The minimax proof also
allows real-valued mixing probabilities at irrational $p$.

## 7. Consequences for independent blocks, and scope

For $p\le\varepsilon<1/2$ in §3's model, take the largest
$k\in\{4,5,6,7,8\}$ whose displayed row meets the tolerance. The
largest feasible cell has size exactly $k$: at least one packet
achieves it, and all larger sizes have the lower witnesses above.
For $0\le\varepsilon<p$ the largest cell is a singleton by §5.
For $\varepsilon\ge1/2$ all histories can share the old label.
Theorem 1 now gives the asymptotic optimum for any of these regimes.
At $p=1/8$ and $\varepsilon=1/5$, the largest admissible cell sizes
are 4, 5, 8 respectively. One and adaptive access give exact finite
old budgets $4m$ and $3m$ bits; parallel access gives
$m\log_2(64/5)+O(\log(m+1))$ bits and exactly 13 labels at $m=1$.
Joint linear storage needs $4m$ bits in all three protocols here.

This composition is for **one late named block** with its own
sensor menu. It is not an assertion about probes spanning many
blocks, adaptive changes to the underlying state, a stream of
multiple correctness obligations, or noise correlated across uses.
A further dimensional warning: for $x,y\in\mathbb F_2^n$, $n\ge2$,
the analogous all-mode test again forces $Q_0$-separated packets.
A packet of size $2^n$ would give a polar Gram matrix of rank
$2^n-2$ on the translated nonzero points, hence $2^n-2\le2n$.
This fails for $n\ge4$. Simply extending the same three-bit
construction to larger binary planes is invalid.

## 8. Relation to earlier problems and verification

The closest classical interfaces include
[Byrne & Calderini, *Error Correction for Index Coding With Coded Side Information*](https://arxiv.org/abs/1506.00785),
[*Locally Decodable Index Codes*](https://arxiv.org/abs/1910.08745)
and [*On the parity complexity measures of Boolean functions*](https://doi.org/10.1016/j.tcs.2010.03.027).
Here the bottleneck is a reliable old label; the side-information
span is **not free**, and its queried parity bits, rather than a
stored broadcast, are noisy. The cell game is a parity decision
problem after the old label has been optimized. This comparison does
not establish novelty.

Earlier EM-FloatFormer work motivates but does not enter the proof.
[One-read parity](https://github.com/20171806011/EM-FloatFormer/tree/8725b7d50b084e950d91bafeb8538b26a3595959/research/dec08_one_read_parity)
and [read volume](https://github.com/20171806011/EM-FloatFormer/tree/97bcd6dfe0c239fcc3e66b6762957433afa8cba3/research/dec08_parity_read_volume)
treat different restrictions on future reads. This model has neither
a hidden address table as in
[evidence requests](https://github.com/20171806011/EM-FloatFormer/tree/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011/research/dec09_minimum_evidence_requests)
nor the same transfer task as
[matrix transfer](https://github.com/20171806011/EM-FloatFormer/tree/4119b4000926a31ba26ada95a310acc5e3e49f4a/research/causal-matrix-transfer).
A common-kernel argument is a **regime**, not the answer to the
adaptive problem: the eight-label nonlinear construction beats every
linear code at the same budget.

In `Plane.lean` the key endpoints are `safety_iff`, `memory_lower`,
`no_linear_cache`, `hard_witness`, `two_adaptive`, `linear_one`,
`common_witness`, `both_tight`, `pair_cost`, `alias_cost` and
`puncture_solve`. The use of natural-number noise weights in Lean
covers rational crossover after normalization; the polynomial proof
in §5 is valid over the real interval. The formal kernel verifies
the finite identities in the file, not a physical noise model.
See [README.md](README.md) for replay and evidence boundaries.
