# The exact order of clock cost under pointwise randomization

**同一旋转、同一记录序列、逐条输入 99% 成功。** 公开时钟的最小宽度为
$\Theta(T^3)$，自主机的最小并集宽度为 $\Theta(T^4)$。两边都允许随机化时，
隐藏日期仍然多花 $\log_2 T+O(1)$ 比特。下界允许固定只读种子和逐步私有新硬币
同时存在，噪声甚至可以在控制器抽种子之前就固定。证明对所有充分大的记录分母
成立，未假设确定性问题已有常数倍闭合。逐条保证与向输入选择者公开整颗种子也有
严格区别，见 §9。中文导读及关键核验点见 [REVIEW.zh-CN.md](REVIEW.zh-CN.md)。

## 1. Interface and result

The [frozen experiment](https://github.com/20171806011/EM-FloatFormer/blob/a0344247eee08634210e6edacb76aae55e3b0156/research/causal-rotation-round4/MODEL.md) has
$R=(3,-4;4,3)/5$, $e=(1,0)$ and $X_t=RX_{t-1}+eu_t$,
$X_0=0$, $u_t\in[0,1]$. The target is $Z=X_T/T$. After the final write
the controller gets a question $j\in\{1,2\}$, may choose **one** sensor
$a\in\{1,2\}$, sees $Z_a+\xi$ with $|\xi|\le\sigma$, and estimates $Z_j$
to absolute error at most $\varepsilon$. It may skip. The only change here is the following randomness contract.

* In the weakest test used below, **each** word, question and **single scalar** $\xi$ is fixed before any random draws, including the read-only seed. Even the choice of sensor is unknown to this noise selector. Each test must succeed with probability at least $.99$. Different tests can fail on different samples.
* A **seed** is an independent read-only object accessible to all controller stages. Conditioned on it, the initial law, update rows and terminal policy are fixed. With **fresh coins**, each row may sample privately, independently of the past given its legal arguments and the seed. With seed only, rows are deterministic given the seed. An initial private random choice can persist only through the state. Neither a tape head, invocation number, name of a random variable, nor position in a pseudorandom sequence is supplied. Stationary rows may look up the same seed using the current label and current input. A new draw supplies a value, never an address or step number.
* No query or extra write during loading, side channel, reread, observation of $X_t$, or work register between symbols is allowed. The public controller gets the step during loading and pays the maximum reachable layer width. The autonomous controller has one time-independent stochastic kernel per seed and pays the union of physical labels over all dates, including initialization. Use a common installed alphabet over all random choices, with exact transient arithmetic, free writes and free fixed tables. The lower bounds even allow separate alphabets of the stated size for different seeds. Charging an actual persistent seed instead changes the seed-only resource.
* Only ordinary well-defined probabilities for a fixed finite test experiment are needed. All hard input distributions below have **finite support**. The dependence of a row on an arbitrary real input need not be Borel. Random tables at finitely many tested rows can be coupled by their usual conditional laws. In fact one can first choose a seed with good average success on the finite experiment and then do all lower-bound work for that seed.

Write $\theta=\arg(3+4i)$, $\beta=\theta/\pi$ and take $T=2q$ at **every**
sufficiently large strict record $\|q\beta\|_{\mathbb R/\mathbb Z}<
\|d\beta\|_{\mathbb R/\mathbb Z}$ for $0<d<q$. Set
$S=\sqrt T$, $\sigma=1/S$, $\varepsilon=\sigma/T$.

**Theorem.** For the pointwise test, separately for seed only, fresh only, or both,
$$
 W_{\rm pub}=\Theta(T^3),\qquad W_{\rm aut}=\Theta(T^4).
 \tag{1}
$$
The public bounds work for all large $T$. Therefore taking separate ceilings
of the base-two logarithms gives
$$
 B_{\rm aut}-B_{\rm pub}=\log_2 T+O(1).
$$
The [deterministic baseline](https://github.com/20171806011/EM-FloatFormer/blob/a0344247eee08634210e6edacb76aae55e3b0156/research/causal-rotation-round4/README.md)
has public width $\Theta(T^4)$ and autonomous lower bound $\Omega(T^5/(\log T)^4)$.
Neither those lower bounds nor any stronger deterministic closure is a premise of (1).

**Proof map.** Rounding has variance proportional to the number of updates.
The converse tracks a related cost through the change of a posterior
distribution under a fresh input. It charges the probability of a joint
length, location and label at a hidden block boundary. Fixing physical
labels recovers an independent product of blocks. A change in a middle
delay rotates the right displacement while leaving the left one alone.
Comparing two such delays inside two common frames forces faster than
geometric growth in the number of effective dates. This supplies the
last factor of $T$ in width after the suffix argument.

### Timing and simultaneous guarantees

For a fixed word $u$ let $E(u,j,\xi)$ denote success. The pointwise
requirement is $\forall u,j,\xi,\ \Pr(E(u,j,\xi))\ge.99$.
The construction of §2 gives the stronger
$\forall u,\ \Pr(\forall j,\xi,\ E(u,j,\xi))\ge.99$ on one load.
The terminal answer is deterministic given the loaded state and receipt.
An interaction in this model consists of all $T$ writes and just one
terminal question. The simultaneous event concerns both potential
questions and all possible receipts on that same run.

| Information revealed to the chooser | Precise consequence |
|---|---|
| No private values before the word, then the entire load, even the seed, before choosing the question, sensor noise or both | (1) still holds. For each loaded word the success event covers both questions and all noises. On that event even noise reacting to the chosen sensor is harmless. |
| The seed, past states and past fresh draws are visible. Each input must precede the current fresh draw. | (1) holds for fresh coins, including the combined model, for every such adaptive strategy. The construction ignores any exposed seed. The same argument works for a private product seed when only entries already used are ever revealed during loading. |
| The full finite seed is exposed before the word, with seed-only rows and unrestricted choice of the entire test for each seed | The optimum equals the deterministic optimum. An adversary can choose a failing test separately for each seed admitting one. A guarantee forces at least one seed good on every test. Conversely a deterministic controller uses a constant seed. |
| A single seed-only random object must succeed on every possible word, question and noise with probability at least $.99$ | The same deterministic equivalence holds even for an infinite seed by choosing any universally good realization. For exposure of an arbitrary infinite seed one would need admissible measurable failure choices to make the previous row's argument. |
| A single chronological tape of fresh values is required to work for every counterfactual word | A good tape gives a deterministic public-clock program by freezing the draw at each date. Its rows can differ from date to date. This argument alone does not establish equivalence with a deterministic autonomous controller. |

For the last row this means a common random value at a given date in
all counterfactual runs, with the value passed to a deterministic update
using only its legal arguments. The update never receives the tape
position. On the public clock the simultaneous-tape optimum is exactly
the deterministic public optimum, since it can also ignore the tape.
By the pinned deterministic comparison above, seed-only prior exposure
in the finite model or a universal seed event costs $\Theta(T^4)$
public width and at least $\Omega(T^5/(\log T)^4)$ autonomous width
on the record sequence. This corollary uses the pinned bounds only.
The remaining assertions in (1) have independent proofs below.
We do not identify the exact autonomous optimum for universal
chronological tapes or allow extra probing during loading.

## 2. A clock whose cost is explicit

Take $h=\varepsilon/(10\sqrt T)=1/(10T^2)$ and
$P=\lfloor 2(\sigma+\varepsilon)/h\rfloor+1$. At step $t$ round each
coordinate of $R^{T-t}e u_t/(Th)$ to an integer, up with probability the
fractional part and down otherwise, using new independent uniforms.
Add the results modulo $P$ to two registers initially zero. The public
schedule uses $P^2$ labels. Autonomously include a phase initially zero,
advance it modulo $T$ on each actual input, and use the old phase plus one
as $t$. This costs at most $TP^2$ including the initial label. A seed-only
implementation stores $2T$ independent uniforms in the free read-only
seed and uses exactly this public or charged address. The same bounds
also admit finite seeds as described below.

The unwrapped coordinate rounding errors in value units have conditional
mean zero and variance at most $h^2/4$ even for inputs chosen from the
past before the new coins. Expanding the squared sum makes cross terms
zero by conditioning on the earlier draws. The chance either coordinate
error exceeds $\varepsilon$ is at most $2Th^2/(4\varepsilon^2)=1/200$.
Read the queried coordinate and lift the corresponding residue to the
nearest value to the receipt among translates spaced by $Ph$. On the
success event the distance to the intended lift is at most
$\sigma+\varepsilon<Ph/2$, so it is unique even at the closed endpoints.
Both questions and all noises are covered. Since $P=O(T^{3/2})$ this
gives both upper bounds.

For a finite seed, round each Bernoulli parameter down to the nearest
multiple of $1/T$ and use independent uniform integers in $[0,T-1]$.
Total absolute predictable bias per coordinate is at most $h$. Centered
increments still have variance at most $h^2/4$. Replacing $\varepsilon$
by $\varepsilon-h\ge .9\varepsilon$ leaves the joint failure bound below
$.01$. A power-of-two denominator at least $T$ works as well.

## 3. Finite tests and centered geometry

For the lower bound we use a finite experiment, with independent inputs
and independent private row draws. Only the controller knows its seed.
Neither the adversary nor the experiment chooses a word from the random tape.

**Two grids.** For a fixed terminal target and either possible sensed
coordinate, take the center of its half-open bin of width $2\sigma$,
first with origin zero, then with origin $\sigma$. The required scalar
shifts are legal and depend on the word alone. For each question test all
four scalar shifts, even those computed from the other axis. Couple the
eight tests to use one load and, per question, the same random sensor
choice and the same response on identical receipts. Such a coupling
exists by sampling the finite terminal decision tree before evaluation.
For different target words a common random terminal policy may be sampled
at each terminal label. A skipped read can be represented by a direct
read whose result is ignored.

Their joint success event $E$ has probability at least $.92$ by a union
bound. When padding is needed, sample once, independently of the blocks,
a random continuation for each pair (last label, total unpadded length),
including all padding updates and a terminal policy. Each individual run
has the correct law. For two successful outcomes with the same such pair
and the same sampled continuation, write $z,z'$ for their targets.
Any two values within $\sigma$ share a bin in at least one grid, since
a half-open crossing of length at most $\sigma$ contains at most one
boundary of the combined grid. Consequently for each question $j$ with
its common sensor $a_j$,
$$
 |z_{a_j}-z'_{a_j}|\le\sigma\quad\Longrightarrow\quad
 |z_j-z'_j|\le2\varepsilon.                                   \tag{2}
$$
In particular a gap at most $\sigma$ in both coordinates gives a Euclidean
gap at most $2\sqrt2\varepsilon$. This argument never chooses midpoint
noise after looking at a private draw.

**Words.** For a block word $w$ of length $d$ use analytical coordinates
$$
 v(w)=T^{-1}\sum_{a=1}^d R^{-a} e\,(w_a-1/2),\qquad
 v(wz)=v(w)+R^{-d}v(z).
$$
Fill the horizon with inputs $1/2$. Its target is
$b_T+R^T v(\text{unpadded word})$ where
$b_T=(2T)^{-1}\sum_{a=1}^T R^{T-a}e$.
Here $R^T$ denotes the $T$-th power. A word of length $d$ has norm
at most $d/(2T)$ in these coordinates. Each consecutive pair of columns
$R^{-a}e,R^{-a-1}e$ has determinant of magnitude $4/5$ and inverse rows
of norm $5/4$. Thus any pair increment in
$[-1/(8T),1/(8T)]^2$ is legal, by applying the inverse to the increment
times $T$ and adding $1/2$ to each input. The controller receives two
ordinary successive scalars. The choice of the pair depends on its local
offset, without giving the controller a marker.

**Record arithmetic.** The imaginary numerators of $(3+4i)^d$ obey
$b_d'=6b_{d-1}'-25b_{d-2}'$, hence are $4\bmod 5$ for every $d\ge1$.
So $\beta$ is irrational and arbitrarily close returns, and thus
unbounded records, follow from pigeonholing multiples modulo one.
For $0<d<q$ and nearest integers $p_d,p_q$, equality $qp_d=dp_q$
would contradict strict record minimality. Hence
$1\le |qp_d-dp_q|<2q\|d\beta\|$. The date angles for any span $<q$
are separated modulo $\pi$ by more than $\pi/T$. In particular,
$$
\|(R^a-R^b)x\|_2>(2\sqrt2/T)\|x\|_2
 \quad(0<|a-b|<q,\ x\ne0),                                  \tag{3}
$$
since the chord dominates the absolute sine. For $T\ge4$ use strict
increase of $\sin(\pi y)$ on $[0,1/2]$ and its chord bound
$\sin(\pi y)\ge2\sqrt2 y$ on $[0,1/4]$ at $y=1/T$. We also use
the weaker chord bound $2y$ on $[0,1/2]$.

## 4. Hidden blocks and a microscopic mass bound

For the public case use one block with index $k=1$. To prove the
autonomous bound suppose to the contrary that along a subsequence
$\lambda=W/T^4\to0$, where $W$ is the union width. Work with
$\lambda\le1$. Choose a sufficiently large absolute $r_0$ once as
specified in §6. Define
$$
 r_{i+1}=r_i^{9/8},\qquad m_*=\min\{i:r_i\ge S\}.
$$
This is $O(\log\log T)$. Use the following independent blocks in order.

* First take index $k=1$.
* For each $0\le i<m_*$ take a triple of indices
  $16+3i,17+3i,18+3i$, in this order.
* Finish with 14 blocks indexed $k=2,\ldots,15$, called the tail.

The index sets the block size in the experiment and is never sent to
the controller. For each $k$ put $n=n_k=\lfloor T/(16k^2)\rfloor$.
For large $T$, $T/(32k^2)\le n\le T/(16k^2)$ uniformly. A block has
$n$ initial pairs followed by $J$ further pairs with $J$ uniform on
$1,\ldots,n$ and independent of the input grids and all other blocks.
The length $d=2(n+J)$ is at most $4n<q$. Total length is at most
$T/2$ since $\sum_{k\ge1}1/k^2\le2$ by comparison with the telescoping
$1/(k-1)-1/k$ for $k\ge2$. No separators are visible. Pad as in §3.
All constants implicit in $\lesssim$ are uniform in $T,k$, seed,
controller and starting label.

All grid coordinates are independent draws from
$\{i/T^4:-T^4\le i\le T^4,\ i\in\mathbb Z\}$ scaled as follows.

1. Take a vector $M$ on this grid scaled by $n/(8T)$, and encode $M/n$
   on each initial pair. Let $C$ be the two integer bin indices of $M$
   on the grid of side $\sigma/32$.
2. For subsequent pairs encode independent $U_j$ on the grid scaled by
   $\gamma/T$, with $\gamma=2^{-12}$. Write $Y_j=M+\sum_{a=1}^j U_a$
   and $Y_0=M$. In particular $V=Y_J=v(w)$.
   Call the block narrow if $\|V-M\|_\infty\le\sigma/32$.

All these probabilities refer to actual finite words. To fix a seed
without any uniform measurability assumption over real input words,
average the **sum** of failure probabilities of the eight tests, first
over the finite input experiment and then over the independent seed.
Fix a realization for which this sum averaged over the words is at most
$.08$. Now sample the coupled rows and policies of §3 at that seed.
The union bound gives $\Pr(E)\ge.92$. The resulting experiments have
ordinary finite state and input laws. If terminal replies use continuous
draws, only the finite decisions and success flags at tested receipts
matter.

### 4.1 A posterior energy independent of the number of labels

Fix a starting label $m$. Consider the same block with all $n$ possible
innovations, writing $P_j$ for the actual state just after $Y_j$. The
prefix law through $j$ is the same when stopping there since $J$ is
unannounced. In the public case the only block starts at date zero.
Let
$$
 h_* =64\varepsilon,\qquad
 \phi_x=h_*^{-1}{\bf1}_{x+[0,h_*)^2}.
$$
The functions are unit vectors in the squared-integral norm, translations
are isometries and $K(x,y)=\langle\phi_x,\phi_y\rangle=
\prod_{l=1}^2(1-|x_l-y_l|/h_*)_+$.
Only finite linear combinations of rectangles are used. All norm
identities can be calculated by splitting at their finitely many edges.

Put $A_j(p,c)=\mathbb E[\phi_{Y_j}\mid P_j=p,C=c,m]$ at positive
probability rows. Write $A_j$ for this vector evaluated along a run.
With $\tau_u\phi_x=\phi_{x+u}$, let
$$
 L_j=\|A_j-\tau_{U_j}A_{j-1}\|^2.
$$
Given $P_{j-1},C,U_j,m$ the new pair updates use fresh randomness
independent of the old hidden position. Therefore conditioning further on
$P_j$ does not alter the posterior of the old position. Averaging gives
$\mathbb E[\tau_{U_j}A_{j-1}\mid P_j,C,m]=A_j$.
Expanding the square gives
$$
 \mathbb E L_j=\mathbb E\|A_{j-1}\|^2-\mathbb E\|A_j\|^2,\quad
 \sum_{j=1}^n\mathbb E L_j\le1.                              \tag{4}
$$
Set $\rho=\rho_k=10^{-4}/k^2$ and $\delta=100k/\sqrt n$. A block is
**retained** when narrow, $L_J\le\delta^2$, and
$\langle A_{J-1},\phi_{Y_{J-1}}\rangle\ge\rho$. By (4),
$\Pr(L_J>\delta^2)\le1/(n\delta^2)=\rho$. Uniformly $64\delta\le\rho^2$
for sufficiently large $T$ since $k=O(1+\log\log T)$. Section 5
justifies the score test directly from success probabilities.

### 4.2 Mass arriving at a fixed endpoint

For every $m$, endpoint $z$, $j$ and macro cell $c$,
$$
 \Pr(J=j,C=c,P_J=z,\ {\rm retained}\mid m)
                 \lesssim\frac{k^{20}}{T^5}.                 \tag{5}
$$
For the proof first hold $j$ fixed and leave out its sampling factor.
Suppose the retained family is nonempty. Write
$f(x)=\langle A_j(z,c),\phi_x\rangle$. Every retained path in this family
has $f(Y_j)\ge\rho-\delta\ge\rho/2$ by Cauchy-Schwarz. This level set is
covered by $O(k^2)$ squares of radius $h_*$ in sup norm. Indeed, each such
point has posterior mass at least $\rho/2$ in its open radius-$h_*$
square. A maximal collection with centers separated by at least $2h_*$
has at most $2/\rho$ members and gives a cover of radius $2h_*$,
equivalently $O(k^2)$ squares of radius $h_*$.

Thus the old $Y_{j-1}$ lies in $O(k^2)$ squares of side $O(1/T)$ fixed
by $m,j,z,c$. **Without conditioning on $C$**, this restriction has
probability $O(k^2/n^2)=O(k^6/T^2)$. Condition on the preceding innovation
vectors and count the equally spaced macro grid points in a square. Its
one-axis fraction is at most a constant times $1/n+T^{-4}$.

For each fixed old state $p$ and cell $c$, any two acceptable innovations
$u,u'$ satisfy
$\|A_j(z,c)-\tau_u A_{j-1}(p,c)\|\le\delta$ and the same for $u'$.
Consequently $|f(x+u-u')-f(x)|\le2\delta$ everywhere. Take a point
with $f(x)\ge\rho/2$ and advance in steps $u-u'$ through
$\lfloor\rho/(8\delta)\rfloor$ steps. Every value is at least $\rho/4$.
For $D=\|u-u'\|_\infty>0$ the sum is at most $1+2h_*/D$, since along
the larger coordinate each fixed posterior point contributes to at most
that many terms, each at most one. Hence
$\rho^2/(32\delta)\le1+2h_*/D$ and
$D\le128 h_*\delta/\rho^2\lesssim k^6/T^2$. The acceptable last innovations
thus have probability at most $O((k^6/T+T^{-4})^2)=O(k^{12}/T^2)$ after
any old history has been fixed. This concerns the independent draw
**before** conditioning on its successor. Multiply by the old-history
bound $O(k^6/T^2)$ and by $1/n=O(k^2/T)$ for $J$. This proves (5).

## 5. Success on a product of usable blocks

**Conditional twins.** In the original experiment condition on the
physical states at all block boundaries, and within each block on
$(J,C,P_{J-1},U_J)$. Also fix the sampled padding and terminal policies.
Given these data, the past position $Y_{J-1}$ of each block has exactly
its §4 posterior at the starting label, cell and penultimate pair
boundary. The blocks are conditionally independent. To see this, factor
the joint path probability into a product of within-block probabilities
from each specified starting label. Conditioning on the endpoints
normalizes each factor separately. The last pair has likelihood depending
only on its starting state and $U_J$ and the fixed local offset.
It gives no extra information about the old position. This is where
stationarity is essential for several blocks. A free global date could
make a later factor depend on all earlier lengths.

Take a second independent posterior sample in each factor. The two views
have the same macro cell, last increment, endpoint and length. Picking
either copy independently at each block by fair signs preserves the
conditional product law. For both copies to be narrow in **all** blocks
costs probability at most
$4\gamma^2 32^2\sum_k n_k/T<.001$ in failures, by the coordinate
second moments and the union bound. This is an unconditional calculation,
valid since each copy has the original marginal. Also, $\Pr(E^c)\le.08$.
Thus the fraction of successful sign choices exceeds $1/2$ on a set of
pairs of probability at least $1-2(.08)=.84$.

Fix such pairs with every block narrow. For each index $k$ there is a
successful sign pattern whose flip at $k$ is also successful, since the
flip permutes the cube. Their target difference is the rotated difference
of the two block vectors at that index. Its norm is less than $\sigma$
by narrowness and their common macro cell. The amounts of padding and
the terminal policy agree. By (2), and since the last increment is shared,
$$
 \|Y_{J-1}-Y'_{J-1}\|_2 \le 2\sqrt2\varepsilon < h_*/4
 \quad\text{in every block}.                              \tag{6}
$$
At this distance the kernel value is at least $9/16$. Conditional on
the first past position and the data used for sampling twins, the
expected kernel against the twin equals the score
$\langle A_{J-1},\phi_{Y_{J-1}}\rangle$. Before selecting successful
cubes, the probability of a close twin together with score below
$\rho_k$ is thus at most $2\rho_k$.

**Conditioning costs.** Publicly call the block usable precisely when
retained. Autonomously, for a block from $m$ to $z$ put
$p=\Pr(P_J=z\mid m)$ and $a=\Pr(\text{retained}\mid m,P_J=z)$.
Require retention, $p\ge\rho_k/W$ and $a\ge\rho_k$. From each starting
label the probability of a smaller $p$ is at most $\rho_k$ by summing
over the alphabet. The probability of retention together with a smaller
$a$ is at most $\rho_k$ by averaging.

Only for the 14 tail blocks, split the lengths conditional on start,
endpoint and retention. Call a length **concentrated** if its probability
in this distribution is at least $T^{-9/10}$, and **diffuse** otherwise.
Require the class of the sampled length to have mass at least $\rho_k$.
The extra rejection costs at most $2\rho_k$. The concentrated class has
at most $T^{9/10}$ lengths.

The close-twin low score event, excessive loss and extra exclusions cost
at most $7\rho_k$ per block. Subtract $\sum_k7\rho_k\le.0014$ and the
narrowness failure from $.84$, using (6). With probability at least
$.83$ **all original blocks are usable**. Usability itself does not
refer to the auxiliary twins. This argument avoids converting a fixed
probability of failure into a mean squared error estimate.

**Public conclusion.** At $k=1$, sum (5) over $O(T)$ macro cells, $n$
possible stopping indices and at most $W$ labels at each such layer,
then average over starting labels. We obtain $.83\lesssim W/T^3$.

**Autonomous product.** Given simultaneous usability, the conditional
success probability is at least $1-.08/.83>9/10$. Fix the path of
physical block boundary labels, the length class of each tail block and
the sampled padding and terminal policies with conditional success at
least $9/10$. This is possible by averaging. The surviving random
blocks are independent. After fixing endpoints, every restriction
applies locally to just one factor. Divide (5) by $pa$ and, for tail
blocks, by the conditional mass of the chosen class. These denominators
together are at least $\rho_k^3/W$. Thus
$$
 \Pr(d=d_0,C=c) \le C_*\,\frac{k^{26}\lambda}{T}              \tag{7}
$$
for an absolute $C_*$. Moreover each tail block either has support on
at most $T^{9/10}$ lengths or has atoms at most $T^{-9/10}/\rho_k$.
All blocks in this product are narrow. Any set of block vectors of
diameter $O(\sigma)$ hence meets only $O(1)$ possible macro cells,
since their side is $\sigma/32$.

During later conditioning, any blocks fixed at individual outcomes
remain in the actual word with their actual lengths. Every time two
successful outcomes are compared by (2), the last physical label and
the total unpadded length agree for that comparison.

## 6. Forcing a frame block with small length probabilities

### 6.1 Angular selection and spatial packing

**Packing.** Consider a family of displacement vectors of diameter at
most $L\le1$. Suppose they all pass (2) in a given frame, where all
vectors undergo one common rotation and translation, with a common
terminal policy. A maximal subset separated by more than $\sigma$ has
size $O((1+LS)^2)$ by square packing. Each radius-$\sigma$ ball about
a representative consists of points within $2\sqrt2\varepsilon$ of
that representative, by (2). Any two in it are within
$2\sqrt2\varepsilon$ of one another, by applying (2) once more for
large $T$.

If in addition they pass (2) in a second frame with relative sine
$6/T<|s|\le C_0/r$, the number of representatives is at most
$$
 C_1(1+LS)(1+LS/r).                                         \tag{8}
$$
The two translations and policies can differ. A cross probe in either
frame gives the bound $O(1+LS)$ by strips of width $\sigma$ in that
probe. In a strip the other coordinate gap is $\le2\varepsilon$,
so both are $\le2\varepsilon$ by (2). If all probes are direct, in a
first-frame $x$-strip a distinct pair has $|x|\le2\varepsilon$ and
$|y|>\sigma$ for its coordinate differences. Thus
$|x'|=|cx-sy|>6\varepsilon-2\varepsilon>2\varepsilon$ in the other
frame, forcing $|x'|>\sigma$ and then
$|y|>(\sigma-2\varepsilon)/|s|\ge c_1 r\sigma$.
Counting along the strip gives (8). For bounded $r\ge1$ the one-frame
bound alone implies (8) with a changed absolute constant.
Here $C_0$ is an absolute constant, and $C_1$ can depend on it.

**Selecting a pair of rows.** A row is one possible value of a
preceding block, including its length $d$. Give it angle $d\theta$
modulo $2\pi$. Tests are on another finite space, independent of the
row. Suppose a success event in their product has probability at least
$\tau>0$. It requires the row to be admissible. Suppose the admissible
mass at each length is at most $1/r$, with $\tau^2 r\ge1000$.
Then two fixed admissible rows have a common success set of test mass
at least $\tau^2/2$, and their circular angular distance $\alpha$ satisfies
$$
  32/T<\alpha\le400\pi/(\tau^2r)<\pi/2.                     \tag{9}
$$

Indeed divide the circle into $J_0=\lfloor\tau^2 r/100\rfloor$ equal
bins. Choose a bin according to its total row probability, draw two
independent rows there and use the same independent test. Conditional
on bin and test, their joint success probability is the square of the
single one. The average is at least $\tau^2$. By §3, among the possible
lengths of the block the angle points are separated by more than
$\pi/T$ on the circle. Within distance $32/T$ of one row at most 22
lengths occur. For a bin of positive mass $p$, the conditional chance
that both rows are admissible and that close is at most $22/(rp)$.
Averaging gives at most $22J_0/r<\tau^2/2$. The remaining pairs have
the asserted separation and some pair works on at least the claimed
test mass. Tests keep their original law. Both the sine and the chord
of the selected gap exceed $8/T$ by $\sin\alpha\ge2\alpha/\pi$.

Within each of these rows a test collection of fixed suffix length uses
one padding and terminal policy. Its vectors are rotated by an angle
depending on the row length, with row-dependent translation. Hence (8)
applies to common successes with parameter $\tau^2 r$. The same policy
is only required **within** each frame.

### 6.2 One step using a middle delay

At step $i$ let the current preceding block $F$ have length atoms at
most $1/r$, with $r=r_i<S$. It is followed by the unused triple
$A,B,C$ and the remaining independent random blocks, possibly with fixed
words between. In this section $C$ as a block name is distinct from the
macro cell variable in (7). Set
$$
 X=r^{1/8},\qquad \eta=10^{-3}/(i+1)^2,\qquad
 D_i=C_*(18+3i)^{26}.
$$
Each atom at one length and cell of $A,B,C$ has mass at most $D_i/T$
by (7) and $\lambda\le1$. For $A,C$ call a length heavy if its marginal
mass is at least $X^{-10}$. For $B$ the threshold is $X^{-7}$. These
tests refer to the present product marginals before selecting any rows.
Light means strictly below the corresponding threshold.

**Claim.** The unnormalized probability of success together with both
outside lengths heavy is below $\eta$.

*First exclude heavy middle lengths.* If the successful part with $B$
heavy has probability at least $\eta/2$, fix all factors except $F,B$
by averaging, keeping that much mass over these two. Apply (9) to $F$
with $\tau=\eta/2$ and tests on $B$. Both rows succeed with $B$ heavy
on mass at least $\eta^2/8$. For each fixed length of $B$, (8) with
$L=1$ bounds the number of groups by $O(T/(\eta^2 X^8))$, since
$\eta^2 X^8\le S$. Fixed preceding or trailing words effect only common
rotations or translations for that length. Each group meets $O(1)$
cells of $B$. There are at most $X^7$ heavy lengths. The mass is at most
$$
 O\!\left(X^7\frac{T}{\eta^2 X^8}\frac{D_i}{T}\right)
 =O\!\left(\frac{D_i}{\eta^2 X}\right)<\eta^2/8.
$$
The strict inequality and the size requirements in (9) are justified
uniformly below.

*Next consider a light middle length.* If the successful part with
both outside lengths heavy and $B$ light has mass at least $\eta/2$,
fix all factors except $F,A,B,C$ by averaging. Apply (9) first to $F$,
again with $\tau=\eta/2$, retaining at least $\eta^2/8$ over $A,B,C$.
Apply it next to $B$ with $\tau=\eta^2/8$, admissible lengths light,
and reciprocal bound $X^7$. The two pairs give four fixed combinations
of $F,B$ that succeed together over the same independent $A,C$ on mass
at least $\eta^4/128$ with both outside lengths heavy.

Fix the outside lengths $a,c$. For the first middle row $B_1$, the two
$F$ rows pack the common successful suffix vectors after $F$ into at
most $O(T/(\eta^2X^8))$ groups, each of diameter at most
$2\sqrt2\varepsilon$. Separately partition the local vectors of $C$
into squares of diameter at most $c_2\eta^4 X^7\sigma$ for a sufficiently
small absolute $c_2$. The number of squares is
$O(T/(\eta^8 X^{14}))$, since $X^7\le S$ and all vectors have norm
at most one.

Take any two outside outcomes in the same group and the same square
that pass all four tests. The two differences of suffix vectors,
using first $B_1$ and then $B_2$, have the form
$$
 d_1=U+Q_1 V,\qquad d_2=U+Q_2 V.
$$
Here $U$ is a rotation of the difference for $A$, $V$ is the difference
for $C$, and $Q_1,Q_2$ are rotations. The common words cancel by the
concatenation identity, including the middle vector in each comparison.
The angle between $Q_1$ and $Q_2$ is precisely the middle gap. If its
chord is $h$, then
$$
 \|d_1\|\le 2\sqrt2\varepsilon,\qquad
 \|d_2-d_1\|=h\|V\|,\qquad
 8/T<h\le 25600\pi/(\eta^4 X^7).
$$
Take $c_2=1/(102400\pi)$. The last difference is at most $\sigma/4$,
so $\|d_2\|<\sigma$. Both outcomes also succeed for $B_2$ at the first
$F$ row. Equation (2) now gives $\|d_2\|\le2\sqrt2\varepsilon$. Thus
$h\|V\|\le4\sqrt2\varepsilon$, so $\|V\|\le\sigma$ and
$\|U\|\le2\sigma$. By narrowness only $O(1)$ pairs of macro cells
can occur per group and square.

There are at most $X^{10}$ heavy lengths at either outside position.
By independence the mass of one pair of length and cell atoms is at
most $(D_i/T)^2$, even if many different block values have those atoms.
The total common success mass is bounded by
$$
 O\!\left((X^{10})^2\frac{T}{\eta^2 X^8}
       \frac{T}{\eta^8 X^{14}}\frac{D_i^2}{T^2}\right)
 = O\!\left(\frac{D_i^2}{\eta^{10} X^2}\right)<\eta^4/128 .
$$
This contradiction proves the claim. The two choices of fixed auxiliary
values were used only to bound probabilities in the original product.

### 6.3 Iteration and the last 14 blocks

**Uniform choice of constants.** All preceding inequalities in §6.2
hold if $X>C(1+D_i)\eta^{-7}$ for a sufficiently large absolute $C$.
This also implies $\eta X\ge1$. These lower requirements on $X$ are
bounded by $C'(i+1)^{40}$. Write $X_i=r_i^{1/8}$. Choose $X_0$ larger
than $C'$ and $2^{320}$. Then $X_{i+1}=X_i^{9/8}\ge 2^{40}X_i$, so
$X_i>C'(i+1)^{40}$ by induction. This fixes $r_0$ independently of $T$
and of the controller. At the first block $k=1$, (7) and the $O(T)$
possible cells give maximum length probability $O(\lambda)\le1/r_0$
along the subsequence. The very large absolute thresholds here assert
an asymptotic theorem.

**Selecting the next factor.** Suppose the current product has
success probability $s$. Take the disjoint product restrictions
“$A$ light” and “$A$ heavy and $C$ light”. The omitted success mass
is below $\eta$ by the claim. Ignore also any of these two pieces of
probability below $\eta$, losing at most $2\eta$ more. At least one
remaining piece has conditional success at least $s-3\eta$. On it
use the light outside factor specified by the restriction as the next
$F$. Its conditioning event has probability at least $\eta$, since it
contains the chosen piece. Its length masses are now bounded by
$$
 X^{-10}/\eta\le X^{-9}=1/r_{i+1}.
$$
Fix by averaging all previously used random factors except this new
$F$, keeping success at least $s-3\eta$ over $F$ and the untouched
future. Independence is preserved. Since $\sum_i3\eta_i\le.006$,
after $m_*$ steps the success is above $3/4$ and $F$ has length atoms
at most $1/S$.

**Final trimming.** Trim the remaining product of $F$ and the 14 tail
blocks by repeatedly removing one value of one factor
when its conditional success over the other factors is below $2/3$.
Removal increases the remaining success fraction. The disjoint removed
slices together have mass at most $3/4$ of the starting product, as each
removed slice has failure fraction above $1/3$. At termination at least
$1/4$ survives as a product. Each factor retains at least $1/4$ of its
own mass. Every surviving value succeeds on at least $2/3$ of the
remaining product of the other factors. The length atoms of $F$ are now
at most $4/S$. Each tail block has joint length and cell atoms at most
$O(\lambda/T)$ by (7), and either support on at most $T^{9/10}$ lengths
or length atoms at most $C_5T^{-9/10}$, with $C_5=4/\rho_{15}$.

Every tail block now also has length atoms at most $C_2\lambda/S$.
Indeed fix a length and select one surviving block value per occupied
macro cell at that length. Use the uniform distribution on these values
as tests. Each value has average success at least $2/3$. Fix all other
blocks except $F$ by averaging to keep this mean. Apply (9) with
$r=S/4$ and $\tau=2/3$, then (8) with $L=1$. At least $2/9$ of the
chosen cells occur in at most $O(S)$ groups, each able to meet only
$O(1)$ cells. Thus there are $O(S)$ occupied cells in total and the
joint bound gives the stated atom estimate.

## 7. Two kinds of suffix

Among tail positions $2,4,\ldots,14$ either at least six are
concentrated or at least two are diffuse. In the first case use six
concentrated positions as branches, each with its immediately preceding
tail block as a spacer. In the second case use two diffuse positions
as the outside blocks of a triple and any tail block between them as
its middle. These choices use the conditional laws before drawing
the remaining random values.

Fix all other random blocks except $F$ by averaging so that success over
the designated blocks and $F$ is still at least $2/3$. Apply (9) to $F$
with this suffix as tests, $\tau=2/3$ and $r=S/4$. Two fixed frame rows
have a common success set $G$ of suffix probability at least $2/9>1/5$.
The suffix includes all fixed intervening and trailing words. Measure
its vectors from the end of the frame row.
**For each fixed total suffix length**, (8) with $L=1$ covers the
vectors in $G$ by at most $C_3 S$ groups of diameter at most
$2\sqrt2\varepsilon$. The representatives $P$ of these groups are
separated by more than $\sigma$. Assign overlaps once. All constants
here can be fixed before $T$ tends to infinity.

A useful experiment for any one tail block is to draw its length
once, then two independent values conditional on that length. Let $B$
be their local vector difference. If the length has probability $p_d$,
then given that length and the first value, the second vector can be
within $\sigma$ of the first only in $O(1)$ macro cells, by narrowness.
The updated joint bound from (7) gives conditional chance at most
$C_4\lambda/(p_d T)$. Summing over the $H$ lengths in its support gives
$$
 \Pr(\|B\|_2\le\sigma)\le C_4\lambda H/T.
 \tag{10}
$$
This is $O(\lambda)$ in general and $O(\lambda T^{-1/10})$ for a
concentrated block.

### 7.1 Six concentrated branches

Draw all six spacers once. For each branch draw a pair as in (10),
independently across blocks. The two suffixes have equal total length.
Conditional on spacers and branch lengths the two suffixes are
independent copies. If the conditional mass of $G$ is $g$, the sum of
the squared group masses is at least $g^2/(C_3 S)$ by Cauchy-Schwarz.
Averaging and using $\mathbb E g>1/5$ gives
$$
 \Pr(\|v-v'\|_2\le3\varepsilon)\ \ge\ \frac{1}{25 C_3 S}.
 \tag{11}
$$

Let $B_i$ be the local difference for branch $i$. By independence and
(10) the probability all six are at most $\sigma$ in norm is
$O(\lambda^6 T^{-3/5})=o(1/S)$. Otherwise pick the first large index $i$
using **only** the branch draws. Let $\Delta_j$ be the difference from
the start of branch $j$ through the end of the suffix in that local
frame, and set $\Delta_7=0$. Common fixed words and common spacers cancel,
so $\Delta_j=B_j+Q_j\Delta_{j+1}$ for a rotation $Q_j$. Therefore either
$\|\Delta_i\|>\sigma/2$ or $\|\Delta_{i+1}\|>\sigma/2$.
For either candidate $j\le6$, condition on all variables except the
spacer just before branch $j$. Then $\Delta_j$ is fixed and independent
of that spacer. The total difference has the form
$A+R^{-d}D$ with $\|D\|=\|\Delta_j\|$ and $d$ the remaining spacer length.
When $\|D\|>\sigma/2$, (3) separates the possible rotated displacements
at distinct lengths by more than $\sqrt2\varepsilon$. A square of
sup radius $3\varepsilon$ contains at most $49$ such displacements by
partitioning each coordinate into seven bins of width at most
$\varepsilon$, including the final endpoint. Thus the chance of the
small total difference together with this large $\Delta_j$ is at most
$49 C_2\lambda/S$. Sum over the **two** candidates without conditioning
on a candidate having a large tail. The total upper bound is
$o(1/S)+98 C_2\lambda/S=o(1/S)$, contradicting (11).

### 7.2 Two diffuse outside blocks

Use blocks $A,B,C$ in order. Draw the outside blocks once, and the
middle block $B$ twice as in (10). Conditional on the outside blocks
and middle length, both suffixes are independent and have the same
conditional law. Their probability of both belonging to $G$ is at
least $1/25$ after averaging. By (10) the middle difference has norm
$\le\sigma$ with probability $O(\lambda)<1/100$ for large $T$. Thus we can
fix two middle values of the same length with difference $\delta$ of
norm $D>\sigma$ such that the common success probability is at least
$1/50$ over the **original independent outside laws**.

Let $a,c$ be the outside lengths. For a fixed $a+c$ the two suffixes
use the same set of representatives $P$. Their difference is
$Q R^{-a}\delta$ for a fixed rotation $Q$, since the outside blocks
are identical in both words. On common success there is an ordered
pair $(p,p')\in P^2$ satisfying
$$
 \|(p-p')-Q R^{-a}\delta\|\le4\sqrt2\varepsilon,\qquad
 \big|\|p-p'\|-D\big|\le8\varepsilon.
 \tag{12}
$$
Distinct $a$ in the allowed span give displacements separated by more
than $2\sqrt2\varepsilon$, by (3). For a given ordered pair at most 49
values of $a$ work, by binning the sup square of radius $6\varepsilon$
into seven bins per coordinate of width at most $2\varepsilon$. Then
$c$ is fixed by the total. We count length pairs, even when many
different values fit at one length pair.

**Thin annuli.** Put an edge from $p$ to $p'$ if the second inequality
in (12) holds. Write $N=|P|$. All distances and $D$ are at most one,
so squared distances on these edges differ from $D^2$ by at most
$16\varepsilon$. Put any two distinct centers at $(0,0),(d,0)$ by a
rigid motion. Here $d>\sigma$. If $(x,y),(u,v)$ are two common
neighbors, subtract their four squared distance conditions to obtain
$|2d(x-u)|\le64\varepsilon$. Hence
$|x-u|\le32\sigma^2\le\sigma/2$ for $\sigma\le1/64$, using
$\varepsilon=\sigma^3$. Since $|x|,|u|\le1$,
$|y^2-v^2|\le32\varepsilon+64\sigma^2\le96\sigma^2$. On each side of
the horizontal axis, assigning zero to the upper side,
$|y-v|^2\le|y^2-v^2|$. Thus every vertical coordinate on a nonempty
side lies within $10\sigma$ of one reference there. This interval uses
at most 41 bins of width $\sigma/2$ with the last endpoint included.
Two points in one bin violate separation. This gives at most 82 common
neighbors, including configurations near tangency.

Summing squared incoming degrees counts common neighbors over ordered
pairs of centers. This sum is at most $N^2+82N(N-1)\le83N^2$,
including equal centers. Cauchy-Schwarz gives at most
$\sqrt{83}\,N^{3/2}$ ordered edges. Since $N\le C_3 S$, summing over
at most $T+1$ totals bounds the number of successful length pairs by
$O(T S^{3/2})=O(T^{7/4})$. Each has probability at most
$C_5^2 T^{-9/5}$ by independence and the diffuse bounds in §6.3.
The common success probability is therefore $O(T^{-1/20})=o(1)$,
contradicting $1/50$. This exhausts the cases and proves (1).

## 8. What transfers

The proof uses an adjacent pair that realizes a fixed square at scale
$1/T$, block isometries whose angles add under concatenation, common
postselected reads satisfying (2), and the angular separation in §3.
For any other fixed irrational planar rotation with a nonzero adjacent
determinant the same result follows along its own strict records.
Shrink the two input grids by a fixed factor so the inverse pair stays
legal and keep the same kernel argument. More generally the proof works
on horizons where the projective angles in the tested span have a lower
spacing $c_0/T$ for fixed $c_0>0$. In (9) replace 22 by a fixed upper
bound for the number of separated lengths in an arc of size $64/T$,
and enlarge the bin denominator 100 and the angular upper constant as
needed. Enlarge also the packing constants in §7. Conversely a fixed
finite-order rotation can address the fresh-coin rounding schedule by keeping only its phase modulo
that order, for $O(T^3)$ autonomous width. This last observation uses
fresh coins, since reusing a seed entry at a repeated phase need not
give unbiased increments conditional on the past. It does not assert the
same upper bound for seed-only periodic machines.

The main comparison is between two clocks **under the same randomness
contract**. The proof gives the width orders and bit difference up to an
additive constant, with no claim of optimal leading constants, hardware
or energy costs, or an end-to-end formalization of the continuous model.

## 9. An exposed seed on the actual record sequence

This is a counterexample to interchanging the quantifiers for **the
specific finite-seed implementation of §2**, independent of the width
lower bound. It also supplies small exact experiments without optimizing
any deterministic table.

Write $c_i=(R^ie)_1$ for an age $0\le i<T$. In mesh units the
contribution to coordinate one is $10T c_i u_{T-i}$. Call an age
eligible when $10T|c_i|\ge1$. Then **every** mesh fraction $k/T$,
$0\le k<T$, can be realized by a legal input. Use $k/T$ for a positive
coefficient and $k/T-1$ for a negative one, divide by $10Tc_i$, and
optionally take zero when $k=0$. The finite rule rounds up exactly when
the independent integer $r_i\in\{0,\ldots,T-1\}$ is below $k$.

* At $T=122$ all ages are eligible. Use the single fixed word with
  $k=111$ throughout. With $N$ up-rounds the signed error in mesh units
  is $N-111$. The tolerance in the same units is $10\sqrt{122}$, strictly
  between $110$ and $111$. So the first answer fails exactly when all
  draws round down, of probability $(11/122)^{122}$. A nonzero
  translate of the unwrapped estimate cannot rescue this case, since
  $111h<\sigma$ and the period exceeds $2(\sigma+\varepsilon)$. This
  holds for every legal noise.
* At $T=786$ every age is again eligible. Now **first fix any seed**.
  At each age using $k=r_i$ produces signed error $-r_i/T$.
  Using $k=(r_i+1)\bmod T$ produces $(T-1-r_i)/T$, including zero
  when $r_i=T-1$. Form the all-down and the all-up word and choose
  the one with larger absolute error. The two magnitudes sum to
  $T-1$, so one is at least $785/2>10\sqrt{786}$. The absolute error
  is at most $(T-1)h<\sigma$ and zero noise lifts to that very
  estimate. This defeats **every exposed seed**, even though for
  each fixed word the machine succeeds with probability above $.99$.
  The kernel checks this with the physical rotation, an explicit
  modulo-786 phase, two modulo-441282 registers, and two independent
  786-entry seed vectors. For a fixed input each axis individually
  succeeds on seed mass greater than $199/200$ uniformly in noise.
  Their product is above $.99$ simultaneously for both axes. Age
  numbering in the finite proof reverses arrival order. Older inputs
  are applied first, and only the charged phase selects the next entry.
* More generally, at most one age per half of the record horizon is
  ineligible. Otherwise the sine of the angle difference would be at
  most $2/(10T)$ by the difference formula, contrary to §3. Set the
  ineligible inputs to zero. The same attack yields at least
  $(T-2)(T-1)/(2T)$ mesh units of error, exceeding $10\sqrt T$ for
  all sufficiently large records. The attacker uses the exposed seed
  to choose the entire word. Observing only past, used coins does
  not implement this attack.

### 9.1 The first two record horizons for this rule

The two thresholds above are minimal on the original sequence for
the rounding law of §2 with denominator $T$. The first concerns the
existence of a failing seed for some word. With the uniform finite
law that is exactly a positive failure probability. The second concerns
failure of **every** seed on a word allowed to depend on that seed.

For $T\le100$, any write changes a mesh coordinate by at most one
unit relative to its exact increment. The total error is at most
$T\le10\sqrt T$ mesh units. Thus every seed works for every word, query
and closed noise. For each even $T\le400$, take the constant coin
$r=T/2-1$ at every date and on both axes. Rounding up occurs precisely
when the fractional part is at least $1/2$. The total error is then at
most $T/2\le10\sqrt T$ mesh units. This one seed works universally.

For completeness, exact integer comparisons give the record horizons
through 786 as $2,6,14,20,34,88,122,332,786$. It suffices to exclude
denominators 51 through 60 using 44 and 201 through 392 using 166.
For each excluded $q$ and indicated $d$, the strict test is
$|\mathrm{Im}(3+4i)^d|5^q<|\mathrm{Im}(3+4i)^q|5^d$. The previous
bounds together with the two explicit witnesses prove the respective
first horizons **122** and **786**. There is no minimization over
other randomized algorithms or other choices of mesh.

## 10. Evidence, proof boundary and reproduction

Run **bash replay.sh** in this directory. No network, GPU, solver
service or writes to the release directory are required. It uses Python
3.12 standard library, Lean 4.36.0 at commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and built mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with its dependencies.
Set PATH to contain lean and leanchecker and LEAN_PATH to the absolute
compiled-library paths. An ancestor containing m2-tools with the
preinstalled lean-4.36.0-linux and mathlib4 is detected automatically
when LEAN_PATH is unset. M2_TOOLS can also specify that directory.
SHA256SUMS covers the inputs and expected outputs. The replay uses a
new temporary directory, compiles from source with --trust=0 and
warnings as errors, runs leanchecker on every module and compares both
transcripts and all 257 axiom reports. The only reported standard
axioms are propext, Classical.choice and Quot.sound. Some declarations
need fewer. Neither a custom axiom nor native evaluation is used in a
proof. The exact integer scans in Exposure use kernel reduction.

| Scope | Checked artifacts |
|---|---|
| Rounded writes and lifts | [Quantizer.lean](Quantizer.lean) proves conditional second moments for finite adaptive laws, the simultaneous tail calculation, finite rounding bias, phase and residue identities, and the actual floor lift. |
| Fixed-boundary laws | [Boundary.lean](Boundary.lean) composes stochastic word kernels, normalizes product factors on fixed endpoints and restrictions, and proves a rectangle with all slices good by maximizing successful mass minus two thirds of mass. This gives the same guarantee as the pruning argument in §6.3. |
| Retention | [TwinMoments.lean](TwinMoments.lean) proves invariance under sign flips and existence of jointly successful flips. Its stronger moment bounds are optional. [Posterior.lean](Posterior.lean) proves finite conditional Hilbert-space projection and telescoping identities and the innovation diameter bound from the translated kernel representation. |
| Iterating §6 | [Amplify.lean](Amplify.lean) proves the conditional row-pair law, common-success selection (select_rows and four_rows), double_lock for two rotations, joined_cover for the group and square count, the counting exponents, branch choice, atom improvement, summable losses, growth and terminal arithmetic. The theorem amplify takes the two numerical consequences of successful heavy cases as hypotheses. |
| Linking the middle delay to a probability bound | [Switch.lean](Switch.lean) combines row selection, the two-rotation comparison, local cell counts and the product law. Theorems single_obstruction and four_obstruction prove the two strict bounds in §6.2, given the angular bin budgets, atomic cell bounds, admissible geometric groups and pointwise relations within each group. In particular the four-row result assumes no bound on joint success mass. The theorem integrate uses the two bounds to select a product restriction. |
| Frames and collisions | [Geometry.lean](Geometry.lean) proves exact two-grid legality, the eight-test implication, strip and finite packing counts and arithmetic. [Collision.lean](Collision.lean) proves weighted collision bounds and shared-length averaging identities. [Spacer.lean](Spacer.lean) proves product resampling and a bound for two candidate spacers. [Assembly.lean](Assembly.lean) proves a finite incompatibility theorem for §7.1 using the same joint law on both sides, assuming geometric grouping, separated candidate rows, mass and atom bounds. |
| Annulus graph | [Incidence.lean](Incidence.lean) checks the six-branch and diffuse exponents, pair selection and product mass bounds and the thin-annulus graph count. Its fixed_total theorem takes local coordinates for common-neighbor sets and at most 49 length assignments per directed edge, then proves the squared support bound for one total. The older homogeneous scale calculations in Assembly and Incidence are auxiliary lemmas only. |
| Actual orbit and scheduling | [Orbit.lean](Orbit.lean) connects real sine and cosine to the integer orbit, proves unbounded strict records and the record at 393, derives the record sine and chord gaps, supplies legal adjacent inputs, and proves the physical centering, padding, concatenation and intervening-delay identities. |
| Exposed versus fixed | [Exposure.lean](Exposure.lean) checks the integer orbit through 786, gives the all-seeds attack, and verifies its zero-noise lift. [FiniteSeed.lean](FiniteSeed.lean) proves first-axis pointwise success. [Plant.lean](Plant.lean) proves the column sum matches the physical recurrence, and the charged phase and both residues implement the word sums. Its **RandomClock.Plant.physical_separation** verifies the two opposite quantifiers on the same full machine, with 99% simultaneous success on both queries and all allowed noises for each fixed word. |
| First failure horizons | [First.lean](First.lean) proves the record at 61, excludes two bands of intervening denominators, verifies the earlier universal successes and the 122 failure, and matches its general formula to the 786 physical machine. The two minimality theorems are first_bad_seed and first_all_exposed. |
| Exact CPU checks | [fixture.py](fixture.py) calls [quantizer.py](quantizer.py) through both public and charged clock APIs and compares a separate binary-power oracle, physical recurrence and polynomial seed counts. [EXAMPLES.json](EXAMPLES.json) includes all $6^{12}$ seeds for one six-input word aggregated by their physical states, all 123 up-counts for the fixed 122-word and the 786 construction. [checks.py](checks.py) independently evaluates a stationary three-state kernel, a public-date negative control, exact posterior losses, all 256 sign patterns of a diagnostic cube, 5,019 scalar grid pairs and 768 paired suffixes including intentional cancellations. The latter give $58259/155520$ by both grouping and direct enumeration. The suffix checks add 32 physical scalar runs for 16 outside length pairs and a 225-point rational annulus graph, with 1,656 ordered edges including 528 inexact distances. The bin-law check uses a synthetic test with 128 earlier and 129 middle rows. The two selected pairs have common success $41/42$ over the original outside law. Eight physical runs at $T=786$ verify cancellation at delay 6 and the restored gap after switching to 40, with an additional small-displacement control. See [DIAGNOSTICS.json](DIAGNOSTICS.json). |
| Raw evidence | [LEAN.txt](LEAN.txt), [CHECKER.txt](CHECKER.txt) and [SOURCES.json](SOURCES.json) preserve the actual reports and the GitHub commit and blob IDs consulted. |

**Written links between these checks.** No end-to-end Lean theorem
quantifies over all real-input controllers. The random experiment and
coupling of response tables, probability disintegration for the full
stream, realization of the Hilbert kernel by rectangles and its
application to the grids, scheduling of the blocks, passage from the
angle spacing to the bins of (9), application of the counting lemmas
to all successful samples of the controller, embedding into the suffix
obstruction and local annulus coordinates, and asymptotic comparisons
are written proofs. Continuous uniforms and arbitrary adaptive
strategies in §2 are justified by conditional second moments on paper.
The full finite theorem is about the specified controller at $T=786$.
It makes no optimality claim there. The small exact diagnostics test mechanisms and negative
controls. They do not establish the asymptotic exponent or realize every
hypothesis of the large-block contradiction.

## 11. Scope relative to earlier work

The [pinned deterministic lower bound](https://github.com/20171806011/EM-FloatFormer/blob/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower/README.md)
motivates the use of two frames and variable delays. Its selectable bad
word and its growing set of possible displacements cannot simply be
averaged over private randomness. The new ingredients here are the
posterior energy on a finite independent experiment, conditioning and
flips on a product of physical boundary labels, and the accelerated
growth from two intervening delays at two common frames. A paired
collision argument handles concentrated branches and a thin-annulus
incidence bound handles diffuse lengths. The
[earlier implementation](https://github.com/20171806011/EM-FloatFormer/blob/a2ce623070ac5b0777268abb78773645774849c9/research/causal-rotation-round4-upper/README.md)
supplies the idea of an explicitly charged residue phase. The
[earlier receipt analysis](https://github.com/20171806011/EM-FloatFormer/blob/b4454ee4197bd8a9852fa47f645abcd750d29d7f/research/causal-rotation-round3-risk/README.md)
kept deterministic loading. The repository's
[private versus shared seed experiment](https://github.com/20171806011/EM-FloatFormer/blob/0b5e17f61d044e33d808f2d617b9f9efe6bf33a0/research/causal-sufficiency-randomness-cuts/README.md)
and [finite risk regions](https://github.com/20171806011/EM-FloatFormer/blob/e5ce95b5545830fa8e759c2bc9b921bc1b5bc073/research/causal-sufficiency-risk-frontier/README.md)
use different finite interfaces.

For comparison, [Connolly, Higham and Mary](https://eprints.maths.manchester.ac.uk/2778/)
study probabilistic error analysis of stochastic rounding, and
[Wang](https://epubs.siam.org/doi/abs/10.1137/1.9781611978322.66)
studies deterministic approximate counting. Our upper-bound moment
calculation is elementary. The per-word lower bound with a stationary
random row and a noisy late probe is proved here without importing an
external streaming lower bound. This is a scope comparison, not an
exhaustive priority search.
