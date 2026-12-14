# Exact transfer region and the bit price of a delayed bridge

## 1. Synthetic law and information pattern

This is a constructed test, not an estimate of an existing instrument.
Write $\mu$ for normalized angular measure, $d\theta/(2\pi)$. At the
start of each independent episode draw fair independent signs $S,T,U,V$
and independent uniform phases $u,v$. $U,V$ are existing hidden targets,
not labels defined using the selected action. The two calibration packets
$X=(s,\theta)$ and $Y=(t,\phi)$ are noisy views of $(S,u),(T,v)$. Each
polarity passes independently through a crossover-$1/8$ channel. Each
phase adds independent circular noise with density, relative to $\mu$,

$$
K(x)=1/9+(16/45)(1+\cos x)^3 .
$$

A separate positive amplitude uniformly distributed in $(0,1)$ is
independent of everything else and present only in the current packet;
it can implement randomized encoding without a hidden persistent coin.
There are **no** shared external random seeds available after a write.
A causal policy first encodes $X$ into one of $M$ names. Only then does
the public instrument setting $d\in\{E,H\}$ become available, alongside
$Y$. It is fixed externally or selected independently, not adversarially
as a function of the particular old packet. Score each setting separately.
That second read writes exactly one of two names, sending $a=+1$ or $-1$.
The receiver buys **one** terminal observation $(r,w)\in[-1,1]^2$. Its
new name, one of four, must suffice for either question. Only after this
last write is the request for $U$ or $V$ revealed. No other input is
carried from stage to stage, including the old command log or the
instrument setting. The experimenter can of course score using the
independent stored truths, never shown to the controller.

In setting E use a positive-offset fringe, in H a coherent difference:

$$
G_E=\frac8{9\pi}ST\left(1+\tfrac12\cos(u-v)\right),\qquad
G_H=ST\cos(u-v).
$$

Define $q=1/2+(3/8)aG_d$ and $q_V=1/2+3/(16\pi)$.
Conditional on the hidden variables and chosen action the independent
two terminal densities relative to Lebesgue measure are

$$
p(r)=\tfrac12(1+Urq),\qquad p(w)=\tfrac12(1+Vwq_V).
$$

All cues and terminal channels are genuinely noisy. $K\ge1/9$, both
sign outputs occur, $|G_d|\le1$, and $q\in[1/8,7/8]$.
The calibrated attenuation $8/(9\pi)$ was chosen prospectively to match
the mean value of perfect feedback. It is not a parameter estimated
from results. The old calibration law and all resource budgets are
identical across settings and for both synthetic instruments.

## 2. Reduction to a decision problem with a real missing variable

The first Fourier moment of $K$ is $2/3$ and its sine moment is zero;
normalization follows by expanding the cubic. Independent uniform priors
therefore give independent uniform observed phases, and

$$
\mathbb E[\cos(u-v)\mid\theta,\phi]=\tfrac49\cos(\theta-\phi),\qquad
\mathbb E[ST\mid s,t]=\tfrac9{16}st .
$$

Consequently

$$
\mathbb E[G_d\mid X,Y]=\tfrac14 st\,C_d(\theta-\phi),\quad
C_E(z)=\tfrac2\pi(1+\tfrac29\cos z),\qquad C_H(z)=\cos z .
$$

Uniform, independent $U,V$ imply that the terminal receipts, before
revealing truth, are independent uniform readings with no dependence on
the history or action. The slope of the conditional likelihood for $U$
is always positive, including after any coarsening, so $\operatorname{sgn}r$
is simultaneously Bayes-optimal on every path; analogously report
$\operatorname{sgn}w$ for $V$. No other terminal rule improves either
at any fixed command policy, and four names suffice even though the
question is late. Integrating each half-density gives

$$
p_U(X,Y,a,d)=\tfrac58+\tfrac3{128}\,a st\, C_d(\theta-\phi),
\qquad p_V=\tfrac58+\tfrac3{64\pi}.
$$

Throughout $p$ is success, not loss. The full-history comparator sees
the **same noisy measured packets** and the same setting at the same
time. It buys the action $\operatorname{sgn}(st C_d)$, and is not told
$S,T,u,v$ or the question in advance. Since the mean of $|C_d|$ is
$2/\pi$ in either case, the comparator attains $p_*=5/8+3/(64\pi)$ on
both targets. A model-free fixed arm and all actions using only $Y$
score $5/8$ on U; the same is true with the old polarity erased. Report

$$
\eta_d=\frac{p_U(d)-5/8}{3/(64\pi)}
$$

and require V separately at $p_*$. No random mixture of the two
questions is used. This decision is for two specified late questions
scored separately in expectation, not every adversarial question rule.

**Matched local evidence.** At a fixed setting compare only receipts,
targets and controls that use retained earlier inputs. If the third
packet is omitted, the observable calibration law and both targets agree.
If the first or second packet is omitted, its fair polarity averages the
entire action-dependent term of the terminal likelihood to zero. The
second target channel is independent of this term. This proves equality
on every proper controlled projection, not just matching means or
accuracies. The mode tag is a controlled condition, not a random
feature included in the comparison. Under the two respective optimal
policies, the receipt-only proper projections with targets also agree:
with either early packet absent, averaging the remaining phase
difference makes $|C_d|$ have the same **mean**, and the terminal density
is affine in that value. These are stationary laws across independent
episodes, not a claim that the different read stages form a homogeneous
one-step process. An action or diagnostic log carrying information about
the missing packet is another observation; it invalidates the controlled
projection premise. Nor do we claim equality of complete fixed-action
joint laws including both early packets and the terminal truth.

## 3. The finite-dimensional interface

Let $q_j^\sigma(\theta)$ be any soft old encoding conditional on $s=\sigma$
and $\theta$, with nonnegative entries summing to one. Up to null sets
this includes arbitrary measurable encoders, and a deterministic encoder
of the independent old amplitude can implement any such table. Define

$$
x_{j\sigma}=\int q_j^\sigma\,d\mu,\quad
p_j=\tfrac12(x_{j+}+x_{j-}),\quad
d_j=\tfrac12(x_{j+}-x_{j-}),\quad
z_j=\tfrac12\int(q_j^+-q_j^-)e^{i\theta}\,d\mu .
$$

Here $p_j$ is a label mass, **not** a success probability. Write
$P_j(\phi)=\Re(z_j e^{-i\phi})$ and $c=2/9$. The optimal gains at **one
and the same** old encoding are precisely

$$
\eta_E=\sum_j\int |d_j+cP_j(\phi)|\,d\mu(\phi),
\qquad
\eta_H=\frac\pi2\sum_j\int |P_j(\phi)|\,d\mu(\phi)=\sum_j|z_j|.
$$

Indeed condition on label, $Y$ and setting, evaluate the signed action
advantage, and choose $a=t\,\operatorname{sgn}(d_j+cP_j)$ or
$t\,\operatorname{sgn}(P_j)$ respectively. These maps attain both bounds
because the mode is now revealed. They require only the two action names.
The normalization by a label mass cancels when averaging over labels;
zero cells need no special division. The integral identity for H is
the absolute mean of a shifted cosine. These formulas, with the
attainable moment region below, are an exact joint threshold test,
not two independently optimized cell lists.

**Moment region without enumerating measurable algorithms (written).**
Let $b(\theta)=(1,\cos\theta,\sin\theta)$ and
$v_j=(d_j,\Re z_j,\Im z_j)$. The exact set of attainable tuples is the
compact convex set specified by the support inequalities

$$
\sum_j c_j\cdot v_j\le
\tfrac12\int\left(\max_j c_j\cdot b(\theta)
                  -\min_j c_j\cdot b(\theta)\right)d\mu(\theta)
\quad\text{for every } (c_1,\ldots,c_M)\in(\mathbb R^3)^M .
$$

Necessity is pointwise: select among the allowed names for each sign.
For sufficiency, every linear functional on the left is maximized by
selecting the maximizing index for $+$ and the minimizing one for $-$.
Ties between identical functions can be fixed by index. Every other
difference of two constants-plus-sinusoids has at most two roots on the
circle. Splitting one fixed interval at all these roots yields at most
$M(M-1)+1$ angular pieces for each sign; zero-measure ties do not affect
moments. All sector maps with this many pieces, allowing repetitions and
zero widths, form a compact moment image: endpoint lists lie in a
closed simplex, label choices are finite and integrating $b$ gives
continuous endpoint functions. The convex hull is compact in finite
dimension, and each support value is already attained by that family.
A point outside it is strictly separated (e.g. use its vector from a
nearest point), contradicting the displayed inequalities. Any point in
the hull is a convex combination of at most $3M+1$ such maps: if a
combination uses more, an affine dependence allows one coefficient to
be reduced to zero while preserving the point and positivity of the
rest. Use the old ancillary uniform amplitude to pick the map **before**
outputting its label; no map identifier or random seed is available
later. The decoder uses the mixed moments. This is finite-dimensional
existence and synthesis, not a claim of polynomial-time optimization.

The same argument applies to real harmonics through degree $k$ when
after reduction every candidate terminal action score is affine in
the signed features $s(1,\cos\theta,\sin\theta,\ldots,\cos k\theta,
\sin k\theta)$, with independent later cues. A nonzero pair difference
has at most $2k$ roots by multiplication with $e^{ik\theta}$ and the
polynomial root bound. Use at most $kM(M-1)+1$ pieces per sign and
$(2k+1)M+1$ mixtures. Extra unsigned or label-mass features would need
their own moments and the corresponding support function. This
continuous moment extension is separate from the specific sharp prices
below and is a written argument, not a Lean claim.

## 4. Sharp common-suffix bound and realization

For an angular cell weight $0\le q\le1$ and any center $b$, every
$0\le t\le\pi$ gives the tangent bound

$$
\int q(x)\cos(x-b)\,d\mu(x)
 \le \cos t \int q\,d\mu + A(t),
\quad
A(t)=\frac{\sin t-t\cos t}{\pi}.
$$

Indeed the excess over $\cos t$ is dominated by the positive part of
$\cos(x-b)-\cos t$, whose integral is $A(t)$. Center each label at the
argument of $z_j$ and use the opposite center for its negative polarity.
Both cells get the bound; summing gives
$\eta_H\le \cos t+M A(t)$. At $t=\pi/M$ this is precisely

$$ f(M)=M\sin(\pi/M)/\pi. $$

Fold $\theta$ by half a turn when $s=-1$, quantize to $M$ equal sectors,
use their centers to choose the signed projection on receipt of $Y$,
and obtain equality. H exactness is impossible with finite $M$.
Integrating $1-\cos x\ge 2x^2/\pi^2$ on $[0,\pi/M]$ and using
$\sin x\ge x-x^3/6$ yield

$$ \frac{2}{3M^2}\le 1-f(M)\le \frac{\pi^2}{6M^2}. $$

For E the two old polarity cells give 1. A single cell gives zero.
Any two-name E-optimal encoder must retain polarity up to relabeling
and null sets, as the following bound shows.

Define the majority polarity error
$\Gamma=\frac12\sum_j\min(x_{j+},x_{j-})$.
Because $1+c\cos(\theta-\phi)\ge 7/9$ and $Y$ is independent,
any E decision loses at least $(14/9)\Gamma$ relative to its oracle.
For H use the tangent only on the majority polarity in each label;
the minority contribution is at most its mass. Thus

$$
\eta_E\le1-\frac{14}{9}\Gamma,\qquad
\eta_H\le\cos t+\frac{M}{2}A(t)+(1-\cos t)\Gamma .
$$

In particular, at $\eta_E\ge0.9$ and $M\le7$, $\Gamma\le9/140$;
putting $t=\pi/4$ yields $\eta_H<0.896$. Four sectors alone reach
$f(4)>0.9$, three cannot. With eight names store the visible polarity
and one of four **unfolded** sectors. This recovers 1 for E and $f(4)$
for H. Thus the separately registered **2/4/8** minimal library sizes
are exact. The particular H-only one-bit rule keeps a signed half-plane,
not the original polarity. In contrast a standalone E-optimal one-bit
record leaves conditionally uniform phase and unavoidably gives H gain
zero.

## 5. The whole accuracy ladder (post-freeze extension)

For $n\ge1$, set $t=\pi/n$. Any $M<2n$ must satisfy

$$
f(n)-\eta_H + \frac9{14}(1-\cos t)(1-\eta_E)
    \ \ge\ \frac{A(t)}2>0.
$$

Hence **exact E plus H at its n-sector optimum costs exactly $2n$**,
achieved by polarity and $n$ angular sectors. The same price holds
if both targets merely require $f(n)$, for every $n\ge2$. This last
statement is stronger than exact-E pricing: E may now be sacrificed.
There is no public per-episode seed remembered at the second read.

* For $n\ge4$, $t\le4/5$. The coefficient of $t^3$ in the lower
  bound on $A(t)/2$ is at least $(1/3-(4/5)^2/24)/(2\pi)>3/70$
  by the cubic sine lower bound and quartic cosine upper bound.
  The penalty term for $\eta_E\ge f(n)$ is at most
  $(9/14)(t^2/2)(t^2/6)\le (3/70)t^3$. Contradiction if H also passes.
* For $n=3$, $f(3)>0.8269$. Thus $\Gamma\le0.11128$. Set $t=1.1169$
  in the shared inequality for $M\le5$ (not $\pi/3$). Since
  $1-0.11128-5t/(2\pi)<0$ and $\cos t\ge0$, the quintic sine upper
  bound gives $\eta_H<0.8269$.
* For $n=2$, $f(2)=2/\pi$. Up to two names are excluded directly by
  the shared inequality at $t=\pi/2$. Three require a second geometric
  test, given next. The target at $n=1$ is zero; simultaneous zero
  improvement is free with one old name. The one-bit delay penalty is
  not claimed there.

### Three-name boundary

For each of three labels the E contribution is at most
$\max(|d_j|,2/(9\pi))$. To see this, combine suffixes $\phi,\phi+\pi$;
the mean of the absolute affine terms is the maximum of the two absolute
parts. Each projected harmonic has size at most $1/\pi$ by the tangent
at $\pi/2$.

If $|d_i|\ge1/\pi$ on one label, swap signs if needed and write
$a=x_{i+}$, $b=x_{i-}$. Then $a-b\ge2/\pi$. Apply the two-sign tangent
inequality to label $i$ at angles $2,0$ and to each remaining label at
$\pi/2-1,\pi/2$. This gives

$$
2\eta_H\le a\cos 2 + b + (1-a)\sin 1 + A(2)
                 +2A(\pi/2-1)+2A(\pi/2).
$$

Since $\cos 2-\sin 1+1<0$, this is largest at the relaxed boundary
$a=2/\pi,b=0$, and $\eta_H\le(\sin 2+2\cos 1+2)/(2\pi)<2/\pi$.

Otherwise, $\sum d_j=0$ implies
$\sum|d_j|=2\max|d_j|<2/\pi$. For E to reach $2/\pi$, at least one
of the above maxima must use $2/(9\pi)<0.071$. The other two must
therefore have combined absolute bias at least $0.565$: if even one
of these two used the floor as well, their combined maximum would
be at most $1/\pi+0.071<0.565$. For each of those two labels, applying
the tangent to the majority and minority with respective angles
$\pi/2+0.28,0$ bounds its H value by
$0.362p_j-0.638|d_j|+0.236$. On the remaining label use
$\pi/2-0.37$ on both signs, giving $0.362p_j+0.159$. Altogether
$\eta_H\le0.362-0.638(0.565)+0.472+0.159=0.63253<2/\pi$.
This closes the small case without discretizing any encoder.

Consequently for every $n\ge2$, if the instrument is identified before
compression then the larger of the two separate label requirements is
$n$; if identified just after, it is $2n$. The gain levels $f(n)$
tend to one. The exact one-bit statement concerns these matched levels;
the full moment criterion, rather than interpolating or rounding them,
is what applies to arbitrary pairs of thresholds.

