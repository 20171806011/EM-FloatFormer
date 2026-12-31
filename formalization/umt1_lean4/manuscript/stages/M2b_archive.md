## Archive rigidity: a two-bank specialization of Theorem II

The labels AR1–AR3 denote results. AR4–AR10 are their proof sections. The
derivations reproduce the *proved core* of the two-bank problem, not the
unresolved sharp first constant for unrestricted trees, the unresolved
intermediate critical window, or the second-order limiting behavior of the
finite-length optimum. Here and below, all constants in order notation are
uniform unless a dependence is indicated. All logarithms are natural. In this
chapter $|x|$ counts ones, $d_H$ is Hamming distance, $\oplus$ acts bitwise,
and $D(p\Vert q)$ on scalars is Bernoulli relative entropy.

### AR1. Profile, and the information-budget version

Two independent fair binary words of length $n$ are encoded as an index with
at most $2^n$ values per independent public tape. A uniformly random side is
erased and a uniformly random bit on that side requested, independently.
A reader has the tape, index, side and position free. It probes at most $k$
raw bits of the other word on **every path**, without inter-request caching.
Different rows (requested bits) may have arbitrary overlapping, adaptive trees.
$D_k$ is the minimum mean bit error for one fixed archive, changing the tree
but not the archive between budgets; take $D_k=D_n$ for $k>n$.
$W$ contains the tape and index, and $U,V$ are the words XORed with their
respective zero-read predictions. Full-read predictions on these residuals
are $I=I(W,V)$ for $U$ and $J=J(W,U)$ for $V$. All ties may be fixed.
Independent private tapes can be exposed in a converse and the original
rules retained or improved; at fixed length the finite list of deterministic
strategies suffices. In particular all uniform-fiber arguments below first
expose the independent encoder tape, retaining the tested reader and
allowing both optimal endpoint errors to decrease. This decreases the
slack for a converse. A hidden stochastic encoder need not have uniform
fibers. AR3's upper comparison uses the deployed archive without exposure.

Let $h(x)=-x\ln x-(1-x)\ln(1-x)$ with the usual zero convention. Define
$$
 h(d)=\tfrac12\ln2,\quad a=b+d,\quad h(a)+h(b)=\ln2,
 \quad 0<b<d<a<\tfrac12 .
$$
These roots are unique by strict increase ($d<1/4$ and
$h(2d)+h(d)>\ln2$). Use the following **local** constants; in particular $B$
is not a likelihood-diameter bound:
$$
 A=h'(a),\quad B=h'(b),\quad\Lambda=A+B,\quad
 c=1-2b,\quad M=1-b,\quad\theta=(a-b)/c,\quad
 e_*=2b(1-a),\quad \delta_*=e_*-b.
$$
Thus $a\in(.17240,.17241)$, $b\in(.06237,.06239)$ and
$\delta_*\in(.0408,.0410)$. The slack is **endpoint distortion**, not an
extra bit rate:
$$
 g_n=\max(D_0-a,D_n-b),\qquad
 L_k(\varepsilon)=\liminf_{n\to\infty}\inf_{g_n\le\varepsilon}(D_k-b),
 \qquad K^*=\inf\{k\in\mathbb N:k\ge1,\ L_k(\varepsilon)\le\tau\}.
$$
An empty infimum is infinite. Fix $\varepsilon,\tau,k$ before taking the
length limit.

For sufficiently small $\varepsilon>0$ put $P=a+\varepsilon$,
$Q=b+\varepsilon$ and choose the small positive $t$ with
$$
 u=Q-Pt,\quad v=Q+(1-P)t,\qquad
 h(P)+(1-P)h(u)+P h(v)=\ln2 .
$$
Then $E_1=b+L_1=2(1-P)u=e_*-\Theta(\sqrt\varepsilon)$.
For every $\tau\ge0$, $K^*=1$ if $\eta=E_1-b-\tau\le0$;
otherwise, with $H_0=\varepsilon^{-1/2}$, $L=\ln(e/\eta)$,
$\ln_+(x)=\max(0,\ln x)$, there are absolute positive constants bounding
$$
 H_0+\frac{\eta}{\varepsilon}(1+\eta\ln(1/\varepsilon))
 \ \lesssim\ K^*(\varepsilon,\tau)\ \lesssim\
 H_0(1+\ln_+(H_0/L))+\frac{\eta}{\varepsilon}\ln(1/\varepsilon).
 \tag{AR1}
$$
In fact at **every** length, if $g_n\le\varepsilon$, $k\ge1$ and
$p=E_1-D_{\rm dec}>0$ for a specified depth-$k$ decoder, then
$$
 k\gtrsim H_0+p/\varepsilon,\qquad
 k\varepsilon\gtrsim p^2\ln(e k).
 \tag{AR1f}
$$
For each $0<\gamma<\delta_*$ this yields uniformly for
$0\le\tau\le\delta_*-\gamma$ the order
$\Theta_\gamma(\varepsilon^{-1}\ln(1/\varepsilon))$.
For $0<\eta\le e^{-c_0H_0}$ and fixed $c_0>0$ the order is
$\Theta_{c_0}(H_0)$. When $\eta=\varepsilon^{\nu+o(1)}$, $\nu\ge0$,
the power exponent $\ln K^*/\ln(1/\varepsilon)$ tends to
$\max(1/2,1-\nu)$ by squeezing. No matching logarithm in the remaining
window is inferred.

**AR1K (information-budget obstruction).** For each fixed $\gamma>0$
there exist a neighborhood of $(a,b)$ and $c_\gamma>0$ with the following
property for every $(p_0,q_0)$ in that neighborhood and every $n,k\ge1$.
Allow *any* joint law of $(W,U,V)$, with binary length-$n$ words, and any
deterministic centers $I(W,V),J(W,U)$. Let $\mathscr L$ be the sum of the two
marginal KL costs given $W$ against independent $\mathrm{Ber}(p_0)$ bits
and the two conditional KL costs given $W$ and the other word against
independent $q_0$ flips of the respective center. Costs are averaged over
all conditioning variables and **not** divided by length. Uniformly random
side and position have the same conventions as before. Here $D_{\rm dec}$
is the error of a reader with a pathwise cap of $k$ probes of the opposite
word. Only $W$, independent reader coins and the independent side and index
are free; any extra correlated side information must enter $W$ before all
four costs are computed. Then
$$
 D_{\rm dec}\le e_*-\gamma
 \quad\Longrightarrow\quad
 k\,\mathscr L/(2n)\ \ge\ c_\gamma\ln(e k).
 \tag{AR1K}
$$
There is no cardinality, independence or uniform-fiber assumption here.
A fresh independent tape for reading may be included in $W$. A standard
Borel background can be replaced by the tuple of the two center maps and
all reading trees as functions of the word, since that tuple is finite at
fixed $n,k$, leaves error unchanged and by convexity cannot increase the
four costs.

**AR1C (entropy-rich blocks).** Uniformly for $(p_0,q_0)$ in a sufficiently
small fixed neighborhood of $(a,b)$ and all sufficiently large $k$ there
is a pair $X,Y$ of binary $k$-words, exchangeable under swapping the two
words (not necessarily under simultaneous coordinate permutations), with
$E|X|=kp_0$ and a fixed nearest-center map $C$ such that
$$
 E d_H(X,C(Y))\le k q_0,\qquad
 H(X,Y)\ge k[h(p_0)+h(q_0)]-\tfrac12\ln k-O(1).
 \tag{AR1C}
$$
This is an inner distribution, **not** a standalone archive. Separately,
there are standalone $k$-bit archives of two $k$-words with
$D_0\le a+C_b\ln k/k$ and $D_k<b$ for all sufficiently large $k$.

### AR2. An explicit all-length remainder

For the original two-bank model, including independent public tapes,
$$
 -64\ \le\ n\Lambda\inf g_n-\ln n\ \le\ 32
 \qquad(n=1,2,\ldots).
 \tag{AR2}
$$
These deliberately loose additive constants are proved below. The exact
leading coefficient does not specify a limit for the bounded remainder.

### AR3. Interruption without changing the archive

At each side, position and $W$ require one tree not told the eventual
budget. It can report at each depth. The least universal $C$ such that every
archive admits mean error at most $D_k$ at time
$\min(n,\lceil Ck\rceil)$ for every $k=0,\ldots,n$ is $4$. The lower
bound holds even if only sequences with $g_n\to0$ are tested. This
compares against the budget-specific optimal policies for the **same**
archive, not against a simultaneous optimum over different archives.

### AR4. Slack accounting, translation and the upper bounds

**Conventions for KL.** Expanding logarithms gives the chain rule.
Nonnegativity follows from $-\ln x\ge1-x$; dropping coordinates and joint
convexity follow by applying the rule before forgetting an auxiliary label.
Adding a report to a conditioning set with the same reference increases
the average KL by the corresponding conditional information. For a product
reference the costs of subwords of multiplicity at most $r$ sum to at
most $r$ times the whole cost: expand in the same order and drop prior
variables outside each subword. If the subwords depend on a record, first
condition on and charge that record. We use $D(p\Vert q)\ge2(p-q)^2$
by twice differentiating, hence the TV version by projection onto the
positive difference set. Also $D(P\Vert Q)\le\sum(P-Q)^2/Q$ by
$\ln x\le x-1$, and
$E_P F\le D(P\Vert Q)+\ln E_Q e^F$ by tilting. These estimates are used
for finite alphabets or finite exponential moments.

In the original model the pair given $W$ is uniform on a nonempty fiber,
and $H(U,V|W)\ge n\ln2$. At $(p_0,q_0)=(a,b)$ the four costs satisfy
$$
 \mathscr L+2[H(U,V|W)-n\ln2]
 =2n[A(D_0-a)+B(D_n-b)]\le 2n\Lambda g_n .
 \tag{AR4.1}
$$
Indeed the two marginal cross-entropies are affine in the one counts,
the conditionals in the error counts; subtract the joint entropy twice.
A nonempty uniform conditional fiber is not a full-support nonuniform
product of $b$ flips, so $g_n>0$.

The entropy equation defining $t$ has positive surplus at zero; its
derivative $P(1-P)[h'(v)-h'(u)]$ is negative for $t>0$ locally. Its surplus
is $\Lambda\varepsilon-\frac{a(1-a)}{2b(1-b)}t^2+ O(\varepsilon^2+\varepsilon t^2+t^3)$, proving existence, uniqueness
locally and $t\asymp\sqrt\varepsilon$. In particular
$\Delta=h'(u)-h'(v)\asymp\sqrt\varepsilon$.

For a target $U_i$ write $z_i$ for its conditional error about $I_i$ given
$W,V$; reverse the letters in the other direction. Let $\mathcal K$ be
the four-cost sum with marginal bias $P$ and conditional flip rates
$[z_i]_{[u,v]}$ (clipped to this interval). In each direction pair the
targets bijectively to survivor bits $Y_i$, with the bijection chosen
using $W$, the survivor and fresh coins only. Let $\mathcal K'$ instead
use rates $\alpha_{Y_i}$, $\alpha_0=u,\alpha_1=v$, without changing the
true conditional law. Put $S=(2n)^{-1}\sum E(1-Y_i)z_i$ over both
directions, $S_0=(1-P)u$. If $g_n\le\varepsilon$ then
$$
 0\le\mathcal K\le\mathcal K'
 \le2n\{[h'(P)+\ln((1-u)/(1-v))](D_0-P)
           +h'(v)(D_n-Q)+\Delta(S-S_0)\}
 \le2n\Delta(S-S_0).
 \tag{AR4.2}
$$
Clipping minimizes each conditional cross-entropy over the interval;
before subtraction the conditional contribution per bit averages
$-(1-D_0)\ln(1-u)-D_0\ln(1-v)+h'(v)D_n+\Delta S$.
Using the common rate $Q$ also gives
$\mathcal K\le2n[h(P)+h(Q)-\ln2]\le2n\Lambda\varepsilon$.
If a report adds $o(m)$ mutual information with the words given $W$,
all old costs increase by at most $o(m)$ for unchanged references.
Whenever a new array of rates in a fixed compact interior interval
differs by total mean square $o(m)$ from old rates, old cost $o(m)$
implies new cost $o(m)$: apply the two Bernoulli quadratic bounds along
the same physical chain. Only the changed coordinates incur the extra
squared differences.

#### AR4a. Inner flags and exterior translation

Use fixed block size $k$, a publicly prearranged block type $Z$, a
latent flag word $F$, and residuals $X,Y$ exchangeable given $Z,F$.
The type and flag alphabets are finite for fixed block parameters.
Use zero for zero reads, $FX$ (coordinatewise multiplication) for a full
read predicting $Y$ once the flag is recovered, and any local predictor
using only $Z,X$. The roles may be reversed. If
$$
 kT:=H(X|Z)+H(Y|X,F,Z)>k\ln2,
$$
all three specified losses are simultaneous upper bounds in the length
limit, with hard endpoint feasibility whenever the two endpoint losses
have strict slack. This also holds with an arbitrary full predictor based
on $X,F,Z$.

Indeed prearrange $m$ types with frequencies tending to their law. Put
$I_f=I(F;X|Z)=I(F;Y|Z)$ so $kT=I_f+H(X,Y|F,Z)$. If $I_f>0$ choose
$0<R<I_f$ with $R+H(X,Y|F,Z)>k\ln2$; otherwise take $R=0$. Generate
$\lfloor e^{mR}\rfloor$ independent flag sequences, each by the conditional
product law. Choose a uniform label and generate residual pairs independently
blockwise from its flags. Each survivor decodes the unique label with
log-likelihood ratio against its type-only marginal exceeding
$m(I_f+R)/2$ (trivial with one label). For the true label the score is a
sum of independent bounded terms on the positive support, with mean
$m(I_f+o(1))$; a wrong label has exponential score of expectation one.
Variance and union bounds suffice on both sides. The negative conditional
log-likelihood and the prescribed losses concentrate by the same variance
bound. Fix a table with good probability tending to one. Each good label
and pair has mass at most
$\exp[-m(R+H(X,Y|F,Z)-o(1))]$, and its pair identifies the label.
Thus for $n=mk$ there are at least $\exp[n(\ln2+\xi)]$ distinct good pairs
for some $\xi>0$. Sample $2^n$ independent uniform XOR translations. For
each fixed source pair, the chance none hits the good set is at most
$\exp(-e^{n\xi})$. Fix a table with no larger mean failure; store only
a hitting index, or a default on failure. A probe XORs out its known
translation and predictions XOR back. No latent flag is supplied to a
local reader. If the flag is constant, the same argument works without
exchangeability, charging the prescribed losses in both directions.

For one bit take
$$
 r_0=u/(1-v+u),\quad r_1=u/(u+v),\qquad
 \Pr(F=1)=(P-r_0)/(r_1-r_0).
$$
Given $F$, draw $X$ with bias $r_F$; take $Y=FX$ flipped at rate
$\alpha_X$. The two off-diagonal probabilities agree for each flag,
$r_0<P<r_1$ near the limit, and the endpoint and copy errors are
$P,Q,2S_0$. Use a slightly smaller positive slack and then a slightly
smaller $t$ than its root to get strict entropy and endpoint slack.
Taking limits proves $b+L_1\le E_1$; the finite converse follows in AR8.


#### AR4b. Proof of AR1C, and the wide-block regime

We will use a binomial fact uniform over probabilities bounded away from zero
and one. For $m$ trials every atom within a fixed multiple of $\sqrt m$ of
the mean is $\asymp m^{-1/2}$ and the maximum is $O(m^{-1/2})$: the mode
is within one of the mean, a radius $\sqrt m$ contains at least $3/4$ of
the mass by the variance bound, and successive mass ratios
$(m-j)p/[(j+1)(1-p)]$ are $1+O(m^{-1/2})$ in each such window.

Write $p=p_0,q=q_0,\alpha=h'(p),\beta=h'(q)$,
$R_0=h(p)-h(q)>0,\ \vartheta=(p-q)/(1-2q)$.
Draw $N=\lfloor c_1\sqrt k e^{kR_0}\rfloor$ centers with independent
$\mathrm{Ber}(\vartheta)$ coordinates. From one center $C$ take an
independent $q$-flip output $X$. With $j=|X|$, $l=d_H(X,C)$ retain
the two strips
$$
 \sqrt k\le |j-kp|\le2\sqrt k,\qquad
 l=\max\{d'\in\mathbb Z:d'\le kq+\alpha(j-kp)/\beta,\
                         d'\equiv j-|C|\pmod 2\}.
$$
If $||C|-k\vartheta|\le\sqrt k$, each strip has mass at least
$c_2/\sqrt k$. Indeed for each allowed $j$ the two flip counts
$(l\pm(j-|C|))/2$ are in fixed central windows of independent binomials
of sizes comparable to $k$, giving mass $\gtrsim1/k$ per $j$.
A random center is typical in this sense with probability at least $3/4$.

Require also that this center be uniquely nearest. For fixed $x$,
$|x|=j$, a fresh random center $C'$ satisfies
$$
 \Pr(d_H(x,C')=d')
 =e^{-kR_0+\beta(d'-kq)-\alpha(j-kp)}
 \Pr_{\rm ideal}(d_H(X,C')=d'\mid X=x)
$$
by Bayes' formula under the center/flip experiment. Its posterior has
independent error probabilities $(1-\vartheta)q/p$ at ones and
$\vartheta q/(1-p)$ at zeros, giving maximum point mass $O(k^{-1/2})$
for the distance by convolution. Summing geometrically through $l$ bounds
the rival chance by $O(e^{-kR_0}/\sqrt k)$. Choose $c_1$ small so the
total rival probability is at most $1/16$. For each typical center the
chance either strip loses more than half its mass is at most $1/4$ by
Markov's inequality. There is therefore a table with at least half of
all centers typical and retaining both fractions. Choose uniformly among
these centers, then mix its two conditional restricted strip laws to make
$E[j|C]=kp$; this gives $kq-2<E[l|C]\le kq$. Each restricted entropy is
$kh(q)+\beta E[l-kq\mid C,\text{strip}]+\ln(\text{retained mass})$.
Generate $X,Y$ independently by this mixture given $C$. Both identify $C$,
and the joint entropy is at least
$\ln(N/2)+2kh(q)-\ln k-O(1)$, as required.

For the standalone statement use a different argument. Put
$p=a+100\ln k/k,\ q=b-\ln k/k$. Use the one-bit experiment above with
$r_0=q,r_1=1/2$, flag probability $(p-q)/(1/2-q)$ and constant flip $q$.
Then $I_f+H(X,Y|F)=h(p)+h(q)\ge\ln2+100\ln k/k$ eventually since
$100A-B>100$. Round the eight positive cell counts to integers summing
to $k$, changing each by at most one. Draw
$\lfloor e^{kI_f}k^{-10}\rfloor$ independent product flag words and use
one uniform label. Require the rounded triple type exactly, and that no
other label have either corresponding flag/survivor type. The rounded type
has probability at least $c'(k+1)^{-8}$: under its empirical law it is a
mode (move one count from an overfull to a deficient cell), and changing
to the original law costs the factor $e^{-kD({\rm type}\Vert{\rm law})} =e^{-O(1/k)}$. Given a true rounded triple each rival has probability at
most $2e^{-kI_f+O(1)}$ of matching either projection: count compatible
words using the conditional empirical product distribution, and multiply
by the mass of one such word. All empirical entropies differ by $O(1/k)$
because the limiting cells are interior. Fixing a table with good
probability at least half this type bound, each good triple has probability
at most $O(k^{10})e^{-k(I_f+H(X,Y|F))}$ and a good pair identifies its
label. Hence at least $2^k k^2$ good pairs exist for large $k$. Using
$2^k$ translations as before leaves failure at most $e^{-k^2}$ and
proves the claimed standalone bounds.

Set $r=e_*-(b+\tau)\asymp\sqrt\varepsilon+\eta$ when $\eta>0$.
Use a fraction $\lambda=\min(1,2r/\delta_*)$ of coordinates in these wide
blocks and use the one-read construction approaching $(a,b,e_*)$ on the
rest, in a separate part of the same index. Choose
$k=\lceil C(\sqrt\varepsilon+\eta)\ln(1/\varepsilon)/\varepsilon\rceil$;
large fixed $C$ gives $\lambda C_b\ln k/k<\varepsilon/2$. For
$\lambda<1$ the limiting local error is at most
$e_*-\lambda\delta_*<b+\tau$; for $\lambda=1$ the standalone bound
suffices even at $\tau=0$. Rounding fractions is harmless by taking the
length subsequence after the parameters. This proves the upper bound when
$L<H_0^{2/3}$ because then $\ln(H_0/L)\ge(\ln H_0)/3$.

#### AR4c. The rare end: reweighting only a narrow likelihood strip

Fix the one-bit root table with $P,Q,u,v$ as in AR4a. Denote its survivor
kernel by $W_F=\mathrm{Ber}(r_F)$, target kernel by $V_{F,X}$ and marginal
by $\pi_P=\mathrm{Ber}(P)$. In an arbitrary symmetric block experiment
of AR4a set $P'=E|X|/k$, $Q'=E d_H(Y,FX)/k$,
$S'=E\#\{i:X_i=0,Y_i=1\}/k$ and
$$
 D'= E D(P_{X|Z}\Vert\pi_P^k)+E D(P_{Y|X,F,Z}\Vert V_{F,X}^k).
$$
The superscript on the kernel denotes its coordinatewise product.
Expanding the cross-entropies as in AR4.2 gives
$$
 T-\ln2=[h'(P)+\ln((1-u)/(1-v))](P'-P)
       +h'(v)(Q'-Q)+\Delta(S'-S_0)-D'/k .
 \tag{AR4.3}
$$
Any nearby triple $(\bar P,\bar Q,\bar S)$ is realized by the independent
one-bit construction with $\bar u=\bar S/(1-\bar P)$ and
$\bar v=(\bar Q-\bar S)/\bar P$; a change at most $w$ in these moments
costs $D'=O(kw^2)$ by smoothness and the quadratic KL bound. No ordering
of the adjusted rates is needed.

In the root experiment let
$\xi=\ln[W_F(X)/\pi_P(X)]$, with $\xi'$ replacing $X$ by $Y$;
$\psi(z)=\ln E e^{z\xi}$, $R=\psi'(z)$, $J=zR-\psi(z)$.
Uniformly for $k^{-1/4}\le z\le z_0$ with $z_0>0$ sufficiently small,
$R\gtrsim1,\ J\asymp z^2$: the limiting mutual information and tilted
variance are positive. Put
$$
 N=\lceil e^{kR}\rceil,\quad p_*=e^{-kJ}/\sqrt k,\qquad q_*=p_*/z .
$$
The public type $Z$ now comprises a table of $N$ independent root-law
flag words. Take one uniform row as $F$ and generate $X,Y$ coordinatewise
by the root law. This defines $P^0$, including the true row number.
It is not the long flag codebook in AR4a. Define
$$
 x=\sum_i\xi_i-\ln N,\quad y=\sum_i\xi'_i-\ln N,\quad
 \mathcal B=[8,12],\quad j=\#\{i:F_i=0,X_i=1\},\quad
 g=P^0(y\le12\mid F,X).
$$
For a fixed $c_2>0$ small enough,
$$
 \begin{split}
 P^0(x\in\mathcal B)&\asymp p_*,\quad P^0(x>12)=O(q_*),\\
 E^0[1_{\{x\le12\}}\ln(1+e^x)]&=O(p_*),\\
 P^0(x\in\mathcal B,\ j\ge c_2 k,\ g\ge .99)&\gtrsim p_* .
 \end{split}\tag{AR4.4}
$$
Tilt by $e^{z\sum\xi_i-k\psi(z)}$. The true triples remain independent,
$E_z x=o(1)$. Each unit interval has tilted mass $O(1/\sqrt k)$ and
$\mathcal B$ has at least $c'/\sqrt k$: expose flags and the $X$ bits
where $F_i=0$. The remaining sum is a translated scaled binomial of mesh
$h'(P)-h'(r_1)\to A\in(1,2)$ with interior parameter. Its length is at
least a fixed fraction of $k$ except with probability $O(1/k)$ by variance.
Its conditional mean is within $C\sqrt k$ of zero with probability at
least $3/4$ for a large constant $C$, by total variance. Apply the local
binomial bounds of AR4b. Untilt with
$\exp[-kJ-zx-z(\ln N-kR)]$; the right geometric tail costs $O(1/z)$,
and for $x<0$ the logarithm is at most $e^x$, proving the first two lines.
Under this tilt $j<c_2 k$ has probability $O(1/k)$, and exchangeability
gives $E^0(\xi-\xi')=0$,
$\partial_z E_z(\xi-\xi')|_0=E^0(\xi-\xi')^2/2>0$ uniformly near the
limit. Thus $E_z y\le-c'kz$. The fourth centered moment of the bounded
independent sum is $O(k^2)$ by expanding (only pairs or fourth powers
survive), so $P_z(y>12)=O(1/(k^2 z^4))=O(1/k)$. The tilt depends on
$F,X$ only, so $P_z(g<.99)=O(1/k)$. Removing both exceptions and untilting
on the strip proves the last line.

Reweight $P^0$ by $w/E^0 w$, taking $w=0$ for $\max(x,y)>12$,
$w=1/z$ for $\max(x,y)\in\mathcal B$, and $w=1$ otherwise.
Call the new law $P^1$, and prearrange type frequencies by **its**
$Z$ marginal. Symmetry is preserved. From AR4.4, $E^0w=1+O(q_*)$,
the TV and all three moment shifts are $O(q_*)$,
$D(P^1\Vert P^0)=O(q_*\ln(e/z))$, and $kq_*=o(1)$.
In fact
$$
 D'\le C_4 q_*\ln(e/z).
 \tag{AR4.5}
$$
For the conditional part use the joint KL chain rule. For the marginal
part upper bound it by $D(P^1_{Z,X}\Vert P^0_Z\pi_P^k)$. Insert the
subprobability $\widetilde P=1_{\{x\le12\}}P^0$ as intermediate measure.
The KL to its projection is at most $D(P^1\Vert P^0)$ by the log-sum
inequality since $P^1$ is supported on the truncation. The remaining
log density has argument $\sum_{i:x_i\le12} e^{x_i}$ with $x_i$ the score
for row $i$. Conditional on true row number, flag and both words, the
other rows are still independent and each $e^{x_i}$ has expectation $1/N$
by the root marginal. Jensen bounds the expected log by $\ln(1+e^x)$;
average using $w\le1/z$ and AR4.4.

Under $P^1$ the last event of AR4.4 has probability $\gtrsim q_*$:
retain $y\le12$ and multiply by $1/z$ there. Given $Z,X$, the posterior
row weights are proportional to $e^{x_i}E^0[w|i,Z,X]$. On the event the
true weight is at least $.99e^8/z$. Given the true row number, flag and
words, the expected sum of rival weights is at most $1/z$, so with
conditional probability at least $.9$ the true posterior exceeds $.99$.
Given this row and $Z,X$, the target law is its root conditional law
restricted to $y\le12$, TV change at most $.01$. Each $F_i=0,X_i=1$
coordinate then has posterior one probability given $Z,X$ at most
$v+.02<1/4$. Replacing copy by zero there saves at least $1/2$ each.
The event itself need not be visible: the Bayes predictor using just
$Z,X$ improves weakly everywhere and by this amount on those realizations.
Thus it saves at least $c_5 q_*$ over copy in block-average risk,
symmetrically.

Use this law on half the blocks, and on the other half the adjusted
one-bit product law with
$$
 \bar P=2P-P',\quad \bar Q=2Q-Q',\quad
 \bar S=2S_0-S'+C_5 q_*\ln(e/z)/(k\Delta),\qquad C_5>C_4+1 .
$$
If $k\sqrt\varepsilon\ge C_6\ln(e/z)$ with $C_6$ large, these changes
are $O(q_*)$, costing $O(kq_*^2)=o(q_*)$. By AR4.3–AR4.5 the mixed
entropy has strict surplus, the endpoints are $P,Q$, and the mixed copy
cost above $E_1$ is at most $c_5 q_*/4$ by enlarging $C_6$.
Reduce $\bar P,\bar Q$ a sufficiently small positive amount keeping
$\bar S$ fixed; continuity preserves both the entropy and local gain.
AR4a gives $b+L_k\le E_1-c_5 q_*/4$.
For $L\ge H_0^{2/3}$ set
$k=\lceil C_7 H_0(1+\ln_+(H_0/L))\rceil$ and
$z=c_7\min(1,\sqrt{L/k})$. Choose $c_7$ first so $kJ\le L/4$ and then
$C_7$ large: $\ln(e/z)\le\ln(e/c_7)+\frac12\ln(2C_7)+\ln_+(H_0/L)$.
As $L/\sqrt k\to\infty$ uniformly, $z\ge k^{-1/4}$ and
$q_*/\eta\ge e^{3L/4-1}/\sqrt k\to\infty$. This completes the upper
bound of AR1.


### AR5. Why a calibrated noisy word can do no better than copying

A one-coordinate posterior statement is not a product posterior statement.
This section supplies the stability implication needed below, including the
case of an arbitrarily long observation word per expected target. We give a
level-one proof; the scalar step uses **two** bounds obtained by splitting
off a coordinate, avoiding an assumption of pairwise independence after
selecting that coordinate.

Consider a sequence of finite experiments, background $D$ specifying
$m_D$ rows, $m=E m_D>0$ (possibly tending to zero), and use
$\langle f\rangle=m^{-1}E\sum_i f_i$. A visible word $X$ has arbitrary
finite length given $D$. Hidden data $Y$ specify binary centers $J_j$
and binary row marks $T_i$ (both in $\{0,1\}$), together with $D$. A reference draws independent
$J_j$ and then conditionally independent $X_j$ with biases $v_{0j},v_{1j}$
tending uniformly to $b,M$. Its marginal bias is common $P\to a$ (uniformly in $D$),
so the center prior is $\theta_j=(P-v_{0j})/(v_{1j}-v_{0j})$.
The table parameters may depend on $D$. Write $\pi$ for its observation
product, $Q_Y$ for its conditional product and $\zeta_j(x)$ for the ideal
center posterior, extended affinely from the bit values. Suppose
$$
 K_m+K_c+\sum_j E(E[J_j|D,X]-\zeta_j(X_j))^2=o(m),\quad
 K_m=E D(P_{X|D}\Vert\pi),\quad K_c=E D(P_{X|D,Y}\Vert Q_Y),
 \tag{AR5.1}
$$
and for **every** auxiliary record $L$, even using both sides and coins,
$$
 H(L|D)=o(m)\quad\Longrightarrow\quad
 \langle(E[T_i|D,L]-\theta)^2\rangle=o(1).
 \tag{AR5.2}
$$
Set
$$
 s=a(1-a),\quad v_\theta=\theta(1-\theta),\quad
 R=c^2v_\theta/s=1-b(1-b)/s<.591,\quad
 H=M/2,\quad U_0=M(\theta-a/2).
$$
For arbitrary $f_i=f_i(D,X)\in[0,1]$,
$$
 G:=U_0+H\langle f\rangle-\langle Tf\rangle\ge-o(1).
 \tag{AR5.3}
$$
If $G\to0$ there is a deterministic record of $D,X$ with entropy $o(m)$
given $D$, specifying a column $l_i$ per row or an abstention, with
expected abstentions and total expected
$|f_i-X_{l_i}|+|T_i-J_{l_i}|$ on specified rows all $o(m)$.
The expected fraction of rows attached to columns used more than $C$ times
has limsup tending to zero as $C\to\infty$.

#### AR5a. Small records and conditional projections

We spell out the limiting convention to avoid any bounded aspect-ratio
assumption. Pass on any subsequence to a free ultralimit (extend the
cofinite filter to a maximal proper filter by the chain-union argument
and Zorn's lemma; for a bounded scalar sequence nested closed bisections
give its unique limit). A counterexample separated by a fixed positive
amount on a subsequence suffices for any failed conclusion. A premise
about every $o(m)$ record applies also along this filter: otherwise
extract a subsequence with entropy ratios tending to zero and use trivial
records off it. Brackets hereafter may denote the limiting row average.
The norm is from $\langle FG\rangle$ after killing zero norm and completing.
Let $P_Z$ project onto the closed span of bounded arrays known from
$D,Z$ and one common record $A$ of entropy $o(m)$ given $D$;
$P_0$ omits $Z$. For bounded arrays this is ordinary conditional
expectation up to zero norm, using a suitable maximizing record: take
records approaching the supremum of the squared norm of the conditional
mean, merging finitely many by concatenation. Select a diagonal record
whose entropy ratio tends to zero and whose norm attains the supremum
in the limit. Indeed intersect the first $r$ limiting requirements and
the constraint that the index be at least $r$; using the largest
admissible $r$ at each index gives the diagonal. Any further small record
then adds zero squared norm by orthogonality of nested conditional means.
This proves the representation and orthogonality. In particular the
projections preserve bounds, and a bounded measurable factor pulls
outside. Joint limiting laws of finitely many bounded arrays can equivalently
be taken by weak limits on a compact box; thresholds may be chosen away
from atoms.

The convention is unchanged for records with $H(A|D,Z)=h'=o(m)$:
on nonempty batches send the rank $N$ in decreasing conditional-probability
order, elsewhere set $N=1$. Then $E\ln N\le h'$,
$r=\Pr(N>1)\le h'/\ln2$ and
$H(N|D)\le m h(r/m)+2h'+O(r)=o(m)$, by conditioning on $N>1$ and
comparing there with probabilities proportional to $j^{-2}$. The first
term uses $\Pr(m_D>0)\le m$ and that $x h(r/x)$ increases with $x$.
The rank together with $D,Z$ recovers the record on all rows.

For $|F_i|\le1$ sample rows independently at rate $\alpha$, mask $B_0$,
and report independent coins of means $(1+\lambda F_i)/2$ on sampled
rows, written collectively $N$. Then
$$
 \|(P_{Z,V}-P_Z)F\|^2
 =\lim_{\lambda\downarrow0}\lim_{\alpha\downarrow0}\lim
   \frac{2I(V;N|D,Z,B_0)}{\lambda^2\alpha m}.
 \tag{AR5.4}
$$
For the entropy without $V$ an upper bound is
$H(A|D)+\alpha E\sum_i h((1+\lambda E[F_i|D,Z,A])/2)$ with a
representing record $A$ and fresh coins. Conversely expand along the
rows; after averaging over the current selection indicator, independence
of fresh masks gives exactly $\alpha$ times the sum of the expected
entropies with means conditioned on $D,Z$ and the preceding mask and
coin history. Only **after** removing that indicator can we further
condition on the full mask and coins to lower-bound the sum. Their total
entropy is at most $m[h(\alpha)+\alpha\ln2]$. On any diagonal as
$\alpha\downarrow0$ they constitute a small record, and adding the
representing $A$ can only decrease the sum, with conditional means then
approaching the projection in row mean square. This proves the two-sided
limit, also with $V$. Subtract and expand
$h((1+x)/2)=\ln2-x^2/2+O(x^4)$ to obtain AR5.4.
In particular if $I(X;Y|D,Z)=o(m)$ and $F$ is in the $X,Z$ space,
$P_{Y,Z}F=P_ZF$: the numerator for a bounded representative is bounded
by twice this information plus twice its record entropy. Extend by closure.
Public randomness conditionally independent of old data given $D$ does not
alter old projections. These are statements of *limiting projection*
independence, not exact finite-word independence.


#### AR5b. Information subtraction, smoothing and sparse center sampling

Suppress $D$ temporarily. For a report $N$ put
$x_j=E[X_j|N,X_{<j}]$, $y_j=E[J_j|N,X_{<j}]$. Then
$$
 \begin{split}
 I(Y;N)&\le K_c+I(Y;N|X)+\sum_j E D(y_j\Vert\theta_j),\\
 \sum_j E D(x_j\Vert P)&=K_m+I(X;N).
 \end{split}\tag{AR5.5}
$$
Subtract $I(Y;X|N)\ge\sum_j I(J_j;X_j|N,X_{<j})$ from
$I(Y;X)+I(Y;N|X)$ and use
$I(Y;X)\le K_c+E\ln(Q_Y(X)/\pi(X))$.
The single-site likelihood ratio is the posterior-to-prior ratio;
expansion drops the nonpositive negative KL from the actual posterior to
the ideal one. The second line is the chain rule.
For a visible report $\sum E(y_j-\zeta_j(x_j))^2=o(m)$ by Jensen.
On compact interior tables, for each fixed $\xi>0$,
$$
 D(y\Vert\theta_j)
 \le (r+\xi)D(x\Vert P)+C_\xi(y-\zeta_j(x))^2,
 \qquad
 r=\sup_{j,x\ne P} D(\zeta_j(x)\Vert\theta_j)/D(x\Vert P).
$$
Expand at $\zeta_j(x)$: the linear coefficient is $O(|x-P|)$ and
the KL remainder quadratic from above. At the limiting symmetric table
$r=R$: the ratio of second derivatives is
$\zeta'^2x(1-x)/[\zeta(x)(1-\zeta(x))]$. Subtract
$\zeta'^2x(1-x)$ from the denominator and divide by $x(1-x)$; the
result is $w_0/x+w_1/(1-x)$ where $w_i=v_\theta b(1-b)/\pi_i^2$,
$\pi_1=a,\ \pi_0=1-a$, minimized at $x=a$. Integrate from the common
tangency point. The ratio of KLs extends continuously by second derivatives
there, so $r\le R+o(1)$ for the original tables. Consequently
$$
 I(Y;N|D)\le .592 I(X;N|D)+o(m)
 \tag{AR5.6}
$$
uniformly over visible reports. When the **joint** observed and hidden
word is within $o(m)$ KL of the ideal product of coordinate pairs, the
calibration property persists after any small record by the chain rule
and Pinsker. Applying AR5.5 to the sparse coins of AR5.4, including any
representing record as input at extra information cost at most its entropy,
gives
$$
 \|(P_J-P_0)F\|^2\le r_{\rm lim}\|(1-P_0)F\|^2
 \quad (F\text{ in the }X\text{ space}).
 \tag{AR5.7}
$$
Here $r_{\rm lim}$ is any limiting upper bound on $r$; take the problem
limit before the coin parameters and then let $\xi\downarrow0$.

Now independently refresh each $X_j$ with probability $\delta\in(0,1/4)$
from bias $P$, concealing the mask, giving $Z$. Set $g=P_Z f$.
Apply AR5.5 with $Z$ in the background to the **original** $f$, not an
arbitrary small-record augmentation. Both references extend by this
same kernel, and given $X$ neither posterior changes. The ideal bias
of $X_j$ becomes $p=(1-\delta)Z_j+\delta P$ and the center prior becomes
$\zeta_j(p)$. The ratio
$D(\zeta_j(x)\Vert\zeta_j(p))/D(x\Vert p)$ tends uniformly to zero as
$p\to0,1$: for small $p$ the numerator is $O((x-p)^2)$, the denominator
at least $(x-p)^2/(2\sqrt p)$ if $x\le\sqrt p$, and at least
$x(\ln(x/p)-1)$ otherwise; use complements near one. For each fixed
$\delta$ the constants in the expansion may depend on it. AR5.4 now gives
$$
 \|(P_{Y,Z}-P_Z)f\|^2\le r_\delta\|(1-P_Z)f\|^2,\qquad
 \|P_0((f-g)T)\|\le\sqrt{r_\delta},\qquad r_\delta\to0 .
 \tag{AR5.8}
$$

There is a fixed $p_\delta>0$ such that, for a publicly sampled
independent subset $S$ of rate at most $p_\delta$, $(Z,J_S)$ has
$o(m)$ KL to the corresponding ideal product. To see this, independently
report per site $X_j$ with probability $x$, $(X_j,J_j)$ with probability
$y$, otherwise nothing. Write $\Phi(x,y)$ for average KL to ideal given
the mask. Differentiating the finite sampling polynomial gives the sum
of the one-site conditional KLs of adding the respective report after
sampling the other sites. The conditional pair TV is at most a constant
times the sum of the visible bias error and the conditional mean absolute
channel error given also $Y$: solve first for the center bias using the
uniform gap $v_{1j}-v_{0j}>0$, then expand the four cells. Each ideal cell
is bounded below. The squared channel errors summed with weight $1-x-y$
are bounded by a constant times $K_c$: given $Y$ and the sampled sites,
use the conditional product KL on the remaining sites. Thus
$\partial_y\Phi\le C\partial_x\Phi+C K_c/(1-x-y)$.
For $x=(1-\delta)(1-p)$, $y=p$, $Cp<\delta/2$ (enlarge $C$ to at
least one), integrate along slope $dx/dy=-C$ from $y=0$, where
$\Phi\le K_m$. This gives $o(m)$. The sampled experiment reveals all
original bits not refreshed and all pairs at independently chosen
center sites; adding independent replacement bits and forgetting the
refresh mask proves the assertion.

#### AR5c. Orthogonal colors and the linear energy

Color the coordinates independently uniformly in $r$ colors after choosing
$g$, and make the colors public. For a color set $A$ let $P_A$ project
onto $Z$ on those colors. Because $Z$ has $o(m)$ marginal product KL,
$P_A P_B=P_{A\cap B}$ by AR5a applied conditionally on the overlap.
Consequently $g=\sum_A g_A$ orthogonally, where
$g_A=\sum_{B\subseteq A}(-1)^{|A|-|B|}P_Bg$ and
$P_B g_A=1_{\{A\subseteq B\}}g_A$ by inclusion-exclusion.

Here is the corresponding paired fact. If a collection of source and
destination groups is within $o(m)$ KL of a product of group pairs,
project one group at a time onto its mate, retaining the other current
groups. This equals projection onto the final collection: conditional
on the intermediate word the unused source groups and the yet-unseen
destinations belong to disjoint sets of pairs, with conditional
information at most the between-pairs KL. Apply AR5a at each step.
The label stays $A$; no group outside $A$ is needed and dropping any
group in $A$ kills the projection, by the same disjoint-pairs argument.
Each active replacement therefore contracts the squared norm by at
most its factor in AR5.7, taking the other groups as background (the
conditional joint cost is still $o(m)$ by the chain rule).

Fix $h_0$, take $r$ large with $2h_0/r\le p_\delta$.
For $1\le|A|\le h_0$, $P_Yg_A=P_{J_A}g_A$ since
$I(Z_A;Y|D,J_A)$ is bounded by the conditional product KL (colors
understood). The paired fact and sparse-center result give squared norm
at most $R^{|A|}\|g_A\|^2$. Indeed the ideal inverse posterior for
refreshed data is contracted toward its prior by $1-\delta$, so convexity
suffices. Projections for distinct such labels are orthogonal using the
same result on their union. Project all higher terms together first onto
$X$ then onto $Y$, using the conditional chain $Y-X-Z$ given $D$.
The full $(X,Z)$ joint product comparison costs $o(m)$; the refresh
kernel is reversible and its inverse contracts KL by at most $1-\delta$
by convexity. Thus the combined higher projection has squared norm at
most $(1-\delta)^{h_0+1}\|g\|^2$.

Let $q=P_0g=P_0f$, and $B(t)=\|P_{Z_{S_t}} g\|^2$ for an independently
sampled public subset of rate $t$. Symmetry gives
$$
 B(j/r)-B(0)=\sum_{\ell=1}^j
 \frac{\binom j\ell}{\binom r\ell}\sum_{|A|=\ell}\|g_A\|^2 .
$$
As $r\to\infty$ pass to a subsequence with all fixed-order energies
convergent to $b_\ell$. The ratio is at most $(j/r)^\ell$; squeezing
between adjacent grid points using nested masks proves
$B(t)-B(0)=\sum_{\ell\ge1}b_\ell t^\ell$ for $t<1$, hence unique
coefficients. Letting $r$ and then $h_0$ grow yields
$$
 \|P_Yg-q\|^2\le R^2\|g-q\|^2+R(1-R)b_1,\qquad b_1=B'(0+).
 \tag{AR5.9}
$$
There is no assumption of continuity at one. The same expansion gives
$\|(P_{Z_{S_t}}-P_0)F\|^2\le t\|(P_Z-P_0)F\|^2$ for any fixed bounded
$F$ by first projecting onto $Z$. All these statements also hold with
$g$ replaced by $\sqrt\psi\,g$ for a bounded common weight
$0\le\psi\le1$ in the $P_0$ space chosen before the fresh masks.


#### AR5d. Returning from the derivative to independent coordinates

Fix the refresh rate. In this subsection take the problem limit, then
$\alpha\downarrow0$, then $z\downarrow0$, using diagonals as needed.
Let $t$ be uniform on $[z,2z]$ with $0<z<1/8$. Reveal $Z_{S_t}$.
Independently choose $\lambda$ uniform on $[\alpha,2\alpha]$, and draw
independent $\mathrm{Poisson}(\lambda)$ counts for the rows, giving
conditionally independent coins of mean $1/4+g_i/2$ for each count of
row $i$. Here $g$ is a bounded representing array. Include in $D_t$
the old $D$, parameters, masks, counts, coins, revealed bits and any
preselected small record specifying $\psi$. Continuous parameters just
denote integration; after counts and masks are fixed the parameters
alone convey nothing about the old data. Countable Poisson records
have finite entropy and may equivalently be truncated at a sufficiently
large cutoff per finite experiment, making all normalized errors vanish
by tail convergence. Put
$$
 q'_i=E[g_i|D_t],\quad p_j=E[Z_j|D_t],\quad
 \Gamma_{ij}=\frac{\operatorname{Cov}(g_i,Z_j|D_t)}
                    {\sqrt{p_j(1-p_j)}} ,
$$
zeroing revealed and degenerate columns. For fixed $t,\lambda$ let
$V(t,\lambda)=\langle\psi(q')^2\rangle$. Sampling differentiation and
the variance increment on revealing a bit give
$$
 (1-t)\partial_t V=m^{-1}\sum_{i,j}E\psi_i\Gamma_{ij}^2 .
$$

At fixed $t$ the first two limits of the $\lambda$-average of $V$
equal $B_{\sqrt\psi g}(t)$. The upper bound follows since counts and
coins cost $O(\alpha\ln(e/\alpha)m)$ entropy (compare counts with a
geometric law of the same mean), hence are small on a diagonal.
For the lower bound take a small record $A'$ representing the projection
after the mask, prior to the new coins. Write $\mathcal B$ for the
conditioning data prior to counts and coins, $N_\lambda$ for counts and
coins, $B_i'$ for one extra fresh coin from row $i$. Then
$$
 \begin{split}
 \partial_\lambda I(A';N_\lambda|\mathcal B)
 &=\sum_i I(A';B_i'|\mathcal B,N_\lambda)\\
 &\ge\tfrac12 E\sum_i
  (E[g_i|\mathcal B,N_\lambda,A']-E[g_i|\mathcal B,N_\lambda])^2 .
 \end{split}
$$
Indeed, condition on the counts, independent of $A'$ given $\mathcal B$.
Differentiating their absolutely convergent series uses
$p_j'=p_{j-1}-p_j$ for the Poisson probabilities and adds one coin;
the increment is conditional information by the chain rule, and Pinsker
gives the inequality. Integrate from zero to $2\alpha$: the added
squared prediction gain divided by $\alpha m$ vanishes in the inner
limit. Adding both the coins and $A'$ is no worse than $A'$ alone.
This argument also realizes any bounded array's projection by pinning
only that array with fresh coins and including the conditioning data:
take a sufficiently slow diagonal and rescale the array into $[0,1]$.
Integrating in $t$ at endpoints $z,2z$ gives
$$
 \lim_{z\downarrow0}\lim_{\alpha\downarrow0}\lim
 m^{-1}\sum_{ij} E\psi_i\Gamma_{ij}^2=b_1(\sqrt\psi g).
 \tag{AR5.10}
$$
The relative change from the factor $1-t$ is at most $2z$. Also
$q'\to q$ in row mean square: the pinning argument recovers $P_0g$
with or without the mask, and the excess squared prediction norm is
bounded using an extension of the mask to rate $2z$ and AR5c.
The same extension gives
$\langle E[F-P_0 F|D_t]^2\rangle\to0$ for every fixed bounded $F$.

We next control a possible concentration of this derivative on a few
rows or highly dependent coordinates. Let $\Sigma_g,\Sigma_Z$ denote
the conditional covariance matrices, restricting $Z$ to unrevealed
coordinates, and $E_Z$ the off-diagonal part of $\Sigma_Z$. At fixed $z$,
$$
 E\sum_{\rm unrev}(p_j-P)^2+E\|E_Z\|_F^2
 \le O_z(\alpha m)+o_{\alpha,z}(m),\qquad
 \lim_{\alpha\downarrow0}\lim \alpha E\|\Sigma_g\|_F^2/m=0.
 \tag{AR5.11}
$$
Indeed the remaining-word KL costs at most the original marginal
cost plus preselected record entropy and $2\alpha m\ln2$; counts alone
are independent. For the second term on the left, given pins and record,
the KL of the randomly sampled coordinates to product is increasing
convex in $t$: its second derivative is the sum over ordered distinct
sites of the conditional information between them given the sample
off that pair. This follows by differentiating the mask polynomial
twice. Its value at one is $O(\alpha m)+o(m)$ on average, so the
average second derivative on $[z,2z]$ is $O_z(\alpha m)+o_z(m)$
by convexity. Pinsker bounds squared off-diagonal covariance by these
costs. For the last assertion, one new row-$i$ coin increases the squared
prediction norm for $g_l$ by at least the squared conditional covariance
of $g_i,g_l$ (the coin variance is at most $1/4$). Integrate in $\lambda$;
the bound for the last expression is the difference of unweighted $V$
at $2\alpha,\alpha$ averaged over $t$, which vanishes because the inner
limit of this average is bounded monotone in $\lambda$.

Small denominators require separate care. Take $\xi>0$ small and define
the convex function $\phi(x)=D(x\Vert\xi)$ for $x<\xi$, by reflection
near one and zero in between. It is at most $C\xi D(x\Vert P)$.
When $0<p_j<\xi/4$, one extra coin changes the posterior to at most
$3p_j$; along that interval $\phi''\ge1/(3p_j)$ and the posterior
increment has conditional variance at least
$\operatorname{Cov}(g_i,Z_j|D_t)^2$. Thus the expected $\phi$ increment
is at least a fixed multiple of $\Gamma_{ij}^2$. The same holds near
one and all other increments are nonnegative. Integrating the Poisson
derivative and using the remaining KL bound shows the extreme columns
cost $O(\xi m)$ squared norm in the first two limits.

Write $G_0$ for the unnormalized conditional cross covariance. Positivity
of joint covariance gives
$G_0=\Sigma_g^{1/2}C\Sigma_Z^{1/2}$, $\|C\|_{\rm op}\le1$ by Cauchy on
the two ranges, zero on kernels. For the spectral projection $\Pi$ of
$\Sigma_g$ above $N$ and a projection $P'$ onto bad columns
$|p_j-P|>\xi'$,
$$
 \begin{split}
 \|\Pi G_0\|_F^2&\le\|\Sigma_g\|_F^2/N+\|\Sigma_g\|_F\|E_Z\|_F,\\
 \|G_0P'\|_F^2&\le\|\Sigma_g\|_F(\sqrt{\operatorname{rank}P'}+\|E_Z\|_F).
 \end{split}
$$
Use trace Cauchy and the diagonal bound one. The expected rank is
$O_{\xi'}(\alpha m)+o(m)$. For the spectral projection $P''$ of
$\Sigma_Z$ above two, $\|P''\Sigma_Z\|_F\le2\|E_Z\|_F$ since the
diagonal has norm at most one; hence
$\|G_0P''\|_F^2\le2\|\Sigma_g\|_F\|E_Z\|_F$.
Replace $G_0$ by $(1-\Pi)G_0(1-P'')$, standardize only nonbad,
nonextreme columns and zero the rest. Choose $N\to\infty$ with
$\alpha N\to0$ and $E\|\Sigma_g\|_F^2/(mN)\to0$ by AR5.11.
Cauchy in expectation first at fixed $z,\xi,\xi'$, then letting the
cutoffs decrease sufficiently slowly, gives a matrix $L$ with
$$
 E\|\Gamma-L\|_F^2=o(m),\qquad
 \alpha\sup\|L\|_{\rm op}^2=o(1),\qquad
 p_j=P+o(1)\ \text{uniformly on retained columns}.
 \tag{AR5.12}
$$
Indeed the unstandardized retained operator norm is at most $\sqrt{2N}$,
and the discarded extreme standardized contribution was bounded before
taking cutoffs to zero.

For row length $\tau_i=\|L_{i:}\|_2>0$ put $h_{ij}=L_{ij}/\tau_i$.
On the true **reference product** of remaining bits form
$$
 S_i=\sum_j h_{ij}(Z_j-P)/\sqrt{P(1-P)},\qquad
 U_i^*=\max_{0\le F\le1,\ E_\pi F=q'_i} E_\pi FS_i.
$$
Set $U_i^*=0$ on zero rows. We claim
$$
 \langle(\tau^2-(U^*)^2)_+\rangle=o(1),\qquad
 (U_i^*)^2\le q'_i(1-q'_i).
 \tag{AR5.13}
$$
On any row family selected by $D_t$, the actual sum
$\sum E g_i\tau_i S_i$ equals $\sum E\tau_i^2+o(m)$: use
AR5.10–AR5.12 on covariances and bound the mean contribution by
$C\sqrt m\sup\|L\|_{\rm op}\sqrt{E\sum_{\rm unrev}(p_j-P)^2}=o(m)$.
Choose each ideal upper-tail threshold $r_i$, randomizing at equality,
so $q'_i r_i+E_\pi(\tau_i S_i-r_i)_+=\tau_i U_i^*$. On the actual law
the corresponding expression is an upper bound with its actual positive
part. The sum $\Psi$ of selected positive parts is convex with subgradient
norm at most $C\sqrt{m_D}\|L\|_{\rm op}$, since the subgradient is
$L^\top$ applied to entries in $[0,1]$ divided by the standard deviation.

For clarity, write $\operatorname{Ent}(G)=E G\ln G-EG\ln EG$.
Under product, $\operatorname{Ent}(G)\le\sum_j E\operatorname{Ent}_j(G)$
by expanding the KL of the density $G/EG$ and increasing the conditioning.
For $G=e^{u\Psi}$, $u>0$, use the upper bound
$E_j[G\ln(G/d)-G+d]$ on each summand with $d$ the smaller of the two
values of $G$. The inequality $x-1+e^{-x}\le x^2/2$ for $x\ge0$
bounds it by $u^2 E_j G(\Psi-\min_j\Psi)^2/2$.
Convexity bounds the decrease by the corresponding subgradient component
in absolute value. Integrating the derivative of $u^{-1}\ln E_\pi G$
gives $\ln E_\pi e^{u(\Psi-E_\pi\Psi)}\le C u^2 m_D\|L\|_{\rm op}^2$.
Tilting and optimizing $u$ therefore bound the excess of the actual
expectation by $C\sqrt{m_D D_{\rm rem}}\|L\|_{\rm op}$, with $D_{\rm rem}$
the conditional remaining-word KL. The average is $o(m)$ by AR5.11–12
and the KL estimate preceding them. Select rows with $\tau_i>U_i^*$
and use $\tau_i^2-(U_i^*)^2\le2\tau_i(\tau_i-U_i^*)$ there.
This proves AR5.13; its last inequality is Cauchy.


#### AR5e. A scalar test with a second split

We establish the following product estimate, also for limits of finite
products of biases $P\to a$. Write $t_q=q(1-q)$, $\ell=H-\theta$,
$F\in[0,1]$ of mean tending to $q$, and $W_1$ for the limiting sum of
squares of its coefficients against the independent standardized bits.
Then
$$
 v_\theta R\{R t_q+(1-R)W_1\}\le (U_0+\ell q)^2,
 \quad\text{strict unless }q=a .
 \tag{AR5.14}
$$
For $q\ge a$ this follows from $W_1\le t_q$: the strictly concave
$\sqrt{v_\theta R t_q}$ meets $U_0+\ell q$ at $a$ with derivative
strictly less than $\ell$.

For $q<a$ put $d=a-q$,
$$
 G_1=\frac{2\ell(U_0+\ell a)/(v_\theta R)-(1-2a)}{1-R},
 \qquad
 G_2=\frac{1+\ell^2/(v_\theta R)}{1-R}.
$$
Failure of strictness means
$W_1\ge T(q):=t_q-d(G_1-G_2d)$, by expansion at $a$.
A first bound is
$$
 W_1\le w(q):=t_q-q(a-q)(1-a)/a
           =q\{a+(1-2a)q/a\}.
$$
Indeed on the finite product couple two copies independently by coordinate
so that ones are never simultaneous. The one-coordinate nonconstant
eigenvalue is $-\omega=-P/(1-P)$. Products of standardized coordinates
over subsets form an orthonormal basis by independence and dimension,
with eigenvalues $(-\omega)^j$ at degree $j$. Nonnegativity of the
expected product of the two evaluations of $F$ implies
$0\le q^2-\omega W_1+\omega^2(t_q-W_1)$ with the finite parameters,
giving the bound in the limit. It forces $0<d<.028$ since
$G_2>(1-a)/a$ and
$(G_1-(1-a))/(G_2-(1-a)/a)<.028$.

In this range $x^2=T(q)/t_q>.82$ and
$[x^2(1-q)-q]/\sqrt{t_q}>1.61$ (finite rational tests described below).
Let $S$ be the standardized linear form along the vector of first-degree
coefficients of $F$, with unit coefficient vector $h$, and replace $x$
by $\sqrt{W_1/t_q}$, which only increases the last expression.
Use limiting moments $m_j=E_\pi S^j$ along any convergent subsequence.
With $\kappa=(1-2a)/\sqrt s$, $2<\kappa^2<1.735^2$,
$$
 m_3=\kappa\lim\sum h_j^3,\quad
 m_4=3+(\kappa^2-2)\lim\sum h_j^4\le1+\kappa^2
$$
by independence. By $E_\pi FS^2\ge(E_\pi FS)^2/E_\pi F$ and
Cauchy on the residuals of $F,S^2$ after projection on $1,S$,
$$
 1.61<\frac{x^2(1-q)-q}{\sqrt{t_q}}
 \le xm_3+\sqrt{(1-x^2)(m_4-1-m_3^2)} .
$$
If the largest positive $h_j$ had limiting upper bound $.65$, the
right side would be at most
$\kappa[.65\sqrt{.82}+\sqrt{.18(1-.65^2)}]<1.59$ by the scalar product
of two unit vectors (also when $m_3$ is negative). Thus a largest
positive coordinate gives a limiting slope
$\sqrt{W_1}h_j/\sqrt s>1/2$. All limiting statements here can be made
after further subsequences without changing $q,W_1$.

Split on this coordinate $V$. Write $p=E[F|V=0]$ and
$r=E[1-F|V=1]$ in the limit. Then $p+r<1/2$,
$d=ar-(1-a)p$, and
$$
 \begin{split}
 W_1&\le s(1-p-r)^2+
       [(1-a)\sqrt{w(p)}+a\sqrt{w(r)}]^2,\\
 t_q-W_1&\ge s(p+r)(1-p-r).
 \end{split}\tag{AR5.15}
$$
The first bound uses the triangle inequality on the remaining coefficients
of the two restricted functions and the preceding coupling bound, which
also holds (though vacuously weaker) above $a$. For the second, make
$F$ binary using one extra independent uniform seed shared between its
two restrictions $F_1,F_0$; no original coefficient changes. The variance
left after projecting on all functions of the other bits and seed, and
the linear $V$ term, is
$s\operatorname{Var}(F_1-F_0)$. Since $F_1-F_0$ is integer with mean
$1-p-r$, this is at least $s(p+r)(1-p-r)$.

Set $y=p/d,\ u'=(1+(1-a)y)/a$, so $r=du'$,
$p+r=d(1+y)/a$. Write $G'=G_1-G_2d$. The second bound requires
$$
 (1-a)(1+y)(1-d(1+y)/a)\le G'.
$$
The left side increases up to $p+r=1/2$ and at $y=.1$ exceeds $G'$
for both endpoints $d=0,.028$ and hence throughout. Thus $y<.1$.
Put $\lambda_0=(1-2a)/a$,
$P_1=y(a+\lambda_0dy),\ P_2=u'(a+\lambda_0du')$ and
$$
 D_*=2(1-a)(1+y)-(1-2a)-d
      -(1-a)d(1+y)^2/a-G'-(1-a)^2P_1-a^2P_2 .
$$
For $0\le d\le.028,\ 0\le y\le.1$ the following strict disjunction holds:
$$
 (1-a)(1+y)(1-d(1+y)/a)>G'
 \quad\text{or}\quad
 D_*>0\ \text{ and }\ D_*^2>4s^2P_1P_2 .
 \tag{AR5.16}
$$
The second alternative makes the first upper bound in AR5.15 strictly
less than $T(q)$ after division of their difference by $d$. This proves
AR5.14.

Here is the finite interval proof specification for the numerical
inequalities in this step. Enclose $d$ of the entropy roots (not the
local displacement) and then $b$ by monotone bisection with logarithms
on $[1,2]$ bounded by
$2\sum_{j=0}^{N-1} z^{2j+1}/(2j+1)$ plus a remainder between zero
and $2z^{2N+1}/[(2N+1)(1-z^2)]$, $z=(x-1)/(x+1)$, using powers of
two to rescale. Apply ordinary rational interval operations. For the
moment tests partition $[0,.028]$ into short closed subintervals,
checking $x^2>.82$ and positivity before squaring the $1.61$ bound.
For AR5.16 start with its closed rectangle, accept a box only when one
strict alternative holds by interval endpoints; otherwise bisect it,
alternating coordinates. The executable proof in
`repro/check_archive.py` uses 280 intervals for the moment tests and
171 plus 253 terminal rectangles for the respective alternatives, with
a failure guard on recursion depth. Thus no conclusion here comes from interpolating
a grid of point evaluations.

**AR5e+ (quantitative limiting gap; alternative finite proof).**
In fact the difference of the right and left sides of AR5.14 is at
least $\lambda_*|q-a|$ with $\lambda_*=1/200000$. Here are small
reproducible arithmetic instructions requiring no rectangle recursion.
Enclose $a-b,b$ respectively in
$[.11002786443,.11002786445]$ and $[.06237927332,.06237927336]$
by the log bounds above, testing the second root at the unfavorable
endpoints of the first interval. For $q\ge a$ the lower quadratic
using $W_1\le t_q$ has value zero at $a$ by $U_0+\ell a=c v_\theta$,
positive second derivative and derivative
$2\ell c v_\theta-v_\theta R(1-2a)>\lambda_*$ at $a$.

For $q<a$ replace $G_1$ throughout AR5e by
$G_1+\lambda_*/[v_\theta R(1-R)]$. Failure still forces $W_1\ge T(q)$
with this modified threshold and the coupling still gives $d<.028$.
For the four polynomials in $d$, with $E=T(q)-q^2$,
$$
 T(q)-.82t_q,\quad T(q)-s/(4\cdot.65^2),\quad
 E,\quad E^2-1.61^2 q^2 t_q ,
$$
all 14 coefficients in the Bernstein bases of degrees $2,2,2,4$
on $[0,.028]$ exceed $1/5000$. For explicit verification, for
$\sum_{j=0}^n c_jd^j$ test
$\sum_{j=0}^i c_j .028^j\binom ij/\binom nj$ for $0\le i\le n$
using the two root boxes. These coefficients are sufficient since
expanding monomials by the binomial rule gives the stated basis
$\binom ni z^i(1-z)^{n-i}$, $z=d/.028$, nonnegative and summing to one.
This proves both moment thresholds and the positive slope condition.
The argument through AR5.15 therefore still applies.

Put $E_2=(1-a)(1+y)(1-d(1+y)/a)-G'$ with the modified $G'$.
The endpoint test at $y=.1$ still gives $E_2>0$; hence $y<.1$.
Now on the entire remaining rectangle
$$
 D_*+\tfrac75 E_2-s(68P_1+P_2/68)>1/5000 .
$$
Indeed the left side is affine in $d$ for fixed $y$ and concave
quadratic in $y$ for fixed $d$ by its coefficients. Substituting the
four corners using the same root intervals suffices. But AR5.15
requires $E_2\le0$ and $D_*\le2s\sqrt{P_1P_2}$, impossible by
AM–GM. All finite substitutions here are reproduced independently
in `repro/check_audit_arcore.py`. This also proves the unstrengthened
scalar estimate without the mesh. It does **not** give an effective
finite modulus for the earlier small-record limits.


#### AR5f. Completion of AR5 and recovery of the column names

For any support point $(q_0,r_0)$ of the limiting joint row law of
$q=P_0 f,\ r=P_0(Tf)$, localize by $\psi$ the indicator of a small
positive-mass neighborhood with null boundary. By AR5.2, $P_0 T=\theta$.
Apply AR5.8–9 with that weight and Cauchy against $T-\theta$.
Take the limits of AR5d first, then $\delta\downarrow0$, then shrink
the neighborhood. Any subsequential limit $W$ of
$b_1(\sqrt\psi\,g)/\langle\psi\rangle$ satisfies
$$
 (r_0-\theta q_0)^2
 \le v_\theta R\{R t_{q_0}+(1-R)W\}.
$$
AR5.10, AR5.13 and $q'\to q$ bound $W$ by the largest limiting
first-level energy at mean $q_0$ on ideal products: $U_i^*$ is an
inner product against a unit linear form, hence its square is at most
that energy. More explicitly, outside arbitrarily small mean windows
the weight vanishes in the successive limits and $(U_i^*)^2\le1/4$;
if a larger average were possible, selecting one violating row per
shrinking window would contradict the product estimate on a subsequence.
By AR5.14, $r_0\le U_0+H q_0$ with equality possible only at $q_0=a$.
In fact $U_0+H q_0-r_0\ge\lambda_*|q_0-a|$ by AR5e+, since the sum of
$U_0+\ell q_0$ and $|r_0-\theta q_0|$ is at most $2(U_0+\ell)<1$.
This proves AR5.3.

If $G\to0$, then $q=a,r=M\theta$ in the limiting row law. With $\psi=1$
the preceding inequalities force $b_1\to s$ as $\delta\downarrow0$ and
$\langle|f-g|\rangle\le\langle f+g-2fg\rangle =2\langle g-g^2\rangle\to0$. Hence
$\tau_i^2,(U_i^*)^2\to s$ in row $L^1$ by AR5.10, AR5.13.
Use a visible version of $g$ obtained by pinning $f$ as in AR5d, with
$Z$ given, prior to the second pinning experiment. No hidden record is
needed for weight one. For all but a vanishing fraction of rows, choose
the largest positive coefficient of the form $S_i$ of AR5d (abstain on
failures). It tends to one in row probability: in the preceding moment
argument take $F$ attaining $U_i^*$, $q\to a$, $x=U_i^*/\sqrt{t_{q'_i}} \to1$. The left side then tends to $\kappa$, and $m_3$ is at most
$\kappa$ times the limiting largest positive coefficient. This also
works for a form not exactly along the coefficient vector of $F$,
since the projection calculation uses only $E_\pi FS_i$.
AR5.12 now gives covariance with the chosen column tending to $s$ in
row mean (normalized row errors are bounded by the Frobenius error).
The two means tend to $a$, so
$\langle|f-Z_l|\rangle\to0$ on specified rows, since $Z_l$ is binary.

High column reuse can first be truncated at a fixed large $C$, and its
discarded fraction tends to zero in the successive limits. Indeed if
a positive fraction remained on columns of multiplicity tending to
infinity, reveal their values in addition to $D_t$. Given $D_t$ this
costs at most $m\ln2/C$. At fixed $\delta$ first take $C\to\infty$
on a diagonal with $z,\alpha\downarrow0$. The extra records, including
the pins, are then small; the rank argument of AR5a also applies after
the revealed sample. Extend that sample to any fixed rate $z_0>0$.
By AR5c the added squared prediction norm over $P_0$ is at most
$O(z_0)$ for each of $T,f,Tf$, and $z_0$ can tend to zero. Thus the
conditional means still tend to $\theta,a,M\theta$ respectively.
On those rows $f$ is close to the now known $Z_l$, contradicting
$M\theta>\theta a$ on taking $\delta\downarrow0$.
On any fixed multiplicity truncation, given $Y$ and $D_t$ the remaining
$Z$ bits have conditional product KL $o(m)$ in the successive small-pin
limits: refresh the old reference, reveal the mask sample first and
charge the pins. The selected columns were not revealed. Their conditional
means can therefore be replaced by $b+cJ_l+O(\delta)+o(1)$ with
vanishing average error via the bounded multiplicity rule. Their ordinary
means tend to $a$, so the selected center means tend to $\theta$ per
retained row on average. Also $E TZ_l$ there has row average tending
to $M\theta$ because $Tf$ has that common projection. Using the same
conditional comparison with $T$ present gives mean $TJ_l\to\theta$,
hence negligible mark mismatch. All statements with a fixed truncation
take the row-law limit first; send the cap to infinity before the last
refresh limit.

It remains to transmit column names cheaply; a small error rate alone
would not pay for long addresses. At the same $t,\lambda$, using the
same $Z$ and pins, generate two disjoint masks by independent three-way
choices at each site with probabilities $t,t,1-2t$. Each resulting name
list $l,l'$ uses only its own revealed values, mask and common pins.
Given public data (background, both masks and parameters, **not** the
refresh randomness), $I(l;l'|\mathrm{public})=o(m)$: the disjoint
subwords cost at most the marginal KL, and pins add $o(m)$.
A selected column falls in the other mask with probability at most
$t/(1-t)$. Off the union, given both subwords and pins the remaining
word still has $o(m)$ product KL. At fixed cap, two different chosen
columns disagree with probability $2s+o(1)$ in row aggregate by
two-site projections of bounded multiplicity. Both values fit $f$;
thus $E d_H(l,l')=o(m)$ including abstentions in the successive limits.
Likewise, on the original selected list one may replace $Z_l$ by $X_l$
at average cost at most $\delta+o(1)$: condition only on its own sample
and pins and use the remaining product comparison for pairs $(X_j,Z_j)$
before removing the cap.

Use independent fair binary colors for each row and possible name,
including abstention, as an additional public table. The color string
$A_l$ has conditional entropy $o(m)$: information with $l'$ is $o(m)$
and the remaining entropy is at most $m h(E d_H(l,l')/m)$ by the
binary error indicators and concavity. Independently redraw a list
$\tilde l$ from its posterior given the colors, public data and string.
The expected number of changes times $\ln2$ is at most the entropy of
the string. Indeed compare the two lists and table with the reference
making them all independent given the old public data and retaining
their marginal laws. Each list is separately independent of the table
and the joint KL is the conditional list information, at most the
string entropy. Given the two lists the reference probability of equal
strings is $2^{-d_H(l,\tilde l)}$, while equality is certain in truth.
Apply the KL chain rule. Thus the redrawn list changes only $o(m)$
entries. Fix all independent generator tapes, masks and public tables
by averaging the sum of conditional string entropy and the two
nonnegative mismatch costs including abstentions. Conditioning on the
tapes can only decrease average string entropy. This supplies a
deterministic visible record and decoder with total cost $o(m)$.
Its high-multiplicity tail still vanishes: otherwise reveal the record
and the center bits of columns of diverging multiplicity, using $o(m)$
entropy, contrary to AR5.2 on the well-fitted rows. All diagonal
choices can be made for successive error tolerances; failure along any
subsequence would contradict the corresponding ultralimit. This
finishes the stability proof.


### AR6. Two-sided near-optimality on a short target batch

AR5.2 is a substantive constraint. We next derive it from *two*
conditional product comparisons without assuming the observed word has
bounded length per target.

#### AR6a. A three-state decomposition

In this subsection $U$ has length $m_D$ and $V$ arbitrary finite length,
$I=I(D,V)$ and $J=J(D,U)$ have the respective lengths. Suppose the
conditional KLs to independent flips of these centers sum to
$\sigma=k_U+k_V=o(m)$, with rate $b$ for $U$ and rates
$b_j(D)\in[.05,.08]$ for $V$. Then there is
$C=C(D,U)\in\{0,1,*\}^{m_D}$ with
$$
 H(C|D,I)=o(m),\qquad E\#\{i:C_i\ne *,\,I_i\ne C_i\}=o(m).
 \tag{AR6.1}
$$
Given $D,C$, each of $I_*,U_*$ separately has $o(m)$ average KL to
the fair product on positions $C_i=*$. Given also $V$, $U$ still has
$o(m)$ KL to the same flips of $I$.

**Compress the long centers for analysis.** Suppress conditioning on $D$.
Choose $L\to\infty$ slowly so $L\sigma=o(m)$ and let $T$ be $J$ with
independent flips of probability $\alpha=e^{-L}$. We claim
$$
 I(U;V|T)=o(m),\qquad I(U;T)\le H(I)+o(m).
 \tag{AR6.2}
$$
At a fixed state of $F_j=(T_{<j},V_{>j})$, write $r=\Pr(J_j=1|F_j)$,
$S=\min(r,1-r)$ and
$$
 \begin{array}{ll}
 P_j=I(U;T_j|F_j),& Q_j=I(I;V_j|F_j),\\
 E_j=I(I;T_j|F_j,V_j),& R_j=I(U;V_j|F_j,T_j),\\
 k_j=E[D(P_{V_j|F_j,U}\Vert\mathrm{Ber}(b_j+(1-2b_j)J_j))|F_j]
             +I(V_j;U|F_j,I).&
 \end{array}
$$
Summation of these quantities includes state expectation. Then
$$
 \sum P_j\le m\ln2,\quad \sum Q_j\le m\ln2+k_U,\quad
 \sum k_j\le\sigma,\quad
 I(U;V|T)\le\sum R_j,\quad\sum E_j\le\sum R_j .
$$
In the first bound drop $V_{>j}$ since $T$ is independent of $V$ given
$U$. In the second augment $I$ by $U$: the $U$ part sums to at most
$I(U;V)$ by dropping $T_{<j}$ and the other part to $H(I|U)$, together
$H(I)+I(U;V|I)\le H(I)+k_U$. The conditional product depends on $V$
only through $I$, giving the last inequality. Similarly the $k_j$ KLs
sum to $k_V$ and their other terms to at most $I(U;V|I)$.
The fourth bound drops $T_{>j}$. For the fifth replace $I$ by $V_{<j}$
in $E_j$ for an upper bound and use
$$
 \sum I(T_j;V_{<j}|F_j,V_j)=\sum I(V_j;T_{>j}|F_j,T_j).
$$
Expand the entropies: $\sum[H(T_j|F_j)-H(V_j|F_j)]=H(T)-H(V)$
by successive replacements and $H(T|V)-H(V|T)$ cancels it. Add $U$
on the right to finish.

Using the comparison mean $b_j+(1-2b_j)E[J_j|F_j,T_j]$, the quadratic
KL upper bound and Pinsker give
$R_j\le48[k_j+\min(S,\alpha)]$: insert the original reference mean,
square with factor two and predict $J_j$ by the better of its mode
and $T_j$. Similarly $I(V_j;T_j|F_j)\le48(k_j+S)$.
But $P_j=h(\alpha+(1-2\alpha)S)-h(\alpha)$ increases concavely from
zero, with value at $S=\alpha$ at least $\alpha L/4$ for large $L$
by the entropy derivative. Hence $\min(S,\alpha)\le4P_j/L$ and
$\sum R_j,\sum E_j=o(m)$. For the second claim of AR6.2 it suffices
that $\sum(P_j-Q_j)\le o(m)$: the telescoping identity for $I(U;T) -I(U;V)$ replaces $P_j$ by subtracting $I(U;V_j|F_j)$, and
$Q_j-I(U;V_j|F_j)\le I(I;V_j|F_j,U)$ whose sum is $H(I|U)$.

For $S\le 2^{-16384}$ we show $P_j-Q_j\le256(E_j+Lk_j)$.
Assume $0<S$ and $\alpha\le2^{-16384}$, complementing $J_j,V_j,T_j$
if necessary so $r=S$. Put $d=\ln(1/(S+\alpha))>8191$,
$\rho=\sqrt{S+\alpha}$. Concavity gives $P_j\le LS$; integrating
$h'(x)\le\ln(1/x)$ from $\alpha$ to $\alpha+S$ also gives $P_j\le2dS$.
If $k_j\ge S/256$ we are done. Otherwise write
$p=E[J_j|F_j,I]$, $x=E[V_j|F_j,I]$. Conditional on $F_j$, the
covariance of $J_j,V_j$ differs from $(1-2b_j)S(1-S)$ by at most
$\sqrt{Sk_j/2}$ by Cauchy and the KL term. The expected absolute
covariance after conditioning also on $I$ is at most the same, using
the information term of $k_j$. Thus $\operatorname{Cov}(p,x|F_j)\ge S/4$.
If $E[p1_{\{p\ge\rho\}}|F_j]\le S/8$ then
$S/8\le\sqrt{\rho S\operatorname{Var}(x|F_j)}$ and
$Q_j\ge S/(32\rho)\ge2dS$. Otherwise, with
$\widehat p=\alpha+(1-2\alpha)p$ and similarly $\widehat S$, on
$p\ge\rho$ we have $\widehat p/\widehat S\ge1/(2\rho)$ and
$D(\widehat p\Vert\widehat S)\ge\widehat p[\ln(\widehat p/\widehat S)-1] \ge pd/8$. Thus $Sd/64\le I(I;T_j|F_j)\le E_j+49S$,
so $E_j\ge Sd/128$. This proves the rare bound, including $S=0$
trivially.

On the remaining states the total mass is $O(m)$ since
$P_j\ge2S(\ln2-h(\alpha))$. There
$\sum I(I;J_j|F_j,V_j)\le\sum E_j+O(m)h(\alpha)=o(m)$.
For the ideal bias $r$ followed by a $b_j$ flip let $\eta_r(V_j)$
be the inverse posterior. Swapping the KL chain order and using the last
information estimate, $E[J_j|F_j,V_j,I]$ has total KL $o(m)$ to
$\eta_r(V_j)$; its total KL to $p$ is at most $\sum k_j$.
The two ideal posterior values differ by
$(1-2b_j)r(1-r)/[q(1-q)]$ with $q=b_j+(1-2b_j)r$, uniformly bounded
below here. Conditional variance given $F_j,I$ and Pinsker imply
$\sum E x(1-x)=o(m)$, hence $\sum E h(x)=o(m)$.
Finally $P_j\le h(r)\le h(q)$ and $E[V_j|F_j]$ is within total squared
error $\sigma/2$ of $q$. Uniform continuity on total mass $O(m)$ gives
$\sum(P_j-Q_j)\le o(m)$ on these states. This proves AR6.2.

**Mixed order on the short word.** Take any $D$-specified order. Set
$$
 F_i=(I_{<i},U_{>i}),\quad r=E[I_i|F_i],\quad u=E[U_i|F_i],
 \quad\bar x=E[U_i|F_i,T],\quad x=E[U_i|U_{>i},T],\quad q_r=b+cr .
$$
The following estimates use only that $T$ is generated from $U$
with independent coins, and will also be used in AR9:
$$
 \begin{split}
 \sum E D(P_{U_i|F_i,I_i}\Vert\mathrm{Ber}(b+cI_i))&\le k_U,\qquad
 \sum I(I_i;T|F_i,U_i)\le k_U,\\
 \sum I(I_i;U|F_i,T)&\le I(I;U|T),\qquad
 \sum E D(\bar x\Vert x)\le I(I;U|T).
 \end{split}\tag{AR6.3}
$$
For the first give all of $V$ then expand backwards. For the second,
$\sum H(I_i|F_i,U_i)=H(I)-H(U)+\sum H(U_i|F_i,I_i) \le H(I|U)+k_U$ by telescoping and comparison to the same flip
cross-entropy. After adding $T$ the sum is at least $H(I|U,T)=H(I|U)$.
For the last two move $U_{>i}$ onto the right of the information in the
first case, and expand $U$ backwards retaining only $I_{<i}$ in the second.

The second bound genuinely charges the full flip cost. A tempting stronger
bound by $I(U;V|I)$ is false: take two-bit words uniform on the pairs with
$(|U|+2|V|+U_1V_2)\bmod4\ne3$, $I=(V_1\oplus V_2,V_2)$,
$T=(U_2,U_1U_2)$. Here $I$ determines $V$, yet the sum
$\sum I(I_i;T|F_i,U_i)$ exceeds $.04$ nats in either order, by enumerating
the permitted pairs in the finite certificate. This stronger shortcut is
not used.

By AR6.2, $I(I;U|T)=o(m)$. Write
$Z_i=E[I_i|U,I_{<i}]$, $\eta_r(1)=Mr/q_r$, $\eta_r(0)=br/(1-q_r)$.
Interchange the first KL order in AR6.3, add $T$ at the second cost,
then add the rest of $U$ or remove $U_i$ using the third. Pinsker gives
$$
 \sum E[(u-q_r)^2+(Z_i-\eta_r(U_i))^2+
        (E[I_i|F_i,T]-\eta_r(U_i))^2]=o(m).
$$
Taking conditional variances shows
$\sum E r^2(1-r)^2\bar x(1-\bar x)=o(m)$.
Also the mixed-order entropy telescope yields
$$
 \sum E[h(u)-h(r)-h(\bar x)]
 =I(U;T)-H(I)+\sum I(U_i;I_{<i}|T,U_{>i})\le o(m).
$$
Take any row-law weak limit. Then $u=q_r$. For $0<r<1$ we have
$\bar x\in\{0,1\}$, so the integrand is nonnegative and zero only
at $r=1/2$. At $r=0,1$, $E[\bar x|r,u]=u$ (pass the identity with
continuous test functions), and strict concavity gives nonnegative
conditional average, zero only if $\bar x=u$. Thus all these equalities
hold. Also $E[U_i|\bar x,r,u]=\bar x$, so $\bar x=U_i$ at interior
$r$. By AR6.3, $x-\bar x$ has vanishing mean square.

Take the nearest of $0,1,1/2$ to $r$ as the state $0,1,*$ and,
independently, the nearest of $b,1-b,\{0,1\}$ to $x$ as a second
estimate. They agree except on $o(m)$ rows in expectation. Mapping the
second estimate to $0,1,b+cU_i$ respectively approximates $Z_i$ in
total squared error $o(m)$. It uses only $U,T$, and
$E[Z_i|U,T]=E[I_i|U]$. Therefore taking $C_i$ to be the nearest
state by comparing $E[I_i|U]$ to those same three values makes it
deterministic from $D,U$ and preserves agreement (the alternatives are
separated). In particular the fixed-center errors are $o(m)$.
The conclusion holds uniformly over orders by choosing worst orders
if not. Since the first state uses $I,U_{>i}$,
$\sum H(C_i|D,I,U_{>i})=o(m)$ by reporting mistakes and then one of
two alternatives.

Choose a uniform random order. Each suffix size is uniform from zero
to $m_D-1$ with a uniform subset at that size. Reveal a random subset
of $\lfloor\gamma m_D\rfloor$ short bits, $0<\gamma<1$. After removing
$i$ at least $\lfloor\gamma m_D\rfloor-1$ bits remain, so the expected
conditional entropy per site is at most the average over the shortest
$\max(1,\lfloor\gamma m_D\rfloor)$ suffix sizes by monotonicity.
This costs a factor at most $2/\gamma$ against the full order average.
Empty batches do not contribute. The independent mask itself conveys
no information, hence $H(C|D,I)\le\gamma m\ln2+o_\gamma(m)$; take
$\gamma\downarrow0$.

Giving $C$ increases $k_U$ by at most $H(C|D,I)=o(m)$. Put
$L_1=\sum I(I_i;C|F_i)$ and $L_2=\sum I(U_i;C|F_i)$.
Then $L_1-L_2=I(I;C)-I(U;C)=o(m)$. Replacing $U_i$ in $L_2$ by
an independent $b$ flip of $I_i$ changes the sum by $o(m)$ by the
before/after conditional KLs and binary entropy continuity. This kernel
retains with probability $c$ and otherwise draws a fair bit, so
$L_2\le cL_1+o(m)$. Both are $o(m)$. Now
$$
 \begin{split}
 H(I|D,C)&\ge\sum H(I_i|D,F_i,C)=E|*|\ln2+o(m),\\
 H(U|D,C)&\ge\sum H(U_i|D,F_i,C)
 =E|*|\ln2+(m-E|*|)h(b)+o(m).
 \end{split}
$$
These evaluations use the three limiting $r$ values and $u=q_r$.
Fixed positions of $I$ have entropy $o(m)$; fixed positions of $U$
have entropy at most $(m-E|*|)h(b)+o(m)$ by comparison with flips of
the fixed states, since $C_i$ agrees with the first state and $u$
approximates $q_r$. The two fair-product KL assertions follow, proving
AR6.1.


#### AR6b. Converting the marks to decision error

Suppose over background $D$ a target batch $U$ has $o(m)$ marginal
KL to independent $a$ bits, and there are a full center $I$ and states
$C$ as in AR6.1 (fixed accuracy and both active fair-product properties).
Suppose $U$ given $D,C,I$ and the observed word $X$ has $o(m)$ KL
to independent $b$ flips of $I$. Define
$T_i=1_{\{C_i=1\}}+1_{\{C_i=*\}} U_i$. If these marks are functions
of $D,Y$ in AR5, they satisfy AR5.2. Indeed any small record increases
all these costs by $o(m)$; the marginal and flip comparisons imply
$E[I_i|D,L]\to\theta$ in row mean square by Pinsker and Jensen.
After also giving $C$, active $U_i,I_i$ both have conditional means
near $1/2$ in that sense and the inactive marks agree with $I_i$ except
for negligible mass. Thus the mark means have the same limit. For any
visible $f_i\in[0,1]$ the error identity is
$$
 \langle|U-f|\rangle-e_*=
 \frac{2c}{M}\left[G+b\left\langle
   1_{\{C_i=1\}} f_i+1_{\{C_i=*\}}(1-I_i)f_i\right\rangle\right]+o(1).
 \tag{AR6.4}
$$
Replace conditional target means by $b+cI_i$ and use
$\langle Tf\rangle-M\langle If\rangle$ equal to the displayed $b$ term
up to $o(1)$. With AR5.1 this gives the lower bound $e_*-o(1)$;
equality implies the column recovery of AR5.

#### AR6c. Eliminating small records at selected rows

Here is the setup for moving the reader's input to a perturbed endpoint.
Both directions are used, the forward target being $U$, survivor $V$.
Given $W,U,V$, draw $Z$ near $V$ and $Z'$ near $U$ independently,
possibly with auxiliary centers $J^+,I^+$ on their own sides.
Let $D_*>0$ be a cost scale, possibly tending to zero. Assume:

1. Each endpoint kernel has average KL $o(D_*)$ to a product refresh
   of its own survivor with bias $P$ and deterministic strength $o(1)$.
   Consequently $I(U;Z|W,V)+I(V;Z'|W,U)=o(D_*)$.
2. The AR5.1 costs are $o(D_*)$ for $Z$ with background $W$, hidden
   $Y_0=(U,J^+,Z')$, centers $J^+$ and some allowed ideal table; and
   symmetrically for $Z'$. Each $J^+_j$ differs from $J_j$ with
   probability uniformly $o(1)$ given $W,U,V,Z$, and similarly in reverse.
3. The clipped costs of AR4.2 are $o(D_*)$.

By AR5.6, using only its cost argument (no row marks required),
$I(Y_0;H_V|W)\le .592 I(Z;H_V|W)+o(D_*)$ uniformly over visible
reports. Maximize $I(Y_0;H_V|W)-.594 I(Z;H_V|W)$, and take the
symmetric maximizing $H_U$ from $Z'$ by independent coins. The maximum
exists: for each $W$ take the convex hull of posterior $Z$ vectors
together with their continuous entropy-difference coordinate and fix
the mean vector; affine dependence removes all but dimension plus one
terms, giving compactness. The constant report is feasible, so the
two report informations are $o(D_*)$. Their joint information given
$W$ with all pre-report data is at most their sum by conditional
independence of their coins. Denote both by $\mathcal H$ collectively.

Given any positive-mass $D_0=(W,H_V)$, any further randomized visible
report $N$ satisfies $I(Y_0;N)\le .594 I(Z;N)$ in that state by
optimality under refinement. For any centered visible $d(Z)$ use a coin
of mean $(1+xd)/2$ and take $x\to0$ to obtain
$\operatorname{Var}(E[d|Y_0])\le .594 E d^2$. Thus for a visible
label $l$ and any guess $\hat l$ from $Y_0$ and independent coins,
$$
 1-\max_h\Pr(l=h|D_0)
 \le 2\Pr(l\ne\hat l|D_0)/(1-.594).
 \tag{AR6.5}
$$
Apply the variance inequality to all one-hot coordinates; the squared
error of a one-hot guess is twice the mismatch indicator.
Also, for any fixed $\xi>0$, for a visible event $E$ with sufficiently
small conditional probability and a hidden event $F$ measurable from
$Y_0$ plus independent coins,
$$
 \Pr(E,F|D_0)\le .596\Pr(E|D_0)+\xi\Pr(F|D_0).
 \tag{AR6.6}
$$
Mark $E$ by a fresh rare coin of probability $x$ on $E$ and zero
elsewhere. The information inequality divided by $x\Pr(E)$ as $x\to0$
gives $D(P_{Y_0|E}\Vert P_{Y_0})\le .594\ln(1/\Pr(E))$ (the unmarked
posterior costs $O(x^2)$ in each finite state). If
$\Pr(F)<\Pr(E)/\xi$, project to $F$ to lower bound the divergence by
$\Pr(F|E)\ln(\xi/\Pr(E))-\ln2$; otherwise the claim is immediate.

Suppose also that, given $W,\mathcal H,U$, the long word $V$ has
$o(D_*)$ KL against flips of $J$ at rates
$\alpha_{U_{\pi(j)}}$, for a bijection $\pi$ fixed by $W,\mathcal H$.
Select any target set $S$ by $D_0$ with $m=E|S|=O(D_*)$.
For any deterministic binary $f_i(D_0,Z)$,
$$
 E\sum_{i\in S}[e_*-\Pr(f_i\ne U_i|D_0)]_+=o(D_*).
 \tag{AR6.7}
$$
If total mean errors equal $m e_*+o(D_*)$, then also
$$
 E\sum_{i\in S}\min_j\Pr(f_i\ne Z_j|D_0)=o(D_*).
 \tag{AR6.8}
$$
To prove this it suffices to consider $m\asymp D_*$ and average errors;
one can reselect the positive-gain rows if the positive part is not
negligible. For AR6a take the larger background
$D_1=(D_0,H_U,U_{S^c})$, short word $U_S$, long word $V$.
Give $V$ and the omitted bits first in the short-word clipped KL,
then change the $|S|$ remaining rates to $b$, costing $o(m)$ by
AR4.2. In the long-word comparison change to $b$ only the rates paired
to $S$; all other rates are fixed by $D_1$. This is why the argument
does not incur $n\varepsilon$ on a small batch. AR6a gives $C$.
Given $D_0$, the marginal of $U_S$ is within $o(m)$ KL of independent
$a$ bits by projection and a rate change on $S$. The conditional flip
comparison persists when adding $C,Z$ since
$$
 I(U_S;Z,C|D_1,V)\le
 I(U;Z,\mathcal H|W,V)+H(C|D_1,I_S)=o(m).
$$
Here first give the reports, which determine $S$, then $U_{S^c}$ in
the information chain. Forgetting excess conditioning preserves the
requirements of AR6b. The marks are determined by $D_0,Y_0,H_U$.
With this hidden variable and visible $Z$, AR5.1 persists: the two
product costs increase negligibly and the center posterior given $W,Z$
does not change on adding the visible report. Thus AR6.4 gives AR6.7
and in the equality case the small record and list $l$ of AR5.

For AR6.8 first discard column multiplicities above a fixed cap, sent
to infinity last. Given $D_0,Y_0,H_U$, independently redraw the
small record and hence the list $l'$. Both lists fit the same marks
and selected centers $J^+$ up to the indicated losses. Given both
records their combined entropy cost is at most twice the original record
entropy. On unequal, nonabstained columns the two-site marginal and
conditional product costs hence sum to $o(m)$ by bounded multiplicity.
Averaging the conditional comparison and comparing to the marginal one
shows that the selected center pair has approximately the product prior
in total row TV: invert the tensor product of the two binary channel
matrices, whose determinants tend uniformly to $c>0$.
Thus the expected number of mismatched centers there is
$2\theta(1-\theta)$ times the expected number of such unequal pairs,
up to $o(m)$. This forces negligible unequal pairs. The redrawn list
is guessable using $Y_0$ and fresh coins since $H_U$ uses only $W,Z'$
and independent coins. Apply AR6.5 row by row and use the visible
conditional modes, paying also the discarded tail. Let the cap grow
to prove AR6.8. No low-information report was presumed to have
low entropy.


### AR7. A two-sided transfer at the scale of rare beneficial changes

Let $\varepsilon\downarrow0$, $g_n\le\varepsilon$, $p=E_1-D_{\rm dec}>0$.
The decoder is deterministic given $W$, with functions $f_i$ of each
surviving word. A summation $\Sigma$ takes both directions, expectations
and rows where applicable. For any bijection $\pi$ from targets to survivor
columns put, with $j=\pi(i)$,
$$
 a_{\pi,i}(x)=1_{\{x_j\ne f_i(x)\}},\qquad
 h_{\pi,i}(x)=|U_i-x_j|-|U_i-f_i(x)|,\qquad
 F_{\pi,i}=\{U_i=0,J_j=1\}.
$$
Write $\Sigma F_\pi$ for the sum of event probabilities.
Use a **hidden** bijection $\pi$ minimizing expected $\sum_i a_{\pi,i}(Z)$
given $W,U$ (swap banks for the other direction). It is a deterministic
function of $W,U$. Define
$$
 B_0=np+\mathcal K/\sqrt\varepsilon,\qquad
 C_0=B_0+\Sigma a_\pi(Z)>0.
$$
We prove that the three assumptions of AR6c with $D_*=C_0$ are
**incompatible** with
$$
 \Sigma[h_\pi(Z)-h_\pi(V)]\ge-o(C_0).
 \tag{AR7.1}
$$
In particular the scale need not dominate the expected Hamming distance
of an entire word from its perturbed version.

Use the reports of AR6c. Given $W,H_V$, try the column minimizing
$\Pr(f_i(Z)\ne Z_j|W,H_V)$; accept provisionally when this probability
is at most $10^{-4}$, the conditional target bias is within $.001$ of
$a$ and the conditional error is below $e_*+.001$. Keep one of each
duplicate and mark all others and failures as abstentions. Complete
to a bijection $\sigma$, using a deterministic function of $(W,H_V)$
alone for all tie-breaking, retention and completion. Repeat in the
reverse direction conditional on its own data. Write $A_0$ for the
total expected abstention count, $Q_z=\Sigma a_\sigma(Z)$,
$D_*=C_0+A_0+Q_z$. Costs $o(C_0)$ are $o(D_*)$ even if both vanish.

Given $W,\mathcal H,U$, compare $(V,Z)$ to clipped independent flips
of $J$ followed by the product refresh. The joint cost is $o(D_*)$
by the chain rule. Hence the following two rules hold, and also their
reversals:

* On $O(D_*)$ expected positions specified by these conditioning
  variables, of bounded multiplicity, replace either bit's conditional
  mean by $b+cJ_j$ with total error $o(D_*)$. On batches specified by
  $W,\mathcal H$ the marginal means of raw bits may be replaced by $a$.
* On events of total mass $O(D_*)$ specified from those conditioning
  variables and **either** $V$ or $Z$, the mass that also has
  $V_j\ne Z_j$ is $o(D_*)$. Use the two orders of KL disintegration:
  in each order the conditional reference is a product and its single-site
  mismatch probabilities are uniformly $o(1)$, including backwards
  because the parameters are interior. The error of the comparison
  costs $O(\sqrt{D_*\,o(D_*)})$ by Pinsker and Cauchy.
  The opposite endpoint $Z'$ can first be given, since
  $I(V,Z;Z'|W,U)=I(V;Z'|W,U)=o(C_0)$ and the reports add negligible
  information. Bounded multiplicity is used throughout.

If $L_0$ is the expected number of disagreements of $\pi$ and $\sigma$,
the two different $Z$ bits have disagreement probability bounded below
under the product comparison, and each column occurs at most twice.
Hence $c'L_0\le\Sigma a_\pi(Z)+Q_z+O(\sqrt{L_0\,o(D_*)})$, so
$L_0=O(D_*)$. Use
$|U_i-Z_j|=U_i-Z_j+2(1-U_i)Z_j$. Linear sums cancel by bijectivity;
replace $Z_j$ in the last term only on the differing pairs. This gives
$$
 \Sigma(h_\pi(Z)-2c1_{F_\pi})=
 \Sigma(h_\sigma(Z)-2c1_{F_\sigma})+o(D_*).
 \tag{AR7.2}
$$

On the original words the inverse of $\pi$ is a legal **reverse**
survivor-specified pairing in AR4.2. Expand the same identity first
conditioning on $W,U$ with $V_j$ mean $z_j+(1-2z_j)J_j$ and use
$\sum_i(1-U_i)z_{\pi(i)}=\sum_j(1-U_{\pi^{-1}(j)})z_j$.
The two-direction linear terms cancel. Replacing $1-2z_j$ by $c$
only on $F_\pi$ costs
$O(\sqrt\varepsilon\,\Sigma F_\pi+\sqrt{\mathcal K\Sigma F_\pi})$
by comparison to the clipped parameters. Consequently
$$
 \Sigma h_\pi(V)\ge
 2np+2\mathcal K'/\Delta+2c\Sigma F_\pi
 -O(\sqrt\varepsilon\,\Sigma F_\pi+\sqrt{\mathcal K\Sigma F_\pi}).
 \tag{AR7.3}
$$
By AR7.1 and $|h|\le a_{\pi,i}$ for this pairing,
$\Sigma F_\pi=O(C_0)$ and $\mathcal K'=O(\sqrt\varepsilon C_0)$.
Combining with AR7.2 gives some $c_1>0$ with
$$
 \Sigma(h_\sigma(Z)-2c1_{F_\sigma})\ge c_1 B_0-o(D_*),
 \qquad \Sigma F_\sigma=O(Q_z)+o(D_*).
 \tag{AR7.4}
$$
The long-side comparison required for AR6.7–8 now holds with $\sigma^{-1}$
in place of $\pi^{-1}$. Indeed $\mathcal K'$ controls the squared rate
error via Pinsker, changing pairing costs an extra $O(\varepsilon L_0)$
plus a constant times that error, and the reports increase the original
clipped costs by $o(D_*)$. Use the quadratic comparison of AR4.2.

Write $j=\sigma(i)$, $R_i=\{I_i=1,V_j=0\}$ and $F_i=F_{\sigma,i}$.
For any batch of $O(D_*)$ expected edges chosen by $W,\mathcal H$,
$$
 \sum \Pr(R_i)=\sum\Pr(F_i)+o(D_*).
 \tag{AR7.5}
$$
Compute the same copy cost from both ends using the first rule: it
equals $e_*$ times the expected count plus $2c$ times the respective
event masses up to $o(D_*)$. Also the number of nonreciprocal edges
is $O(D_*)$ in expectation. To see this, except on $o(D_*)$ edges
the marginal biases and conditional single-site mean errors given
$W,\mathcal H$ are within any fixed positive tolerance (take the
conditional average of the absolute deviation from the clipped
reference, squared and summed via Jensen). Thus a small conditional
$F_i$ probability gives copy error at most $e_*+.005$ by the same
expansion. For consecutive edges $i\to j\to l$ both with this accuracy,
$i\ne l$ would force $\Pr(U_i=U_l=1|W,\mathcal H) \ge a-e_*-.01>a^2+.02$ by the triangle inequality, contradicting
the two-bit marginal comparison except for $o(D_*)$ rows. Each column
appears at most twice. Use AR7.4 on the remaining edges with non-small
$F_i$ probability. On reciprocal edges $R_i$ is exactly the reverse
$F_j$, so $\Sigma R_i=O(D_*)$ as well.

The same conflict test on disjoint pairs of provisional duplicates
(before arbitrary completion) shows only $o(D_*)$ rows were discarded
as duplicates: both targets are close to the same $Z_j$ and have
the specified biases, so their simultaneous-one probability exceeds
$a^2+.02$ given $W,H_V$. Bias exceptions are $o(D_*)$ by the marginal
cost. For a fixed $0<t_1<10^{-4}$, call a nonabstention small if its
own-report mismatch $\bar q_i=\Pr(f_i(Z)\ne Z_j|W,H_V)$ is at most
$t_1$. All other rows are direct, at most $A_0+Q_z/t_1$ in expectation.
Their contribution to the left side of AR7.4 equals
$\sum_{\rm direct} E(e_*-|U_i-f_i(Z)|)+o_{t_1}(D_*)\le o_{t_1}(D_*)$
by the first rule and AR6.7. If abstentions or rows with $\bar q_i$
above some fixed $z_0>t_1$ have positive limiting fraction on scale
$D_*$, there is a strictly negative fixed multiple of $D_*$ on this
subbatch, independently of $t_1$: otherwise apply AR6.8 there and use
the provisional selection rule, the negligible bias exceptions and
duplicates, and AR6.7 for the error threshold.

For the small rows of both directions write
$$
 A^-=\{Z_j=1,f_i(Z)=0\},\qquad A^+=\{Z_j=0,f_i(Z)=1\}.
$$
Let $x,y,w,z$ be the total masses of $A^-,A^+,\{R_i,f_i(Z)=0\}$,
and $F_i\cap A^-$ respectively. Let $N_i$ denote failure of the reverse
small row to point back. This is a $W,\mathcal H$-specified batch of
size $O_{t_1}(D_*)$ in expectation, by the nonreciprocal bound and
the direct count. Use AR7.5 on it, and cancel the other small rows in
reciprocal pairs: the total small $F,R$ masses differ by $o_{t_1}(D_*)$.
Then, with $p_1=\theta M/a$,
$$
 \sum_{\rm small} E(h_{\sigma,i}(Z)-2c1_{F_i})
 \le -(2p_1-1)x-cy-2cw+2z+o_{t_1}(D_*).
 \tag{AR7.6}
$$
Indeed a negative change scores $1-2U_i$ with
$U_i\ge J_j-1_{F_i}$. Replace $J_j$ by $J_j^+$ then by its ideal
posterior, since the event uses only $W,Z,H_V$ and its total mass is
$O(D_*)$ with distinct columns. For a positive change the score is
$2U_i-1$; given $W,V,Z,H_V$ replace the mean of $U_i$ by $b+cI_i$
on these events using the short-side clipped KL and
$I(U;Z|W,V)=o(C_0)$. The part $I_i=1,A^+$ agrees up to $o(D_*)$
with $R_i,f_i(Z)=1$ by the second rule separately on $A^+$ and $R_i$.
Subtracting the $F$ term now leaves $-2cw$.

The hidden event $G_i=N_i\cup(N_i^c\cap A^-_{j,{\rm rev}})$ uses
only $U,Z'$ and reverse coins given the own report. We have
$$
 z\le w+\sum_{\rm small}\Pr(A^+,G_i)+o_{t_1}(D_*).
$$
For reciprocal small rows $F_i$ is reverse $R_j$; a reverse zero
answer enters $w$, and a reverse one implies reverse $A^+$ except
for $o(D_*)$ using the second rule on the raw event $F_i$ in reverse.
Relabeling the two directions gives the intersection with reverse
$A^-$. On $N_i$ drop the $A^-$ constraint, replace $F$ mass by $R$
mass by AR7.5 and split by answer, using the second rule on $R_i$.
The two contributions do not overlap.

To choose thresholds rigorously, pass to limiting $A_0/D_*$ and a weak
limit $\nu$ of $D_*^{-1}\sum E[\bar q_i\,\delta_{\bar q_i}]$ over
nonabstentions. If $A_0+Q_z$ is not negligible, the limiting abstention
ratio plus $\nu([0,10^{-4}])$ can be taken positive. Given $\omega>0$
choose $t_1$ a continuity point with $\nu((0,t_1])<\omega$, below a
fixed positive-mass direct cutoff if one exists. The total $F_i,G_i$
masses are at most $C_{t_1}D_*$. Choose $\xi C_{t_1}<\omega$ and then
a continuity point $t_2<t_1$ sufficiently small for AR6.6. Apply it
where $\bar q_i\le t_2$ and pay the intermediate visible mass directly.
Thus
$$
 z\le .596x+2\omega D_*+o(D_*),\qquad
 z\le w+.596y+2\omega D_*+o(D_*).
$$
Weight these inequalities by $.57,1.43$. Since
$2p_1-1-.57\cdot.596>.027,\ c-1.43\cdot.596>.022,\ 2c-1.43>.32$, AR7.6 is bounded above by
$-.02(x+y+w)+4\omega D_*+o(D_*)$.
If there is a positive direct subbatch take $\omega$ smaller than its
fixed gap permits; otherwise $\nu(\{0\})>0$ gives a fixed lower bound
for $(x+y)/D_*$. Either contradicts AR7.4. Hence $A_0+Q_z=o(D_*)$,
$D_*\sim C_0$, and AR7.4 gives $B_0+\Sigma F_\sigma=o(C_0)$.

Finally redraw $\sigma^0$ independently given $W,U$ from the conditional
law of $\sigma$. This preserves the **forward** $F$ mass; its extra
information with the preexisting data given $W$ is at most
$I(U;\sigma|W)\le I(Z;H_V|W)=o(C_0)$. Given this draw and the reports,
two distinct columns for the same target in $\sigma,\sigma^0$ would
again violate the conflict test by their small $F$ probabilities,
except on $o(C_0)$ rows. Thus this admissible hidden random pairing
has mismatch $o(C_0)$, and the minimizing $\pi$ can only improve it.
This contradicts $C_0=B_0+\Sigma a_\pi(Z)>0$, proving the incompatibility.


### AR8. Obtaining the endpoint kernels for arbitrary adaptive overlap

#### AR8a. A posterior-capped thinning lemma

Given a finite background $L$ and a random subset $E\subseteq[n]$
with average KL $J_0$ to a conditionally independent subset with all
inclusion probabilities at most $d_0/4$, $0<d_0<1$, there exist
$r\in[1/4,1/2]$ and a kernel producing $A\subseteq E$ such that
$$
 \Pr(j\in E\setminus A|L,A)\le d_0,\qquad
 E D(P_{A|L,E}\Vert{\rm Thin}_r(E))\le12J_0 .
 \tag{AR8.1}
$$
The reference retains each member independently. One $r$ can serve
finitely many problems with the summed cost bound.

Take an integer $N>2n$ and give each true member an independent uniform
time in $\{1,\ldots,4N\}$. At round $h\le2N$, repeatedly inspect the
least unprocessed index whose *true posterior*, given $L$ and the
complete history, exceeds $d_0$. Record membership and remove it.
Then record and remove all natural arrivals at $h$. Under the independent
reference use the same history function. Unprocessed reference members
remain conditionally independent, with posteriors $y\le d_0/4$ since
nonarrival only decreases them. Each inspection of posterior $x>d_0$
costs $D(x\Vert y)\ge(\sqrt x-\sqrt y)^2\ge x/4$, using
$-\ln t\ge2(1-\sqrt t)$ on the probability vectors. The history costs
at most $J_0$ by the chain rule. Thus the expected total number of
inspected true members, with counts $M_h$ per round, is at most $4J_0$.

Stop at any deterministic $m'\in[N,2N]$ and report only the found
members $A$. At the end of the last inspection phase the remaining
posterior is at most $d_0$ per site. A natural arrival in the last round
has conditional probability at most $n/(2N)$; given none, posteriors
increase by a factor at most $1/(1-n/(2N))$. Thus the expected positive
part of excess over $d_0$ given the coarser report is at most
$d_0 n/(2N-n)+n/(2N)$ by Jensen.

Condition instead on $L,E$ and use deferred sampling of times. On finding
a true member by inspection at $h$, its unused time is uniform on
$\{h,\ldots,4N\}$ and never affects future history. Redraw only these
times uniformly on $\{h,\ldots,m'\}$. The members whose resulting
times are at most $m'$ are exactly $A$. Without the redraw, all final
times have the independent original law. Chain KL on these time choices
therefore bounds the thinning cost at $r=m'/(4N)$ by
$\sum_{h\le m'} E M_h\ln((4N-h+1)/(m'-h+1))$.
Average over $m'$; each coefficient averages to at most
$(N+1)^{-1}\sum_{i=1}^{N+1}\ln(4N/i)\le1+\ln4<3$
by an integral. Choose a round at or below the average, jointly for
all problems. At fixed finite alphabets take a convergent subsequence
of kernels and rates as $N\to\infty$; the weighted positive parts
are continuous and KL lower semicontinuous. This proves AR8.1.

**AR8a+ (finite thinning with cost 10).** Alternatively, stop after
the last inspections but **before** natural arrivals at $m'$. The
posterior cap holds exactly given the full history and hence, for
membership in $E\setminus A$, given $(L,A)$. Redraw the unused times of
inspected true members as above. Additionally redraw the times of the
remaining unprocessed true members from uniform on $[m',4N]$ to
uniform on $[m'+1,4N]$ in integers. Conditional on $(L,E)$ and the
stopped history these unused times are independent with the indicated
original laws by deferred sampling: neither modification changes
the history, which never consults the removed members again or the
final arrivals. Times at most $m'$ now give exactly $A$, with extra
KL cost at most
$n\ln[(4N-m'+1)/(4N-m')]\le n/(2N)$. For finitely many problems
of summed cost $0<J<\infty$ take $NJ\ge2\sum n$, $N>2\max n$.
Averaging the preceding inspection bound and the extra cost gives
$[4(1+\ln4)+1/4]J<10J$ at some common cutoff. For $J=0$ the original
independent thinning works: each unreported site's posterior is at
most its prior inclusion probability. For $J=\infty$ report $A=E$.

#### AR8b. The basic depth barrier, including vanishing improvement

We prove $k\mathcal K\gtrsim B_0$ whenever $p>0$.
Otherwise take a sequence $k\mathcal K=o(B_0)$ and $\alpha\downarrow0$
so slowly that $k\mathcal K/\alpha=o(B_0)$. Set
$d_0=\alpha/k$, $t_0=d_0/128$. Refresh $V$ independently at rate
$t_0$ from bias $P$ to obtain $Z^0$. Given $L=(W,U,Z^0)$, under
the clipped product comparison the set $E$ of mismatches is independent
sitewise with probabilities at most $t_0/((1-t_0)u)\le d_0/4$ for
small $\varepsilon$. Its true conditional KL is at most $\mathcal K$
on average. Restore the original bits on $A$ from AR8.1, leaving the
rest as $Z^0$, to obtain $Z$. Do the reverse independently conditional
on the raw pair. With $s_0=t_0(1-r)\asymp\alpha/k$,
$$
 \Pr(V_j\ne Z_j|W,U,Z)\le d_0,\quad
 \Pr(V_j\ne Z_j|W,U,V)\le t_0,\quad
 E D(P_{Z|W,U,V}\Vert N_{s_0}(\cdot|V))=O(\mathcal K),
 \tag{AR8.2}
$$
where $N_s$ independently refreshes from $P$. First condition on $Z^0,A$
for the backward inequality; the forward bound uses that only mismatches
were restored. The cost follows by projecting the thinning experiment,
whose reference gives exactly the stated refresh.

To handle nonconstant clipped rates $\widehat z_j$, under the reference
first flip $J_j$ into $J_j^+$ with probability
$(\widehat z_j-u)/(1-2u)$ then flip with probability $u$ to obtain $V_j$.
In truth augment by the reference posterior of $J^+$ given the original
data using independent coins. This leaves the original KL unchanged
and changes each center with conditional probability $O(v-u)=o(1)$,
also given $Z$, since reference single-bit probabilities are bounded
below. Thus $(V,Z)$ given $W,U,J^+,Z'$ costs $O(\mathcal K)$ against
independent priors $r_y=u+(1-2u)y$ for $y=J_j^+$ followed by the
$s_0$ refresh. Giving $Z'$ costs at most $I(V;Z'|W,U)=O(\mathcal K)$
by conditional independence and the reverse kernel comparison.
The analogous marginal comparison given $W$ starts at bias $P$ and
costs $O(\mathcal K)$.

For bit probabilities write $P_z$ for the mass at $z$ under bias $P$
and similarly with a second subscript for other biases. Set
$d_y=(1-s_0)r_y+s_0P$. Given final bit $z$ the two reverse mismatch
probabilities in the references are
$$
 m_z=s_0 P_{1-z},\qquad l_{y,z}=s_0 P_z r_{y,1-z}/d_{y,z}.
$$
Both are $O(s_0)$, their mixture under the ideal center posterior
$\zeta(z)$ with prior $(P-u)/(1-2u)$ equals $m_z$, and
$|l_{1,z}-l_{0,z}|\gtrsim s_0$ by direct subtraction
(the numerator is $s_0P_z(1-s_0+s_0P_z)(1-2u)$ over $d_{1,z}d_{0,z}$).
Let $x_j=\Pr(V_j\ne Z_j|W,Z)$, $\bar l_j=E[l_{J_j^+,Z_j}|W,Z]$.
By reversing the chain, projecting and using joint convexity,
$\sum E[D(x_j\Vert m_{Z_j})+D(x_j\Vert\bar l_j)]=O(\mathcal K)$.
Insert $\sqrt{x_j}$ between the two square roots and multiply back
by their sum to obtain
$$
 \sum_j E(E[J_j^+|W,Z]-\zeta(Z_j))^2
 =O(\mathcal K/s_0)=o(B_0).
$$
The remaining AR5.1 costs follow by the preceding projections, with
the correct ideal endpoint biases $d_y$. Thus AR6c applies at scale
$C_0$ for the three kernel assumptions.

Given either endpoint, $W,U$ and the hidden minimizing pairing, if
the other endpoint agrees on the actual path of a row and its paired
column, both $a_{\pi,i}$ and $h_{\pi,i}$ agree. The conditional failure
probability is at most $(k+1)d_0\le2\alpha$ from either end by AR8.2.
Charge failure only at an endpoint with nonzero $a_{\pi,i}$:
$$
 |\Sigma(a_\pi(V)-a_\pi(Z))|+
 |\Sigma(h_\pi(V)-h_\pi(Z))|
 \le4\alpha\Sigma(a_\pi(V)+a_\pi(Z)).
$$
Each nonzero value has absolute size one. The first term absorbs the
original mismatch count into $O(C_0)$, so AR7.1 holds, a contradiction.
This proves the basic barrier. As
$\mathcal K\le2n\Lambda\varepsilon$, it forces
$k\gtrsim\varepsilon^{-1/2}+p/\varepsilon$.
In particular one read cannot strictly beat $E_1$ at any finite length
for all sufficiently small slack, completing the proof of the plateau.

#### AR8c. A common conditional and marginal tilted flow

The logarithmic barrier needs a different perturbation. In one direction
let $V$ have marginal and conditional KL costs $K_m,K_c$ given $W$
and $W,U$ against a product $\pi$ of common bias $p_0\to a$ and a
product $Q$ of $q_0\to b$ flips of $J(W,U)$. Set $k\to\infty$.
Let $0<p\le1$ with $p\ln k\to\infty$ and
$k(K_m+K_c)/n=o(p^2\ln k)$. Choose
$$
 1+\frac{k(K_m+K_c)}{np}\ll T\ll p\ln k,\quad
 \mu=T/k,\quad r=k^{-1+1/16},\quad t_*=k^{-1/2-1/16}
$$
with $\ll$ denoting little-oh. For two directions use the sum of the
costs in choosing $T$. For the $i$-th depth-$k$ tree define
$h_i(x)=1_{\{f_i(x)=U_i\}}$, and let $T_i(x)$ be the set of distinct
visited columns, not a multiset (repeated probes can be pruned).
Rows are sampled independently at rate $r$ into $S$.
Given $W,U,S$ evolve from $V$ by refreshing each site $j$ from
$\pi_1=\mathrm{Ber}(p_0)$ at rate $w_j(x)$, with
$$
 F(x)=(\mu/r)\sum_{i\in S}h_i(x),\quad
 L_j(x)=(\mu/r)\sum_{i\in S:j\in T_i(x)}h_i(x),\quad
 w_j(x)=e^{-L_j(x)}.
$$
The same rates and potential are visible given $D=(W,S,U_S)$ and the
current word, without the unsampled labels. A flip of $j$ affects
only trees that read it, and their visiting list for that column is
the same at the two ends: until the first visit both paths coincide.
Thus $w_j(x)e^{F(x)}=w_j(x^j)e^{F(x^j)}$ for a single-bit flip $x^j$.
This chain can be implemented by independent rate-one Poisson clocks
and thinning. Its finite transition equations follow by conditioning
on zero or one clock in a small interval, and it has full support at
positive times by the positive rates. The expected Hamming displacement
up to $t_*$ is at most $nt_*$.

Denote the current word by $X^t$. Given the larger background $W,U,S$
use reference $Q^t$, product of biases
$e^{-t}Q_j+(1-e^{-t})p_0$, where $Q_j$ here denotes the initial single-site
one probability. Given $D$ use the static $\pi$. Write $K(t),M(t)$ for
the respective average KLs. Initially $K(0)=K_c$,
$M(0)\le K_m+nr\ln2$. For either background write $p_x,q_x$ for the
current and reference probabilities, $y=x^j$, and
$$
 A_{xj}=p_xw_j(x)\pi_1(1-x_j),\quad
 B_{xj}=p_yw_j(y)\pi_1(1-x_j)q_x/q_y,
 \quad \mathcal D=E_{\rm bg}\sum_{x,j}
 [A_{xj}\ln(A_{xj}/B_{xj})-A_{xj}+B_{xj}].
$$
The last quantity is nonnegative. Put
$c_j(x)=\pi_1(x_j)/Q^t_j(x_j)-1$. Direct differentiation gives
$$
 (EF-K)'=\mathcal D_c-E\sum_j(w_j-1)c_j,\qquad
 (EF-M)'=\mathcal D_m.
 \tag{AR8.3}
$$
Indeed the moving-mass terms in $(K-EF)'$ sum to
$\sum A\ln(B/A)$ by the single-flip identity. Reindexing gives
$\sum(B-A)=E\sum w_j c_j$, and the moving-reference contribution
is $-E\sum c_j$; in the marginal equation these corrections vanish.
Integrate from positive times and take the starting time to zero
by continuity. This is the same potential in the two disintegrations.

For the drift, at the current word replay a subset of the sampled rows,
conditionally independently with probabilities $1-e^{-\mu h_i/r}$.
Their probability of hitting $j$ is $1-w_j$. Compare to replay
independently at probabilities $1-e^{-\mu/r}$, with the current word
drawn from $Q^t$. The joint cost given the larger background averages
at most $K(t)+n\mu$ (a zero replay probability costs $\mu/r$).
Under this reference, execute the selected trees in fixed order and
count $c_j$ only at first visits. Every such increment is bounded and
centered given the previous history, since no unvisited bit has been
revealed. There are at most $n$ increments, padding by zeros.
The logarithmic moment of the sum is at most $Cns^2$ at every real
$s$ by iterating the bound for a centered bounded variable (the second
log-moment derivative is a tilted variance). Tilting in either direction
and optimizing yields
$$
 |E\sum_j(w_j-1)c_j|\le C\sqrt{n(K(t)+n\mu)}.
 \tag{AR8.4}
$$
Since $0\le EF\le n\mu$ and $t_*/(p\sqrt\mu)\to0$, before a first
crossing of $K(0)+2n\mu$ the integrated drift is $o(np\mu)$, precluding
that crossing by AR8.3. Thus throughout,
$$
 K(t)=O(n\mu),\quad M(t)=O(nr),\quad
 EF(X^t)\ge EF(V)-o(np\mu),\quad
 \int_0^{t_*}(\mathcal D_c+\mathcal D_m)\,dt=O(nr).
$$
Correct the sampling bias: $I(S;X^t|W,U)\le K(t)$ since the reference
does not depend on $S$. Under independent sampling given $W,U,x$,
$\sum_i(1_{\{i\in S\}}-r)h_i(x)$ has log moment at most
$Cs^2nr$ for $|s|\le1$ by $1+y\le e^y$ and expansion at zero.
Use $s=\pm\sqrt{\mu/r}$ in the KL comparison to independence. Then
$|EF(X^t)-\mu E\sum h_i(X^t)|\le C n\mu\sqrt{\mu/r}=o(np\mu)$.
This does not assume the evolving word independent of its own mask.

Take a deterministic time in $[t_*/2,t_*]$ with
$\mathcal D_c+\mathcal D_m=O(nr/t_*)$. Project both arrays of directed
flows onto the smaller background. The forward arrays agree. The
squared-root distances squared from each projected backward array to
this common forward array sum to at most $\mathcal D_c+\mathcal D_m$
by log-sum and
$(\sqrt x-\sqrt y)^2\le x\ln(x/y)-x+y$.
Thus the two backward arrays have squared-root distance squared at most
twice this. Written from site value $y_j$ of the current word $y$,
factor out its probability given $D$ times $w_j(y)\pi_1(y_j)$.
The remaining quantities are
$$
 E[Q^t_j(1-y_j)/Q^t_j(y_j)\mid D,X^t=y],\qquad
 \pi_1(1-y_j)/\pi_1(y_j).
$$
The first is affine in the posterior mean of $J_j$ with absolute slope
bounded below, both ratios are uniformly bounded above and below, and
they agree at the ideal posterior for the product table with marginal
$p_0$ and conditional biases $Q^t_j$. Thus the posterior squared errors
weighted by $w_j$ sum to $O(nr/t_*)$ on average. The number with
$L_j>\frac14\ln k$ averages at most $4nT/\ln k=o(np)$ since
$\sum E L_j\le kn\mu$. Elsewhere removing the weight costs a factor
$k^{1/4}$, and $n k^{1/4}r/t_*=o(np)$.

Hide the masks and labels again and put $Z=X^t$. Jensen preserves this
calibration given $W,Z$. The marginal and conditional comparisons are
$o(np)$ by projection. The reverse direction may use its own time;
give the other endpoint $Z'$ at extra cost at most
$H(Z'|W,U)\le n h(t_*)=o(np)$ by coordinatewise displacement and
concavity. Also the conditional KL of the endpoint kernel to refreshing
the original survivor at strength $t_*$ and any bias near $a$ is
$o(np)$: its very cross-entropy is $O(nt_*\ln k)$ by the same mismatch
bound. Hence the two motion and calibration hypotheses of AR6c hold on
scale $np$, taking $J^+=J$; the original clipped-cost requirement,
when needed, is checked separately.
The total expected correct score at $Z$ is at least its original value
minus $o(np)$.

#### AR8d. The two converses and their quantifiers

For AR1f, if the second bound failed along a sequence, then
$k\varepsilon=o(p^2\ln(e k))$. AR8b implies $k\to\infty$ and
$p\ln k\to\infty$. Apply AR8c with $(a,b)$ using AR4.1 and
$\mathcal K\le2n\Lambda\varepsilon=o(np)$.
The change in total copy score for any hidden bijection is bounded
by the two Hamming displacements, hence $o(np)$. The actual decoder's
score loses at most $o(np)$, giving AR7.1 and the contradiction.
For fixed $\varepsilon,\tau,k$ with $\eta>0$ and $L_k\le\tau$, choose
a length subsequence with $p\ge\eta/2$; AR8b also gives
$\ln(ek)\gtrsim\ln(1/\varepsilon)$. Combining the two finite bounds
proves the lower side of AR1. The upper side and plateau were already
constructed.

For AR1K, if there were no such neighborhood and constant, take
$(p_0,q_0)\to(a,b)$ with $k\mathscr L/n=o(\ln(e k))$ and the fixed
improvement $\gamma$. If needed enlarge a bounded depth to a sufficiently
slowly diverging one, keeping that small-order condition (a bound larger
than $n$ poses no problem). Apply AR8c with its scale parameter $p=1$.
On the original words the four costs at $(a,b)$ are $o(n)$ by the
quadratic rate-change bound. Use AR6a on each whole target bank given
$W$, and AR6b with its perturbed survivor $Z$; giving the endpoint
costs $I(U;Z|W,V)=o(n)$ and giving the states costs $H(C|W,I)=o(n)$
in the conditional comparison. The hidden data include $U$, hence
the marks. This forces error at least $e_*-o(1)$ in both directions,
contradicting preservation of the total score. No fiber, length-limit
coding assumption or bound on shared column usage entered this argument.


### AR9. Proof of AR2: finite fibers and a two-stage code

#### AR9a. A marker from the reverse conditional law

Let $\xi=\ln n$. For the lower bound we may take $\xi\ge64$ and
$n\Lambda g_n<\xi$ by AR4.1. Write $\sigma=k_U+k_V$ for the two
conditional costs at $b$, so $\mathscr L<2\xi$ and $\sigma>0$.
In one direction denote the residual by $X=U$ and its full center by
$Y=I(W,V)$. Apply the mixed order of AR6.3 with $T=J(W,U)$
**without** extra flips. Keep its $r,u,x,\bar x,q_r,Z_i,\eta_r$
notation and let $S=\min(r,1-r)$. Then
$I(I;U|W,J)\le k_V$ by the reverse conditional comparison.
In this paragraph sums include both directions. The squared Euclidean
distance $H_s^2$ of probability square-root vectors is at most KL
by $-\ln t\ge2(1-\sqrt t)$; it also bounds squared binary parameter
difference by Cauchy. The posterior
$E[Y_i|W,F_i,X_i,J]$ has total KL to $\eta_r(X_i)$ at most
$2\sigma$ by the first two costs in AR6.3. Its comparison to
$E[Y_i|W,F_i,J]$, and the comparison from $Z_i$ to this intermediate
posterior, each cost at most $\sigma$ by AR6.3. Thus by the squared
triangle bound each of $Z_i,E[Y_i|W,F_i,J]$ has total $H_s^2$ to
$\eta_r(X_i)$ at most $6\sigma$. For $r\le1/2$,
$\eta_r(1)\le16r,\ \eta_r(0)\le r$, and their difference is
$cr(1-r)/(q_r(1-q_r))\ge2cr$. Taking square roots gives squared
distance at least $4c^2r/25>r/10$; use complements otherwise.
Take conditional variance of the ideal square-root vector given the
mixed background and $J$. Together with the mixed telescope this gives
$$
 \begin{split}
 \sum E S\bar x(1-\bar x)&\le100\sigma,\qquad
 \sum E[(x-\bar x)^2+(u-q_r)^2]\le\sigma,\\
 \sum E[h(u)-h(r)-h(\bar x)]&\le\sigma .
 \end{split}\tag{AR9.1}
$$
For the last inequality sum the AR6a mixed entropy identity: the two
differences $H(J|W)-H(I|W)$ cancel and the remaining conditional
informations are bounded by $\sigma$.

We give explicit, coarse estimates. Set $w=b(1-b)$,
$L=\ln(2en/\sigma)$. For at most $2n$ terms in $[0,1]$ of expected
sum $\le C\sigma$, $C\ge1$, their expected entropy sum is at most
$C\sigma L$ by concavity and $h(z)\le z\ln(e/z)$ (trivial if
$C\sigma>2n$). Call $S>.0005$ interior. There
$\sum E\bar x(1-\bar x)\le200000\sigma$ and
$\sum E h(\bar x)\le400000\sigma L$ by using the smaller of the two
probabilities. Moreover
$$
 h(u)-h(r)\ge \tfrac14(r-\tfrac12)^2-340(u-q_r)^2 .
$$
Indeed $h(q_r)-h(r)\ge2(1-c^2)(r-1/2)^2$ by $-h''\ge4$,
$|h'(q_r)|\le16|r-1/2|$ by the derivative bound on $[b,M]$.
Expand $h(u)$ via $D(u\Vert q_r)\le(u-q_r)^2/w$ and apply
$16xy\le x^2/5+320y^2$.

On exterior states put $t=E[\bar x(1-\bar x)|W,F_i]$,
$V_*=\operatorname{Var}(\bar x|W,F_i)=u(1-u)-t$.
The conditional entropy gap in AR9.1 is at least $2V_*-h(S)$.
Where $t\ge w/4$ or $|u-q_r|>w/4$, the sum of $ES$ is at most
$(400/w+8/w^2)\sigma<10000\sigma$. Else $V_*\ge w/2>h(.0005)$.
Consequently
$$
 \tfrac14\sum_{\rm int} E(r-1/2)^2+\sum_{\rm ext} E V_*
 \le500000\sigma L\le10^6\xi^2,
$$
since $\sigma\ln(2en/\sigma)\le2\xi^2$.
It follows that $\sum_{\rm ext} ES\le3\cdot10^4\xi^2$
(use $S\le.001 V_*/w$ off the exceptional states),
$\sum_{\rm ext} E(x-q_r)^2\le4\cdot10^6\xi^2$ by inserting
$\bar x,u$, and $\sum_{\rm int}E(x-X_i)^2\le10^6\xi^2$ by inserting
$\bar x$. These restricted sums always include state indicators.

For each $i$ select the nearest of $b,M,\{0,1\}$ to $x$, and set
$\tilde z_i=0,1,b+cX_i$ respectively. This is determined by $W,X$.
A wrong classification relative to the closer endpoint $r=0,1$ on
exterior states or the active class on interior states requires a
corresponding absolute error at least $.03$ in the last two bounds.
On correctly classified states compare $\eta_r(X_i)$ with the limiting
value at the nearest endpoint or at $1/2$, using the derivative bound
$16$ in $r$. Hence
$$
 \sum E(Z_i-\tilde z_i)^2\le10^{11}\xi^2 .
 \tag{AR9.2}
$$
For example the classification count is at most
$5\cdot10^6\xi^2/.03^2$; add $16^2(4\cdot10^6+3\cdot10^4)\xi^2$
for the correct states, add $6\sigma$ for the true posterior and double.

Now in one direction mark the zeros of $X$ with $\tilde z_i>0$.
Let $n_{xy}$ count pairs $(X_i,Y_i)=(x,y)$, $n_0$ count zeros of
$X$. Call a point good if each cell frequency is within $\delta=.0001$
of its ideal value ($Y$ bias $\theta$, $X$ a $b$ flip), at most $.18 n_0$
zeros are marked, and at least $.96 n_{01}$ of the $01$ cells are
marked. We have
$$
 \Pr(\text{bad})\le4\cdot10^{10}(1+2\xi)/n
                 +2\cdot10^9\xi/\sqrt n,\qquad
 \xi\Pr(\text{bad})<1.
 \tag{AR9.3}
$$
Indeed $T_0=|X|-na$ and $R_y=\sum_{i:Y_i=y}(X_i-b-cy)$ have
second moments at most $2n(1+K_X)$ and $2n(1+\sigma)$ with $K_X$
the marginal KL of $X$: expand in physical order given $W$ or $W,V$,
subtract the conditional means for a martingale sum, bound the bias
sum by Pinsker and Cauchy. Since
$c(|Y|-n\theta)=T_0-R_0-R_1$, the center count has centered second
moment at most $24n(1+K_X+\sigma)$ around $n\theta$, and each cell
at most $100n(1+K_X+\sigma)$ around its ideal count.
On good frequencies excessive marking implies
$\sum_{X_i=0}\tilde z_i-n_{01}>.001 n$
since $b\cdot.18(1-a-2\delta)-\theta b-\delta>.001$.
The expected absolute difference is at most
$\sqrt{10^{11} n}\xi+\sqrt n$ by AR9.2 and the martingale differences
$Y_i-Z_i$ given $W,X$. Too many missing marks require more than
$.0003 n$ unmarked $01$ cells, whose expected count is at most
$\sqrt{10^{11} n}\xi$ by conditioning on $W,X$.
Union and Markov bounds give AR9.3; the displayed bound times $\xi$
decreases from $\xi=64$.

#### AR9b. Counting same-distance successors without a second marginal charge

Put $\lambda(X)=\ln(P_{X|W}/\pi_a^n)$ and
$\ell(X)=\ln(P_{X|W,V}/Q_Y)$ on the actual support, where $Q_Y$ is
the independent $b$-flip law. Given $W,V$ after encoder-tape exposure,
the actual $X$ is uniform
on its fiber. Thus $\ell=\ell_r$ depends only on $r=d_H(X,Y)$,
with increment $B$ per unit of distance (extend through empty layers).
At fixed $r$ choose independent uniform permutations on the zero and
one positions of $Y$. For each feasible $j$, set the first $j$ of
its zeros and first $|Y|-r+j$ of its ones to one in $X^j$, all else
zero. Each $X^j$ is uniform over its count class. Call a hit a good
point of the true fiber. At each hit put
$$
 t_j=\max(0,\lambda(X^j)),\qquad
 R_j=\sum_{i>j:\ {\rm hit}}\min(1,e^{t_j-t_i}).
$$
When starting from a true point, use permutations conditional on that
point at its own $j$ and put $R=R_j$ there, or zero off hits. This
is equivalent to summing over unconditional chains with each hit
weighted by $e^{\ell_r}Q_Y(\text{count class})$, since the count-class
conditional law under $Q_Y$ is uniform.

We claim $ER<1000$. A step of size $g$ uniformly flips $g$ zeros in
each of the $00,01$ cells to ones. Two good endpoints force
$g\le2\delta n$. Except with probability $e^{-.007g}$ at least $.90g$
of the $01$ choices were marked. Of all size-$2g$ subsets of the zeros
of $X$, the fraction having at least $.90g$ marks is at most
$e^{-4(.27)^2g}$. Both statements follow by the without-replacement
Chernoff bound: expand $E(1+t)^S$ for $t\ge0$ and a success count $S$;
each factorial moment is bounded by that of independent draws, and
minimizing the exponential upper bound gives the Bernoulli KL exponent
(use failures for a lower tail), then Pinsker.

Fix $W,X$ and such a size-$2g$ set giving $X'$. For any admissible
opposite word with both endpoints in the fiber the two conditional
masses are identical. Summing the actual joint masses over these
opposite words therefore gives at most $P(X'|W)$. Weighting by
$e^{t(X)-t(X')}$ and dividing by $P(X|W)$ gives at most
$\max(1,e^{-\lambda(X)})e^{-2Ag}$. The sampling denominators depend
on the opposite word; use their uniform lower bounds over hits:
$$
 e^{-2Ag}\frac{\binom{n_0}{2g}}{\binom{n_{00}}g\binom{n_{01}}g}
 \le(2g+1)
 \left[\frac{a^2(1+2\delta/(1-a))^2}
 {4((1-\theta)M-3\delta)(\theta b-3\delta)}\right]^g .
$$
Use $\binom zg\ge(z-g)^g/g!$ and
$\binom{2g}g\ge4^g/(2g+1)$. The log of the bracket minus
$4(.27)^2$ is less than $-.1$, and $E\max(1,e^{-\lambda})\le2$.
Consequently $ER\le\sum_{g\ge1}[e^{-.007g}+2(2g+1)e^{-.1g}]<1000$.

On **any** one chain, the number of hits with $t_j+R_j/1000\le v$
is zero for $v<0$, and at most $(1+v)(1+1000e v)$ otherwise.
Group by $\lfloor t_j\rfloor$: the earliest qualifying hit in a group
counts every later qualifying hit there with weight at least $e^{-1}$.
For a good count class its $Q_Y$ probability is at most $10^4/n$.
Indeed both groups have length $\ge.1n$, and a binomial of length
$m'$ and parameter $b$ has every mass at most $2/\sqrt{2m'w}$.
Integrate its generating polynomial on the unit circle against the
corresponding negative frequency to isolate the coefficient. The modulus
is bounded by $e^{-2m'w t^2/\pi_{\rm circ}^2}$ for
$|t|\le\pi_{\rm circ}$, using $\sin(|t|/2)\ge |t|/\pi_{\rm circ}$
and $\int_0^\infty e^{-x^2}dx<2$.

At $s_0\ge0$ put $v=\xi-\ell_r-s_0$. Weighting the count bound by
$10^4 e^{\ell_r}/n$ and summing over $r$ gives
$$
 \Pr(\xi-\ell-t_j-R_j/1000\ge s_0,\ {\rm good})
 \le10^{10} e^{-s_0}.
$$
Indeed nonnegative $v$ are spaced by $B>2$, and
$(1+v)^2 e^{-v/2}\le4$. Integrate the minimum of this bound and one.
On bad points use the trivial $\xi$ plus negative log parts.
Since $E(-\lambda)_+,E(-\ell)_+\le1$ by their inverse densities,
AR9.3 and the $R$ bound give
$E(\xi-\ell-\lambda)\le 1+10\ln10+1+1+2<64$.
Average the two directions and use AR4.1 to conclude the lower bound.
The marker and the same-distance count are essential here: uniformity
of a single conditional fiber alone would account for only a half-log.


#### AR9c. Independent tables with an inner index sum

Choose $M_0$ independent fair centers on $2n$ bits. Select a nearest
one by **total** distance $J_0$ and XOR it out. For each outer index
and side use $N_0$ further independent centers with bias $\theta$ per
bit. Choose the nearest inner center to that side's residual, using
fixed tie order throughout. Store the outer index and the sum of the
two inner indices modulo $N_0$, with $M_0N_0\le2^n$. Zero reads use
the outer center, and full reads recompute the surviving index to infer
the missing one. These are public tables chosen before the source.
Given $J_0$ the chosen residual is uniform on its total-weight layer
by permutation symmetry. Its first half has hypergeometric weight $j$;
write $R_0$ for that half's inner minimum distance. Thus
$nD_0\le EJ_0/2,\ nD_n\le ER_0$ by symmetry.

For $n<128$ just use $M_0=2^n$, predicting the outer center at both
budgets. The integer check for all 127 lengths verifies
$$
 \Lambda\left[\tfrac12\sum_{r=0}^{2n-1}
 \left(1+2^{-n}\sum_{i\le r}\binom{2n}i\right)^{-1}-nb\right]<32 .
$$
This suffices by the upper tail sum and $(1-x)^m\le1/(1+mx)$.

For $n\ge128$ we need a lower tail estimate for an independent Bernoulli
sum $D$ of length $m'$ with interior probabilities:
$$
 \Pr(D\le r)\ge(8\sqrt{m'})^{-1}\exp[-I_D(r)],\quad
 I_D(r)=\sup_{\beta\ge0}\{-\beta r-\ln E e^{-\beta D}\}
 \tag{AR9.4}
$$
at integer $0\le r\le m'$. At integer mean $r$ minimize point mass at
$r$ allowing endpoints and, among minimizers, maximize the sum of squares
of the parameters. Two unequal interior probabilities at fixed sum
enter the mass affinely through their product; this product is interior
in its possible interval, so its coefficient would vanish and pushing
one to an endpoint would increase the squares. Thus the minimizing
sum is a binomial plus deterministic shift; its integer mean is a mode
by the mass ratio. Chebyshev gives mass $\ge3/4$ within $\sqrt{m'}$,
so the mode is at least $1/(8\sqrt{m'})$. For $0<r<ED$, tilt by
$e^{-\beta D}$ to mean $r$, possible by monotone continuity and
giving the supremum by differentiation. The likelihood change at $r$
gives AR9.4. The zero endpoint follows directly. For $r\ge ED$, increase
parameters to mean $r$ and use monotone coupling; $I_D(r)=0$.

Put $t=A/B$, $I_0=h(a)-h(b)$, $H_*=\frac12-2A/\Lambda<0$,
$$
 M_0=\lfloor e^{2nh(b)+H_*\ln n}\rfloor,\quad
 N_0=\lfloor 2^n/M_0\rfloor,\qquad
 L_c=(\tfrac12-H_*)\ln n+\ln(8\sqrt2)+1,\quad
 L_i=(\tfrac12+H_*)\ln n+\ln8+1 .
$$
The logs of the table sizes are at least
$2nh(b)+H_*\ln n-1,\ nI_0-H_*\ln n-1$, since each pre-floor quantity
exceeds two. Define
$$
 J_*=2na+(L_c+1)/A,\qquad
 R_*=nb+t(j-na)+(L_i+2+32(j-na)^2/n)/B.
$$
Both thresholds are positive by completing the square. For
$0\le z\le.025n$ and every integer $r\ge J_*+z$ or $r\ge R_*+z$
respectively we claim
$$
 \Pr(J_0>r)\le e^{-e^z},\qquad \Pr(R_0>r|j)\le e^{-e^z}.
 \tag{AR9.5}
$$
If beyond the maximum distance this is trivial. Otherwise by AR9.4
it suffices to give a lower bound $e^z$ for the expected number of
successes; the independent opportunities then prove the claim.

For the outer sum this amounts to proving for all $\beta\ge0$
$$
 2nD_c(\beta)+L_c(\beta/A-1)+\beta/A+z(\beta-1)\ge0,\quad
 D_c(\beta)=h(b)+a\beta+\ln[(1+e^{-\beta})/2].
$$
The convex $D_c$ and its derivative vanish at $A$. Up to $A$,
$D_c(\beta)\ge s(A-\beta)^2/2$ by its second derivative.
For $1\le\beta\le A$ complete the square using
$L_c^2/(4ns A)<1$. Below one write $y=A-\beta$ and use the same
quadratic lower bound, subtracting $.025n(y-(A-1))$ for the $z$
term. This lower bound increases for $y\ge A-1$ since
$2s(A-1)>(L_c+1)/(nA)+.025$. Above $A$ all terms are nonnegative.

For the inner sum let
$$
 \begin{split}
 U_\beta&=1-\theta+\theta e^{-\beta},\quad
 V_\beta=\theta+(1-\theta)e^{-\beta},\\
 L_*(\beta)&=I_0+b\beta+(1-a)\ln U_\beta+a\ln V_\beta,\quad
 h_*(\beta)=\ln(U_\beta/V_\beta)-t\beta,\\
 D_i(\beta)&=L_*(\beta)-B h_*(\beta)^2/(128\beta)
 \end{split}
$$
with the limiting extension at zero. The inner candidate distance is
the sum of $n-j$ trials of bias $\theta$ and $j$ of bias $1-\theta$.
The terms in $u=j-na$ in the conjugate bound are
$32\beta u^2/(Bn)-h_*(\beta)u$, bounded below by
$-nB h_*^2/(128\beta)$ on completing the square. It thus suffices that
$$
 n D_i(\beta)+L_i(\beta/B-1)+2\beta/B+z(\beta-1)\ge0 .
$$
We have $L_*(B)=L_*'(B)=h_*(B)=0$ by
$U_B=(1-a)/(1-b),\ V_B=a/(1-b)$.
With $u_\beta=\theta/(\theta+(1-\theta)e^\beta)$ and
$r_\beta=(1-\theta)/(1-\theta+\theta e^\beta)$,
$L_*''=(1-a)u_\beta(1-u_\beta)+a r_\beta(1-r_\beta)$ and
$h_*'=r_\beta-u_\beta-t$. Thus $|h_*'|\le t$ since $0\le r_\beta-u_\beta \le1<2t$, and $h_*(0)=0$. The following bounds use only endpoint
values; each term in $L_*''$ attains its minimum on each stated interval
at one endpoint:
$$
 L_*(1)>.081,\quad L_*(4)>.029,\quad L_*'(4)>.04,\quad
 L_*''|_{[1,B]}>.042,\quad L_*''|_{[B,4]}>.019,\qquad
 Bt^2/128<.0072 .
$$
Up to one, $D_i>.073$ by convexity and $|h_*|\le t\beta$, enough
since $L_i/n+.025<.06$. On $[1,B]$ use $|h_*|\le t|B-\beta|$
to get $D_i\ge.012(B-\beta)^2$ and complete the square using
$L_i^2/(4\cdot.012n B)<2$. On $[B,4]$ the same bound on $h_*$
gives $D_i\ge0$; above four the tangent there dominates $.0072\beta$.
This proves AR9.5. All inequalities involving decreasing functions
$L_i/n,L_c/n,L_i^2/n,L_c^2/n$ were checked at 128; decrease follows
because each log-affine numerator before squaring exceeds twice its
log coefficient already there.

For either minimum $T_0$ and threshold $T_*$ (conditioning on $j$
for the inner one), integrate the upper tail from $T_*+1$.
Rounding down still leaves the required integer threshold. Use
$e^{-e^z}\le e^{-1-z}$ and bound the unexamined tail by
$2n e^{-e^{.025n}}$ to obtain $ET_0\le T_*+1.5$.
For the outer lower tail, Markov at $\beta=A$ and the union bound
give $\Pr(J_0-2na\le-z)\le e^{-Az}$ for $z\ge0$ because $H_*<0$.
Writing $Z_*=(L_c+1)/A$, integration of the two squared tails gives
$$
 E(J_0-2na)^2\le Q_*=(Z_*+1)^2+2(Z_*+1)/e+2/e+.001+2/A^2 ,
$$
where $(2n)^2e^{-e^{.025n}}<.001$ at 128 and decreases.
The hypergeometric mean is $J_0/2$ and variance at most
$n^2/[4(2n-1)]$ (sum the one- and two-site moments). Hence
$$
 n^{-1}E(j-na)^2\le n/[4(2n-1)]+Q_* /(4n)<.21
$$
again by decrease from 128. Put
$P_0=\ln(8\sqrt2)+2+1.5 A,\quad P_1=\ln8+3+1.5 B+32\cdot.21$.
Substituting the two mean bounds and $E j=EJ_0/2$ yields
$$
 \Lambda(EJ_0/2-na)\le\ln n+\Lambda P_0/(2A),\qquad
 \Lambda(ER_0-nb)\le\ln n+\Lambda(P_0/2+P_1)/B .
$$
Both constants are below $32$. This proves AR2. As an immediate
coupling consequence of AR1f, on any archives with $ng_n=O(\ln n)$,
all $k=o(n)$ satisfy $\liminf D_k\ge e_*$: a fixed improvement would
require $k\ln n/\ln(e k)\gtrsim n$, impossible by splitting at
$k=\sqrt n$.


### AR10. Proof of AR3 and a stopping-time consequence

For the upper bound simulate the optimal trees for depths $1,2,4,\ldots$,
truncating the last to $n$, reusing all known bits. On completion of
the first simulation with budget at least $k$ the total probes are
less than $4k$ or all $n$ bits are known. Report the conditional Bayes
decision upon interruption, including at zero reads. Extra information
cannot worsen the mean risk since the completed rule may be imitated.

For the lower bound we need a single archive, not unrelated test laws
for different budgets. Start with any finite experiment of a fair bit
$T$ and $m$ evidence bits $X$, and write $e_j$ for the least error
with $j$ probes of $X$. For $\pi_a^m$ the independent bias-$a$ law set
$$
 \varphi(x)=\frac{\Pr(T=1,X=x)-\Pr(T=0,X=x)}{\pi_a^m(x)}.
$$
Then $E_{\pi_a^m}\varphi(1-2r)=2e(r)-1$ for any rule $r$ including
private coins; this follows by subtracting the two error masses.
Introduce center bits $Y_{0:m}$ independent of one another of bias
$\theta$ and $V$ obtained by independent $b$ flips. The operator
$\mathcal B h=E[h(Y_{1:m})|V_{1:m}]$ is a tensor power of the binary
posterior matrix with one-probabilities
$p_0=\theta b/(1-a),\ p_1=\theta M/a$ and
$p_0<\theta<1/2<p_1$. Thus it is invertible. Take
$h=\mathcal B^{-1}\varphi$; its center-product mean is zero.
Another group of centers $Z_{0:m}$ has
$$
 \Pr(Z_0=1|Y)=\theta+\lambda(Y_0-\theta)+\alpha h(Y_{1:m}),
 \qquad \lambda=(1/2-\theta)/(p_1-\theta).
$$
The other $Z$ bits are independent bias-$\theta$ bits independent of
everything so far. The $Z$ marginal is product, and $0<\lambda<1$,
so a sufficiently small $\alpha>0$ makes all probabilities interior.
Generate $U$ by independent $b$ flips of $Z$ with independent noise
on the two sides. At $V_0=1,V_{1:m}=x$, the posterior of $U_0$ is
$1/2+c\alpha\varphi(x)$; if $V_0=0$ or unobserved the full-evidence
posterior stays strictly below $1/2$ for small $\alpha$, by finite
continuity from $\alpha=0$.

In independent copies of this group the special target $U_0$ has risk
$$
 a+ac\alpha(2e_{k-1}-1)\qquad(k\ge1).
$$
One can first probe $V_0$ and on one use the optimal evidence rule.
Conversely branches not probing the selector or seeing zero may report
zero, and on fixing $V_0=1$ one can simulate with $k-1$ evidence
probes: if the final probe is reached with no selector yet probed and
would still not read it, report zero. Other groups supply at most
independent randomization. For an interruptible tree keep the original
clock when substituting $V_0=1$, allowing idle steps. This gives one
common evidence tree with rules $r_s$ whose special-target risk at
each time $s$ lower bounds the original special-target risk in the
following precise sense: the original risk is at least
$a+ac\alpha(2e(r_s)-1)$, since the branch $V_0=0$ can only benefit
by replacement with zero. All other $U$ targets have constant optimal
decisions and each $V$ target can gain only from $U_0$, so their
positive-budget optima are flat.

**Realization inside near-optimal deterministic archives.** Fix a maximum
test depth $K$. Let $d$ be a multiple of $m+1$, and for each of
$N_d=\lfloor\exp(d(h(a)-h(b)-\beta))\rfloor$ labels draw independent
center groups of the preceding law across $d/(m+1)$ groups. Here
$\beta>0$ is small. Choose a label uniformly and flip center bits
independently on each side at rate $b$. Both sides can identify the
label with error $o(1)$ as $d$ grows by the log-likelihood threshold
test at $d(h(a)-h(b)-\beta/2)$ against the bias-$a$ marginal:
the true score under the random-table law is a sum of independent
bounded terms with mean $d(h(a)-h(b))$, and a wrong score has
exponential mean one. Also every local residual assignment on at most
$2^K+1$ sites has table-averaged probability within $o(1)$ of its
independent-group value, simultaneously: variance over labels is at
most $1/N_d$ and there are polynomially many such assignments for
fixed $K$. Use a union bound and choose a deterministic table with
both properties. A depth-$K$ tree uses at most $2^K-1$ possible
addresses across **all** its branches. Thus this local comparison is
uniform over the trees.

The joint entropy of the two residuals is at least
$\ln N_d+2dh(b)-o(d)$ by giving the error indicator and, on error, the
label to bound its posterior entropy. This is at least
$d(\ln2-\beta-o(1))$. Mix in mass $3\beta/\ln2$ of a uniform residual
pair to make the entropy strictly greater than $d\ln2$ for large $d$;
every risk changes by at most the mixture weight. Call this fixed law
$P$. Take $n=td$ with integer $t\to\infty$.

We need preservation of the local **law**, not just some errors.
Draw $2^n$ independent uniform translations of $2n$ bits. In an ideal
experiment translate a $P^{\otimes t}$ residual by one uniform index.
The expected TV of the resulting source marginal to uniform tends
to zero. Indeed delete residual atoms larger than $2^{-n}e^{-t\zeta}$
with $\zeta>0$ smaller than the block entropy surplus; deleted mass is
$o(1)$ by the variance bound for the sum of negative log masses.
For each fixed source value the remaining mixture mass has variance
at most $2^{-n}(2^{-n}e^{-t\zeta})2^{-2n}$ by independence of
translations. Summing standard deviations and restoring deleted mass
proves the claim. Fix good translations. Replace the marginal by the
uniform source and draw the index from its ideal posterior (arbitrary
at zero denominators). The joint TV changes by the same small amount.

For each source value independently draw this posterior index once
and freeze it as a deterministic encoder. For any *fixed* local set of
at most $2^K+1$ residual sites, the variances of all index-and-assignment
probabilities summed over their atoms are at most $2^{-2n}$:
each uniform source value contributes weight $2^{-2n}$ times a random
one-hot vector and the draws are independent. Expected summed absolute
deviation is at most $O_K(2^{-n/2})$ by Cauchy over at most
$2^{n+2^K+1}$ atoms. Summing over the polynomially many possible local
sets still gives $o(1)$. Hence choosing a different set for every
index is allowed, since the sum already controls all choices. The
preceding posterior replacement's joint TV is charged only once, not
once per set. The prescribed full-read average error, a single bounded
function, also has freezing variance at most $2^{-2n}$; choose a
deterministic draw with both properties.

Under the block product law, local patterns meet only boundedly many
blocks, so their TV error from independent groups is $O_K(\beta)+o_d(1)$
by successive replacement. In the ideal experiment the index is
independent of the residuals. The zero-read translation prediction has
error at most $a+O(\beta)+o_d(1)$ and full reading with label recovery
at most $b+O(\beta)+o_d(1)$. Thus on a diagonal in order
$t\to\infty,d\to\infty,\beta\downarrow0$, $g_n\to0$ and all depth
$\le K$ risk comparisons hold uniformly with vanishing error, allowing
policies to depend on the index, side and target.

**Deadline obstruction.** Fix $1\le C<4$. Use groups indexed
$j=2,\ldots,L$ in the evidence word, each of length $j$. Conditional
on $T$ the groups are independent; each has parity equal to a $p_j$
flip of $T$, uniform subject to that parity. Choose successively
$$
 r_j=\left(1+\prod_{h=2}^{j-1}(1-p_h)/p_h\right)^{-1},
 \qquad 0<p_j<r_j/(4L).
$$
Then $e_j\le p_j$ by reading that group. Any proper subset of a group
is fair independently of the label, and choices based on previous
answers add no likelihood after fixing the tape. Thus if no group of
length $\ge j$ is complete, conditional error is at least $r_j$.

For sufficiently large $L$ every path misses some deadline
$\lceil C(j+1)\rceil$ for completing a group of length at least $j$.
Otherwise let $s_i$ be the successive records for largest completed
length and $S_i=\sum_{h\le i}s_h$. Disjointness gives
$s_1\le3C+1$ and $S_{i+1}\le C(s_i+2)+1$ by taking $j=s_i+1$.
Fix $C<C'<4$. Once $s_i\ge(2C+1)/(C'-C)$,
$S_{i+1}\le C'(S_i-S_{i-1})$. The next ratio is at most $C'$, and
successive ratios then decrease by at least
$2\sqrt{C'}-C'>0$ since $u-C'(1-1/u)\ge2\sqrt{C'}-C'$.
All ratios exceed one, so the number of further steps is bounded.
Earlier records increase in integer steps, and the first value crossing
the threshold is bounded by the same deadline inequality. Thus the final
record cannot reach arbitrarily large $L$.

Mix the trees of all special targets and all auxiliary randomness into
a randomized evidence tree. Some common deadline $j$ has miss probability
at least $1/(L-1)$. Set $K=\lceil C(L+1)\rceil$ in the realization.
In the limiting comparison the special targets have fraction
$1/[2(m+1)]$. Every interruptible tree therefore has, at some such
deadline, error above $D_{j+1}$ by at least
$$
 \frac{ac\alpha}{m+1}
 \min_{2\le j\le L}\left(\frac{r_j}{L-1}-p_j\right)-o(1)>0
$$
eventually. This proves sharpness; $C<1$ is excluded by monotonicity.
The optimality of the factor concerns interruption, not joint optimality
of a single archive at all budgets. This simultaneous comparison is at every fixed
depth. It is not a bound on error conditional on the event that a
data-dependent interrupter selected that particular depth.

**AR10S (expected paid reads).** In the AR1K setting suppose a stopping
tree has a stopping time adapted to the free data, independent reader
coins and acquired transcript, with no uncharged external stopping
signal. Suppose it has mean reads $\bar k$ and
error $\le e_*-\gamma$ with $0<\gamma<e_*$. Put $s_0=\mathscr L/(2n)$.
For all sufficiently small $s_0>0$, at parameters sufficiently near
$(a,b)$ depending on $\gamma$,
$$
 \bar k\gtrsim_\gamma s_0^{-1}\ln(1/s_0).
$$
Indeed truncate after $l=\max(1,\lceil 2\bar k/\gamma\rceil)$ reads,
reporting any bit if still running. The error increases by at most
$\gamma/2$ by Markov. AR1K gives $l s_0\ge c_{\gamma/2}\ln(e l)$,
first $l\gtrsim_\gamma1/s_0$ and then the stated logarithm. Under
the original archive constraints AR4.1 gives $s_0\le\Lambda\varepsilon$
at $(a,b)$; the standalone wide blocks give the matching order for
fixed $0<\gamma<\delta_*$, including zero excess over $b$. A positive
price per read multiplies this unavoidable expected resource in an
additive decision objective. Merely changing the stopping rule to a
variable-depth one cannot remove this logarithm.

