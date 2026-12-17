# One structural bit: a sharp joint frontier between live reads and action addresses

**Main claim.** In the one-target \(q\)-group archive, with one noiseless *structural parity* reply, allowing some fixed error does not let the learner reach the separate read and address optima at the same time. Here we determine the whole leading-order joint frontier, including arbitrarily adaptive reading, and give a matching pointwise protocol.

Put \(N=q(q-1)\), \(g=q-1\), and let \(q\to\infty\). Permit at most
\[
 r=N-\lfloor \tau q\rfloor\quad\hbox{actual live-bit reads},\qquad
 A=N/2-\lfloor a q\rfloor\quad\hbox{addresses in the one parity action}
\]
for fixed \(\tau,a\ge0\). Describe the subset however the two parties prefer; packet bits are relaxed in this main theorem, not asserted to equal the number of addresses. The optimal worst-input success correlation, twice the probability of success minus one, satisfies
\[
 \rho_*(\tau,a)\ \longrightarrow\ \exp[-\Psi(\tau,a)] .
 \tag{1}
\]
For \(\tau=0\) use \(\Psi(0,a)=2a\); otherwise set \(k=a/\tau\) and use
\[
 \Psi(\tau,a)=
 \begin{cases}
   \tau ,& 0\le k\le 1/4,\\[2mm]
   a+\tau/2+\tau^2/(16a),&1/4\le k\le (1+\sqrt2)/4,\\[2mm]
   2a,& k\ge (1+\sqrt2)/4 .
 \end{cases}
 \tag{2}
\]
This limit controls the strict interiors for any fixed error; it does not assert finite attainment exactly on the boundary. At separate optima for error \(\varepsilon\), write \(T=-\ln(1-2\varepsilon)\). Taking both \(\tau=T\) and \(a=T/2\) requires exponent \(9T/8\), not \(T\). The optimal joint error there tends to \((1-e^{-9T/8})/2>\varepsilon\). Even free uploaded bits and all the unread values granted **after** the reply cannot undo that obstruction. It rules out jointly attaining all three marginal constants of the preceding result. We also record, with a narrower reading assumption, the sharp read–upload projection.

## 1. Model and sign convention

The reader has a fixed group parity \(m_0\); it can inspect entries of an arbitrary live vector \(x\in\{0,1\}^N\). The structure device knows \(S\subset[N]\) with \(|S|=g\) and on an addressed set \(U\) returns \(|U\cap S|\bmod 2\). The target is \(y=m_0\oplus\sum_{j\in S}x_j\pmod 2\). The latent pair \((x,S)\) can be arbitrary while the full stored parity vector is fixed, by completing the other erased bits appropriately. Group-slot identification is stipulated public. Neither the device nor its reply receives the actual \(x\), \(y\), or \(m_0\) as extra side information. One structural reply can be interleaved with actual reads; decisions may use private coins and observed live values. The address count is an actual number of indices in \(U\), not the number of uploaded bits. The guarantee is pointwise over each fixed \((x,S)\), with worst-case hard action and read budgets. Priors used in algebra below are only against such a guarantee. No direct or noisy target-bit sensor is part of this model.

Remove the known target sign \((-1)^{m_0}\), write \(\chi_x(S)=(-1)^{\sum_{j\in S}x_j}\), and let \(\chi_U(S)=(-1)^{|S\cap U|}\). Querying the zeros and accounting for the fixed parity of \(g\) is equivalent to using the complement of that query. Output may depend on the entire live transcript, chosen query and private local tape.

## 2. Parity of a small changed set

For a uniformly chosen \(j\)-subset of \(w\) positions, the expected parity sign on a difference set of size \(d\) is the normalised binary Krawtchouk value
\[
 K_{w,j}(d)=\binom wj^{-1}\sum_\ell (-1)^\ell\binom d\ell\binom{w-d}{j-\ell}.
\]
We use the rare-intersection limit for \(w=\Theta(q^2)\), \(d,j=O(q)\):
\[
 K_{w,j}(d)=\exp(-2jd/w)+o(1)
 \tag{3}
\]
uniformly when the hidden constants are fixed. It follows by expanding \((-1)^H=(1-2)^H\) for the hypergeometric count \(H\). A fixed factorial moment term converges to its exponential term, and terms are bounded by \(C^\ell/\ell!\) for a constant independent of \(d,j\) in this range. To control larger folded distances, generate the \(j\)-subset by selecting one entry from each of \(j\) disjoint uniform random coordinate pairs. The conditional sign expectation vanishes if there is any mixed pair. With \(e=\min(d,w-d)>2j\), each step has mixed probability at least \(2(e-2j)(w-e-2j)/w^2\). When \(j=\Theta(q)\), this bounds absolute parity correlation by an arbitrarily small constant uniformly for \(e\ge Cq\) as fixed \(C\) is chosen large. Complementing \(d\) changes only the factor \((-1)^j\).

For the converse a *tilted input* is useful. Let \(X\) be uniform over live strings with
\[
 w_s=N/2-\lfloor s q\rfloor,\quad w_\ell=N-w_s
\]
bits of its small and large classes, respectively. Fix \(0<\beta<1\). Choose \(J\sim\mathrm{Binomial}(g,\beta)\), independently of \(X\); let \(S\) contain \(J\) uniformly selected small-colour positions and \(g-J\) uniformly selected large-colour ones. The sets are selected after fixing \(X\), not after seeing algorithmic coins. The small-colour count must be random: prescribing \(J\) exactly would prescribe the target parity and make the prior useless. Under the chosen prior a constant output has correlation at most \(|1-2\beta|^g=o(1)\).

For any difference set \(D\) with \(d_s,d_\ell=O(q)\) in the two classes, (3) and the binomial generating function give
\[
  \mathbf E_S(-1)^{|D\cap S|}
  =\exp[-4(\beta d_s+(1-\beta)d_\ell)/q]+o(1),
 \tag{4}
\]
uniformly over this range. In detail, the binomial generating function of the leading terms is
\[
 \big[\beta e^{-2d_s/w_s}+(1-\beta)e^{-2d_\ell/w_\ell}\big]^g.
\]
If one folded class distance is \(>Cq\), use the random-pair bound on that class after binomial concentration makes both selected class sizes \(\Theta(q)\); make the result arbitrarily small by choosing \(C\) large. If both class distances are near an endpoint but only one is near its *far* endpoint, the same generating function has a minus sign attached to one exponential, because of the factor \((-1)^J\) or \((-1)^{g-J}\). Its absolute value tends to zero uniformly: its base tends to \(|1-2\beta|<1\). If both distances are near the far endpoints the global complement reduces to (4), up to a sign. Thus only neighborhoods of two whole-string orientations can produce a positive limiting absolute correlation. A size-constrained action optimized for a uniform \(S\) need not pass this tilted test.

## 3. Converse for adaptive reading, even with free reads after the reply

To give the reader more power, move to this game: it can first inspect exactly \(r\) live entries adaptively, then send a parity subset, then receives the reply and is *also* given all the remaining live values for free. Any original protocol is simulated by following its pre-reply prefix, padding that prefix to \(r\) if needed while ignoring the extra values for the initial query, and simulating its remaining decisions after the grant. The number of inspected positions before the query is therefore fixed and the address cap is unchanged. This relaxation is only for the converse.

Fix a reader tape. Prior to the sole structural response, its fresh-read values under the skewed input have exactly the law of draws without replacement, despite the choice of the next index depending on earlier values. A proof by induction is that conditional on a reached prefix the uninspected coordinates are a uniform slice of the required remaining colour counts: revelation of one specified coordinate reduces that slice to the next one. Consequently the \(t=N-r=\tau q+O(1)\) uninspected coordinates have \(t/2+o(q)\) small-colour entries with probability \(1-o(1)\); the mean is \(t w_s/N=t/2+O(1)\) and the variance is \(O(t)\). Conditional on a reached prefix and its query, the portion of the query among those coordinates is a fixed set of size \(wq\) for some \(0\le w\le\tau+o(1)\). Its corresponding colour count is hypergeometric on the residual slice. It is \(wq/2+o(q)\) with probability \(1-o(1)\), uniformly in the prefix/query when the first tail count is typical. For instance two deviations \(q^{2/3}\) satisfy these bounds by the variance estimate. These statements concern \(X\), whose marginal is not changed by sampling \(S\) subsequently. They do not require the device's reply on a given \(S\) to leave the tail distribution unchanged.

For a putative query orientation \(h\), its target colour has weight \(N/2+\sigma_h q+O(1)\), and tilted support weight \(\beta_h\). For the smaller colour use \((\sigma_s,\beta_s)=(-s,\beta)\); for the larger use \((s,1-\beta)\). Among observed positions there are \(N/2+(\sigma_h-\tau/2)q+o(q)\) in that colour. Including \(wq\) unread locations and respecting \(A\) forces at least
\[
 \big(\sigma_h+a-\tau/2+w\big)_+q-o(q)
\]
observed target-colour misses, even if extraneous observed addresses were also included. On the uninspected positions, the misses in that colour number \((\tau-w)q/2+o(q)\), and false includes in the opposite colour number \(wq/2+o(q)\). Thus the weighted distance intensity in (4), with the overall factor 2 removed, is at least
\[
 L(p,u;w)=p\tau+(1-2p)w+2p(u+w)_+,\quad
 p=\beta_h,\quad u=\sigma_h+a-\tau/2 .
 \tag{5}
\]
Its optimal orientation-specific lower bound is \(F(p,u)=\min_{0\le w\le\tau} L(p,u;w)\). The slope is \(1-2p\) before the kink and 1 after, so
\[
 F(p,u)=p\tau+2p u_+-(2p-1)_+\min(\tau,(-u)_+).
 \tag{6}
\]

After the grant, even knowing all \(X\) and its private tape cannot tell the reader more about the fixed \(S\) than its one parity bit in this game. Its Boolean output as a function of that bit is a constant, the replied sign, or its negation. Conditional on \(X\) and the chosen query, correlation under the tilted prior is at most the maximum absolute correlation of those options. Equations (4)–(6) bound it by
\[
 \exp\{-2\min(F(\beta,a-\tau/2-s),F(1-\beta,a-\tau/2+s))\}+o(1).
 \tag{7}
\]
For the far-case error in (4), one first chooses a fixed \(C\) to make its bound smaller than the positive displayed constant, then uses the compact-range estimates on near cases. The probabilities of exceptional live counts are \(o(1)\) uniformly over tapes. Inequality (7) holds for all adaptive policies with the stated hard caps. Note the freedom to use \(\beta\) in the proof only; the construction must work for all true support compositions without being given \(\beta\).

## 4. A matching randomized action without after-reads

The reader skips a uniform \(t\)-subset and actually reads its complement; it does not model the skipped values as actual observations. Estimate the signed skew from the sizes of the two observed classes, define the smaller observed class, and apply the scheme below. The asymptotic analysis uses true skew \(s\) of a fixed \(x\). For bounded \(s\), the estimate is \(s+o(1)\) with probability \(1-o(1)\), uniformly over all feasible \(x\), by the tail-count hypergeometric estimate. If the true smaller class is mislabeled, its skew is \(o(1)\) on this event. The scheme depends continuously on the estimated counts in all payoffs used below; the two orientations at zero skew are exchangeable, or a fair tie choice achieves this exactly.

If \(s\ge a\), choose the smaller colour and give the unknown values independent fair guesses. The action on the approximate colour may exceed the cap by \(o(q)\) on a high probability event; uniform deletions fix the cap. To see this also for very large skew, the mean size estimated with the true smaller colour is
\(N/2-sq(1-t/N)\le N/2-aq+O(1)\);
variance is \(O(t)\). If there is excess, the provisional set has size \(\Theta(N)\); deleting \(o(q)\) positions uniformly hits a support of size \(g\) with probability \(o(1)\). Tail events may be assigned any valid action, and estimated skew near \(a\) gives the same limiting bound as the other branch. Before any cap correction, every fixed input has correlation \(\binom{N-t}g/\binom Ng=e^{-\tau}+o(1)\), because a skipped true mate makes the guessed parity fair. This gives at least correlation \(e^{-\tau}-o(1)\). The same argument covers \(s\) unbounded on the \(q\)-scale.

For \(0\le s\le a\), use a mixture of the following two ordinary parity actions. Each includes its chosen observed colour plus a uniformly selected subset of uninspected locations, then uniformly deletes as many observed locations of that colour as required by the cap.
* Small orientation: guess \(w_s' q\) uninspected locations as containing that colour, with \(w_s'=(\tau/2-a+s)_+\) (here \(w_s'\le\tau/2\)).
* Large orientation: set the guessed count to zero. Interpret either original colour correctly by the known parity of \(g\).

Use the estimated \(s\) in practice, clamped to the relevant interval, and integer rounding; a conservative \(o(q)\) trimming/fallback ensures hard budgets. For bounded skew, conditional on read counts the uniform guess and deletion counts concentrate so that the intended class differences attain their lower geometry in (5) to \(o(q)\). More explicitly, guessed count from either true colour is approximately half the total guessed; the earlier observed misses are just the forced deletions. For fixed \(x,S\) with \(J/g=\beta\) small-colour mates, the randomness of the action is invariant under permutations within the two true colours. Conditional on the pair of resulting mismatch counts in the two colours and on the chosen orientation, the difference sets are uniform over the corresponding Cartesian product. Thus their parity correlation is the product of the two Krawtchouk values from (3), including the correct orientation sign. This is a pointwise calculation over the reader's coins, not an assumption that the unknown \(S\) is random in the upper bound.

Define the two affine intensities
\[
 \lambda_s(\beta)=L(\beta,a-\tau/2-s;w_s'),\qquad
 \lambda_\ell(\beta)=L(1-\beta,a-\tau/2+s;0).
\]
The first is increasing (nondecreasing), the second decreasing, and they intersect at some \(\beta_*\in[1/2,1]\). Indeed at \(\beta=1/2\) the small one is no larger than the large one, and at \(\beta=1\) the large one is zero. At this intersection they are exactly the minima in (6): \(\beta_*\ge1/2\) prefers the first kink and \(1-\beta_*\le1/2\) prefers zero guesses. If the small slope is \(u\ge0\) and the large slope is \(-v<0\), choose respectively probabilities \(p=v/(u+v)\) and \(1-p\). The expected intensity of the mixture is then identically their common intersection value \(\lambda_*\) for **all** \(\beta\). By convexity its actual correlation is
\[
 p\,e^{-2\lambda_s(\beta)}+(1-p)e^{-2\lambda_\ell(\beta)}+o(1)
 \ \ge\ e^{-2\lambda_*}-o(1)
\]
uniformly over all fixed inputs in this skew range. This also explains why just committing to the smaller colour is generally suboptimal. Uniformity follows from (3), the bounded range of skew, the uniformly small hypergeometric exceptional probabilities, and bounded/continuous coefficients in the two linear actions and their mixture. At \(s=a\) the small action has zero slope in \(\beta\), \(\lambda_s=\tau/2\), so its limit agrees with the fair-guess branch; a small estimation error near that switch is harmless. The upper strategy needs no reads after the response.

## 5. Solving the remaining scalar problem

For \(\tau>0\), rescale \(k=a/\tau\) and \(x=s/\tau\in[0,k]\). Skews beyond this interval have the fair-guess correlation above; the adversary already obtains its exponent \(\tau\) at \(s=a\). For \(\beta\ge1/2\), the maximum possible lower witness in (7) for this \(s\) is the intersection value just used, since one orientation increases with \(\beta\) and the other decreases. For \(\beta<1/2\) the small-side minimum cannot exceed its value at \(1/2\): in this range \(F(\beta,a-\tau/2-s)=\beta[\tau+2(a-\tau/2-s)_+]\). Hence no stronger tilted choice is lost. If the intersection is at an endpoint, take the corresponding prior by approaching that endpoint from \(0<\beta<1\).

For the three possible regions of \(x\), the common value normalised by \(\tau\) is:
* \(k+x\le1/2\): value \(1/2\).
* \(k-x\ge1/2\): value \(k-x^2/k\), never greater than \(k\).
* \(k-x<1/2<k+x\): value
\[
 \frac{(k+x)(k-x+1/2)}{2k}
 =k/2+1/4+\frac{x/2-x^2}{2k}.
\]
These follow immediately by equalising the two affine functions; for the last region their slopes have opposite signs even at the boundary \(x=k\). The last expression peaks at \(x=1/4\) when that value lies in the region. It beats the two baselines \(1/2,k\) exactly for \(1/4<k<(1+\sqrt2)/4\). When \(k\ge3/4\) its constrained maximum has \(x\ge k-1/2\ge1/4\) and is at the left boundary, already beaten by \(k\). For \(k\le1/4\) the third region is empty. Maximising and multiplying by \(2\tau\) proves (1)–(2). With \(\tau=0\), (3) and the one-address-axis result from round 8 apply directly; the same value is the right limit of (2).

**Visible incompatibility.** For \(a=\tau/2\), choose \(s=\tau/4,\beta_*=5/8\). The optimiser guesses \(\tau q/4\) unread addresses when using the smaller colour and zero with the larger; the mixture probability of the smaller action is \(3/4\). Each intensity at that fixed tilted test is \(9\tau/16\), hence exponent \(9\tau/8\). In contrast a balanced input and a uniform support cannot in general see this gap. The asymmetry of data prevalence at scale \(q\), together with a bias in where the late query looks, makes reading and action width jointly costly even though both separate deficits are small relative to \(N\).

## 6. A separate read–upload projection for masks not selected from data

For orientation, there is also a sharp upload statement for the following **restricted** pre-reply read class. The private coin tape chooses a read mask of size \(\le N-\tau q+o(q)\) independently of live values, and the procedure actually reads those positions before choosing its sole descriptor. Its hardware can compute any one structure predicate. Post-reply reads may be fully granted in the converse. If the upload saves \(\sigma q\log_2q+o(q\log q)\) bits relative to \(N\), \(\sigma\ge0\), the optimal correlation in this two-axis projection tends to
\[
  \exp[-\tau-2\sigma].
 \tag{8}
\]
This statement does not assert the same upload law for a mask chosen adaptively from read values, and does not simultaneously optimise actual addresses.

Sketch with the necessary quantitative step: take uniform independent \(X,S\); condition on the independent mask \(R\) (it may even be supplied at no cost to the device in this lower bound). The Fourier argument from round 8 bounds all \(S\cap R^c\ne\varnothing\) contribution by \(2\sqrt{g/N}\): each nonempty exact intersection has probability at most \(g/N\), and the two post-reply output functions satisfy Parseval on the uniform unseen values. The remaining case has probability \(\binom{|R|}g/\binom Ng\), with uniform \(X_R\) and uniform \(g\)-sets within \(R\). For any fixed response bias on those sets, the even moment of its correlation with \(X_R\) is dominated by the all-plus Krawtchouk moment. For \(|R|=N-O(q)\) the same three-distance bounds give sum \(\exp[o(q\ln q)]\) at moment order \(2\lceil(1+\kappa)q\ln q/4\rceil\), uniformly for the bounded deficit. If \(|R|\) is substantially below \(N-Cq\), its empty-intersection term is already at most \(e^{-C}\); then take \(C\) large. A union bound over at most \(2^b\) possible response biases in the bounded-deficit masks shows that any threshold strictly above \(e^{-2\sigma}\) is exceeded by a vanishing fraction of \(X_R\) (let \(\kappa>0\) be sufficiently small before the limit). Including constants costs one extra response type. Hence the empty contribution is at most \(e^{-\tau-2\sigma}+o(1)\).

For the private-coin protocol, skip a uniform mask, guess its values fairly, and use a fixed list of codewords with a nearby radius \(\sigma q+o(q)\) around the resulting approximation. A list with \(\Theta(Nq)\) expected entries per ball, obtained as in the round 8 covering argument, can be fixed so that for every approximate \(x\) and every \(S\) the signed correlation of a uniformly chosen nearby entry is within \(o(1)\) of the ball's uniform correlation. This is the two-sided binomial concentration and union bound; the slightly oversized polynomial factor keeps its bit overhead \(O(\log q)\). A uniform ball in this regime is concentrated on its outer shell, so (3) makes that correlation \(e^{-2\sigma}+o(1)\). Upload the chosen index, not the mask or an uncharged random seed; the device returns the codeword parity on \(S\). Since approximation by fair guesses has true correlation exactly the mask-avoidance probability, and the codeword correlation approximation is *two-sided and uniform*, multiplying then averaging gives (8). The large fixed public codebook's compute and storage are not part of that bit projection.

## 7. Reproducibility and scope

**JOINT_PREDICTIONS.md** was written ahead of the verifier. Replay:
~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 joint_audit.py > replay.json
cmp joint_audit.json replay.json
lean -t 0 JointFront.lean
~~~
The standard-library audit checks 11,544 rational local fronts, compares two literal support games to their exact colour-count reduction, verifies four synthetic distance profiles (including a mixed-folded negative control), and evaluates a finite pointwise controller. At \(q=256\) the two optimised profiles of the explicit witness give tilted correlation about 0.32169 and 0.32350, versus limiting \(e^{-9/8}\approx0.32465\); the zero-guess small profile gives 0.28317. The strong granted-read prior game returns different finite values; it is not fitted in the proof. The direct \(q=3\) rounded controller reaches worst pointwise error \(7/18\), which is not asserted optimal. Lean 4.19.0 checks the five integer-scaled local steps of the explicit incompatibility (the two minima, their attainment, exact mixture cancellation, and strict exponent gap), not the asymptotic proof.

The result is for one structural parity reply, exact reads of other synthetic coordinates, and a fixed group parity archive; it does not claim a joint five-resource law, noisy RF reception, or a rule for interventions that report an actual missing bit. The leading constants on the packet axis under general adaptive masks remain open beyond the projected incompatibility and the nonadaptive projection above. The hypergeometric and Krawtchouk identities are classical; the claim here concerns their combination with adaptive read/address geometry and the matching joint frontier.

