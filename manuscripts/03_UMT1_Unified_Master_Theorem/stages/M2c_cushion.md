## Theorem II-B. A four-way law with a computable cushion

The universal claim ruled out by ED0 has a useful replacement. It is the **conditional entropy available to an edit**, not the nominal size of a parameter table, that competes with local readability. We give an exact boundary to first order in label rate, finite-length converse and construction of matching order above that boundary, and strict positivity criteria. The decoder, stopping rule and edit use the same record. In the converse the encoder is entirely unrestricted: there is no assumption that it allocates a separate field to the correction.

### FW1. The experiment

Use the independent fair banks of AR1, here denoted by $S=(X^n,Y^n)$. In addition the archive-time source contains $n$ independent fair signs $Z^n$, independent of $S$. They are directions of calibration of the old decisions. $M$ is one joint label of rate $r=\ln|\mathcal M|/n$ per pair of positions, public tape $R$ as in M1, $W=(R,M)$. At a uniformly selected position $i$ and erased side:

1. The **frozen service** estimates the erased bit from $W$ and at most $k$ adaptive survivor-bit probes. The zero-read and full-read Bayes errors of the same archive satisfy $D_0\le p,D_n\le q$, and the deployed error $D_{\rm dec}\le b+\tau$. Use
$$
 p=a+\xi,\qquad q=b+\min(\xi,\tau),\qquad \xi,\tau\ge0.
$$
These are exactly the endpoint constraints at $g_n\le\xi$ together with the implied full-read improvement. A predictor with access to the whole survivor can simulate the deployed bit reader. Its optimal action need not be the deployed action. The constants $a,b,e_*,\delta_*$ are from AR1.
2. The **calibration service** sees the actual first transcript including its signed vote $B_i\in\{-1,1\}$. Before seeing a new request it makes a protected prediction of $Z_i$. No other survivor data may be acquired. It may read up to $\ell$ of $d\ge2$ new signs $Y'_1,\ldots,Y'_d$, each at most once, drawn freshly according to
$$
 P(y'|Z_i=z)=2^{-d}(1+\beta z\prod_j y'_j),\qquad 0<\beta<1.
 \tag{FW1}
$$
These signs are not available at encoding or to the original bit reader. The two hard caps give total budget $K=k+\min(\ell,d)$. They are deterministic allocations, fixed independently of the tape and held constant for all runs. There is no public lottery over caps and no reallocation of unused probes. The bank tree can depend on everything in the label, not on the future panel. This ordering formalizes preservation of a service that must run even before the panel arrives.
3. The protected calibration prediction minimizes bit error plus paid reads. For $0<t<\beta$ put $w=(\beta-t)/2$ and pay $w/d$ per sign in risk units. The target mean paid loss is $D$. Specify an $H$-step test: optimize through the next $\min(H,\text{remaining budget})$ signs with a forced terminal answer there and repeat on actual histories. At $H=0$ stop. It must be sound for the **true remaining** paid problem almost surely for the law of reached records at each depth, using regular conditional kernels; for finite records this means every positive-mass history. All actually accessible context is included. Ties may choose either maximizing action. We use a matched information certificate below. This is a precise restriction on lookahead, not a lower bound against a solver given an extra analytic joint-policy witness.
4. After deployment a new polarity $y=\pm1$ is requested, not the truth $Z_i$. The revised score beside the old vote should approximate $y B_i Z_i$. No new observations are made. At each final transcript the allowed response is $y B_i v$, $v=A u$, $Hu=0$ in the notation of ED1 (here the protection matrix is distinct from the horizon $H$). Use a **scalar** target row $A$; $\|u\|\le\rho_{\rm edit}$ per transcript, equivalently one common table with maximum row norm. A structurally frozen branch preserves the entire old tree, vote and protected outputs, including bytes if required. The worst over the two requests of the mean squared error must be $\le T$. Thus the accessible scalar interval after harmless clipping is $[-\lambda,\lambda]$ with
$$
 \lambda=\min(1,\rho_{\rm edit}\sigma)
$$
by ED1. This is a table **indexed by accessible transcripts**, not by unobserved $Z_i$. More restrictive architectures inherit the converse if each response has this bound; they need not inherit the construction.

This is also a pathwise $G$-invariant model. For $C_M$ ($M\ge2$) or $U(1)$ any stored or probed sign may be presented as a cell $(u,u z)$ with $z$ one of two distinct group elements, group acting by common multiplication, $u$ drawn independently of all source variables. The invariant relative product recovers the sign. If the encoder can use a bank or archive presentation tape $U$, assume $(R,U)$ jointly independent of $(S,Z^n)$. For the bank converse use $R^+=(R,U)$ and $W^+=(R^+,M)$, including everything needed to simulate its presentation. Fresh independent reader coins need no such exposure. Conditional on the entire initial experiment (including the signs $Z^n$, label, transcripts and initial tapes), the new panel and any presentation marks have joint law $P_\beta(y'|Z_i)P_{U'}(du')$ with fresh independent marks, not keys shared with the encoder. Stopping and editing refer to the **actual** accessible context, not a background enlarged for a converse. For an absolute frame task add the explicit ports of EQ5–EQ6 instead.

Let $\Phi(x)=\ln2-h((1+x)/2)$ for $-1\le x\le1$. Then $\Phi'(x)=\operatorname{atanh}x=\tfrac12\ln((1+x)/(1-x))$ and $\Phi''(x)=1/(1-x^2)$ inside. The panel has conditional total correlation exactly
$$
 \delta=\Phi(\beta)
$$
given $Z_i$ and the pre-panel record: all single signs are uniform, and the full row has KL $\Phi(\beta)$ from uniform by its two parity masses. Every strict subpanel is uniform, independent of the target. Thus single-column diameter is zero even when the full sign is useful. A bound on $\delta$ alone does **not** assert that the panel has (FW1); here the equality specifies a family attaining that budget.


### FW2. The posterior menu and a sound information certificate

Let $m=|E[Z_i|\text{pre-panel record}]|$. Denote stopping by mode $0$ and reading the full panel by $1$. Define conditional paid losses $d_j(m)$ and minimal edit distortions $e_j(m)$ by
$$
\begin{aligned}
 d_0(m)&=(1-m)/2, & d_1(m)&=(1-t)/2\quad(0\le m\le t),\\
 \psi(x)&=1-x^2+(|x|-\lambda)_+^2,& e_0(m)&=\psi(m),\\
 e_1(m)&=\sum_{\nu=\pm1}\frac{1+\nu\beta m}{2}
                 \psi\left(\frac{m+\nu\beta}{1+\nu\beta m}\right).
\end{aligned} \tag{FW2}
$$
The closed menu $\mathcal A_{\ell H}$ of sound pairs $(m,j)$ is
$$
 \begin{array}{c|c|c}
 & j=0& j=1\\ \hline
 \ell<d & [0,1]&\varnothing\\
 \ell\ge d,\ H<d &[t,1]&\varnothing\\
 \ell\ge d,\ H\ge d &[t,1]&[0,t].
 \end{array} \tag{FW2a}
$$
In particular a limited *ability* to read is not the same as a short test for whether to read.

**Proof.** The only informative statistic of a full panel is its product, a binary symmetric measurement of correlation $\beta$. Orient the prior to have mean $m$. Bayes' rule gives the two conditional means in (FW2), whose expected absolute value is $(|m+\beta|+|m-\beta|)/2=\max(m,\beta)$. The full gross reduction is $(\beta-m)_+/2$. Until the last sign the posterior is unchanged and all orders are equivalent after a known sign flip. Positive costs make a strict partial read worse than stopping; backward induction gives the best of immediate stop and completion. With $r'$ signs left and enough budget, completion is strictly profitable precisely at $m<t_{r'}=\beta-2r'w/d$. At a root tie, having paid one sign makes the remaining completion strictly profitable. A truncated test cannot begin with fewer than $d$ steps of lookahead. This proves the menu. Given any posterior signed mean $x$, minimizing $1-2vx+v^2$ over the interval clips $x$ and gives $\psi(x)$. ED1 implements the clipped responses for both requests. Thus the *same* transcript determines both loss terms.

The full information gain in nats at any unfinished prefix is
$$
 J(m)=\Phi(\beta)-\Phi(\beta m).
$$
Indeed the remaining product has entropy $h((1+\beta m)/2)$ and conditional entropy $h((1+\beta)/2)$, with the other remaining signs independent uniforms after the change to product coordinates. Set $C_0=0$, $C_{r'}=J(t_{r'})$ for $1\le r'\le d$ and charge $C_{r'}-C_{r'-1}$ nats for the next sign. These charges are strictly positive, since $J$ is strictly decreasing on $[0,1]$. Comparing $J(m)$ to remaining price $C_{r'}$ gives exactly the same stop and continue sets, including ties, as the paid bit loss. With too few remaining reads both criteria stop. Hence an exact lookahead information certificate works **with these prices**. We have not converted nats to classification units by a constant. $\square$

### FW3. The computable correction rate and its dual

Define, in nats per position,
$$
 \mathsf R_{\ell H}(D,T;\lambda)
   =\min_\mu\left\{\int\Phi(m)\,d\mu:
     \int d_j(m)\,d\mu\le D,\quad\int e_j(m)\,d\mu\le T\right\},
 \quad \mu\in\mathcal P(\mathcal A_{\ell H}).
 \tag{FW3}
$$
An empty minimum means $+\infty$. Assume $D\ge0$ and $T\ge(1-\lambda)^2$ so $(1,0)$ is feasible. Neither tolerance can be reduced below these endpoints. Only **three** atoms are needed. Equivalently
$$
 \mathsf R_{\ell H}
 =\sup_{\alpha,\chi\ge0}
 \min_{(m,j)\in\mathcal A_{\ell H}}
 [\Phi(m)+\alpha(d_j(m)-D)+\chi(e_j(m)-T)] . \tag{FW3a}
$$
Indeed M2 gives compactness of the convex hull in three coordinates. Preserve mass and the two attained constraints while reducing a four-atom optimum along a dependence; the objective cannot decrease and both small perturbation signs are possible, so the objective stays fixed. For duality take the upward extension of that hull, separate $(D,T,\mathsf R_{\ell H}-\epsilon)$ from it, and note that the nonnegative cost coefficient on the rate must be positive by comparison with the optimum. Normalize and let $\epsilon\downarrow0$. The reverse inequality is integration. If $D>0$, $T>(1-\lambda)^2$, evaluating the dual at the exact-record atom bounds the nonnegative multipliers of any nonnegative dual value by
$$
 \alpha D+\chi[T-(1-\lambda)^2]\le\ln2 .
$$
Thus there is a maximizing pair. At $D=0$ only $m=1$ works; at $T=(1-\lambda)^2$ and $\lambda>0$ the same holds because $\beta<1$. If $\lambda=0$, edit distortion is identically one, and the feasible edit constraint can be dropped.

These formulas are computable to arbitrary accuracy for computable parameters in the indicated strict regimes, with threshold equalities handled as the stated cases. For example, grid each closed menu interval including its endpoints, and grid the bounded multiplier rectangle. The inner functions are uniformly continuous: $|\Phi(x)-\Phi(y)|\le h(|x-y|/2)$ by the binary entropy increment bound (concavity and symmetry), $d_j$ is $1/2$-Lipschitz within a mode, and $e_j$ is at most $2$-Lipschitz there. For the last assertion use the infimum over fixed clipped predictions of expectations of a loss in $[0,4]$ under two priors of TV $|x-y|/2$, with a fixed observation channel. A multiplier mesh of size $s$ changes each affine value by at most $s(1+D+4+T)$. These moduli give two-sided enclosures, not a reliance on floating-point optimization. Boundary cases are supplied promises, not an algorithm for equality of computable reals. For example at $T=(1-\lambda)^2$, $D=1/2$ the full-menu value jumps from zero at $\lambda=0$ to $\ln2$ for every $\lambda>0$. The constructions below are existential given optimal atoms. With strict headroom, inner rational tolerances and a positive exact-record reserve permit searching for integer tables satisfying strict inequalities without deciding real equality.


### FW4. The coupled converse, including failed certificates

Define the two-bank entropy rate and the residual rate
$$
 r_{\rm pair}(p,q)=2\ln2-h(p)-h(q),\qquad
 s=r-r_{\rm pair}(p,q)-\mathsf R_{\ell H}(D,T;\lambda).
$$
For $0<\gamma<\delta_*$, all sufficiently small $\xi\ge0$ depending on $\gamma$, $0\le\tau\le\delta_*-\gamma$, **every** length $n$ and **every** joint architecture satisfying FW1–FW2, put $k_0=\min(n,\max(1,k))$. Then
$$
 \boxed{\qquad
 s\ \ge\ \frac{\mathscr L}{2n}
       +h'(p)(p-D_0)+h'(q)(q-D_n)
 \ \ge\ c_\gamma\frac{\ln(e k_0)}{k_0}.
 \qquad} \tag{FW4}
$$
Here $\mathscr L$ is exactly the four KL costs of AR1K at $(p,q)$ on the bank residuals. **Exposure convention for FW4–FW4b:** in a marked implementation use $R^+,W^+$ above in all bank and entropy formulas, including $H(M|S,R^+)$, and use the corresponding Bayes errors $D_0^+,D_n^+$ and costs $\mathscr L^+$. We suppress the superscripts in the proof. The same deployed reader is simulable with unchanged cost. Since $D_j^+\le D_j$, using the original errors with $\mathscr L^+$ weakens the final lower bound. Do not mix original and exposed contexts in an identity or change the actual calibration posterior. The scalar entropy bound (the first inequality) holds whenever $0<p,q<1/2$ without a noncritical-band requirement. The last bound uses unrestricted overlapping trees; it is not derived by treating the survivor as a product. Below we give an explicit finite construction matching its order.

There is a quantitative version for devices which miss their specification. Write $\bar D,\bar T$ for their actual paid calibration loss and squared edit error (use the worse request), and $P_{\rm bad}$ for the probability of a pre-panel case whose behavior is not a sound mode of FW2, including violation of the specified test. A random choice of modes visible to the reader can be split into cases using independent coins. More generally count a record as bad if its conditional policy is not a mixture of those modes with the stated actions. Edits are required to respect the response bound and information restriction; a violating edit is already a failure of the protected architecture. At any dual maximizer in FW3a,
$$
\begin{aligned}
 r-r_{\rm pair}-\mathsf R_{\ell H}
 &+\alpha(\bar D-D)+\chi(\bar T-T)\\
 &+(\mathsf R_{\ell H}+\alpha D+\chi T)P_{\rm bad}\\
 &\ \ge\ \frac{\mathscr L}{2n}
     +h'(p)(p-D_0)+h'(q)(q-D_n).
\end{aligned} \tag{FW4a}
$$
Without attainment use any dual pair and its lower value in place of $\mathsf R_{\ell H}$. If the $H<d\le\ell$ rule is run literally with Bayes predictions, every bad case here is a **strictly premature stop** at $m<t$. The bound counts probability, not the number of off-path histories. The parameters $\delta=\Phi(\beta)$, $\lambda=\min(1,\rho_{\rm edit}\sigma)$ and the two read caps all enter the same inequality.

**Proof.** Keep the full joint label; there is no decoupling assumption. For each $i$ and side, the calibration pre-panel record $V_i$ is a randomized function of $(S,M,R)$ and the public question, with any reader randomness independent conditional on the declared inputs. In particular the complete banks can be given to a *converse* without giving their contents to the stopping rule. By the independence of the calibration signs and conditional subadditivity,
$$
\begin{aligned}
 H(M|S,R)
 &\ge I(Z^n;M|S,R)\\
 &\ge\sum_i I(Z_i;M,S,R)
 \ \ge\ \sum_i I(Z_i;V_i)
 \ = n E\Phi(m).
\end{aligned} \tag{FW4b}
$$
Here $V_i$ includes the independently randomized side and the equality averages over the uniform index; $H(Z_i)=\ln2$. This is precisely the posterior cost in FW3. On each good case $\Phi(m)+\alpha d_j+\chi e_j\ge\mathsf R_{\ell H}+\alpha D+\chi T$. Actual protected policies cannot have smaller optimal losses for the specified mode. Use the same request, say $+1$, to lower-bound the worst edit loss on average. On other cases the uncentered terms are nonnegative; the last loss is even at least $(1-\lambda)^2$. Thus the bad-mass coefficient in FW4a can also be reduced by $\chi(1-\lambda)^2$. Integration gives the required lower bound on $H(M|S,R)/n$, with the bad mass subtracted.

On the primary side,
$$
 H(S|W)=2n\ln2-H(M|R)+H(M|S,R)\ge 2n\ln2-nr+H(M|S,R).
$$
The two marginal cross entropies about the zero-read predictions sum to $2n[h(p)+h'(p)(D_0-p)]$ and the conditional ones about the full predictions sum to $2n[h(q)+h'(q)(D_n-q)]$. By two entropy chain rules,
$$
 \frac{\mathscr L}{2n}=h(p)+h(q)+h'(p)(D_0-p)+h'(q)(D_n-q)-H(S|W)/n.
$$
Substitution proves FW4a and the first bound in FW4. This is why charging the edit and charging the tree by two separate cardinality estimates and then taking their maximum would lose information. Lastly AR1K applies to this **same** background and decoder at the moving reference $(p,q)$, because $D_{\rm dec}\le e_*-\gamma$. Extra independent reader coins can be included for that lemma without changing the KL. This proves the second inequality. $\square$

**FW4r (failures at boundary parameters).** Without dual attainment we also have
$$
 r-r_{\rm pair}-\mathsf R_{\ell H}(\bar D,\bar T;\lambda)
    +(\ln 2)P_{\rm bad}
 \ \ge\ \mathscr L/(2n)+h'(p)(p-D_0)+h'(q)(q-D_n).
 \tag{FW4r}
$$
Indeed replace each bad record **in the relaxation only** by $(1,0)$, whose losses are no greater than the actual ones and whose extra information charge is at most $\ln 2$. On good records use their modes, whose minimal errors are simultaneous lower bounds. FW4b and the same chain rule apply. In particular when both targets hold, $(\ln 2)P_{\rm bad}\ge -s+c_\gamma\ln(e k_0)/k_0$ including at nonattained dual endpoints. The coefficient need not be sharp; see FW8.

A direct consequence at fixed $r=\ln2+u$ is
$$
 u+h(a+\xi)-h(a)+h(b+\min(\xi,\tau))-h(b)
 \ \ge\ \mathsf R_{\ell H}+c_\gamma\frac{\ln(e k_0)}{k_0}.
 \tag{FW4c}
$$
In particular $u+\Lambda\xi$ bounds the left side from above. At $u=0,\tau=0$ its leading allowance is $h'(a)\xi$, not $\Lambda\xi$. The finite-length charge is at least $c_\gamma\ln(e n)/n$ since $\ln(e x)/x$ decreases for $x\ge1$. This order bound does not claim the sharp AR2 coefficient for the larger experiment.


### FW5. Finite construction I: two banks at independently chosen endpoints

For all $(p,q)$ in a fixed small closed neighborhood of $(a,b)$ and all sufficiently large $k_0\le n$, there is a deterministic archive of the two banks at rate
$$
 r_{\rm pair}(p,q)+O(\ln(e k_0)/k_0)
$$
or less, with $D_0\le p$, and error $\le q$ at depth $k_0$. The constants are uniform there. We give a self-contained construction that does not need equality in any leading-constant conjecture.

Use a block of length $l$. Choose $q'=q-2/l,\ p'=p-3/l$ and $c=\lfloor l(p'-q')/(1-2q')\rfloor$. A center is a binary word of weight $c$. A satellite flips exactly $\lfloor cq'\rfloor$ ones to zero and $\lfloor(l-c)q'\rfloor$ zeros to one. Its distance is at most $lq$ and its common weight is at most $lp$: before flip-count rounding the weight is $lq'+c(1-2q')\le lp'$, and rounding changes it by at most one. Write $V$ for the number of satellites of one center and $U$ for the number of words of that common weight. The type bound in M4 gives
$$
 \ln V=l h(q)+O(\ln l),\qquad
 \ln U=l h(p)+O(\ln l)
$$
uniformly: both center counts grow linearly, and all interior parameters shift by $O(1/l)$ with entropy derivatives bounded. By permutation symmetry any word of the satellite type belongs to a uniform random center's list with probability $V/U$.

Draw $N=\lfloor U/(4V)\rfloor$ centers independently, positive and exponentially many for large $l$ since $h(p)>h(q)$. For each sampled center, look at all its $V^2$ ordered satellite pairs. Conditional on this center, for either member the probability of a second center index containing it is at most $(N-1)V/U$. Thus the expected total number of pairs for which **both** members have unique center index is at least $NV^2/2$. Such pairs cannot be counted twice. Freeze a list with at least this many and denote its good set by $\mathcal G$. On this set the zero-read predictors are zero; from either word **alone** we can find the common center and predict the other within distance $lq$.

Each uniform translation by XOR of a pair of $l$-words hits a given input from $\mathcal G$ with probability $|\mathcal G|/4^l$. Take $\lceil(1+l\ln4)4^l/|\mathcal G|\rceil$ independent translations. Expected uncovered count is at most $e^{-1}$, so some list covers every input. Store the first covering index, undo the known translation on the survivor, apply the rule on $\mathcal G$, and restore the target translation. The log count is at most $l r_{\rm pair}+O(\ln l)$. Both decoder guarantees hold as within-word fractions. This is a finite coding algorithm: lists can be selected by lexicographic search and cardinality tests; no efficient search claim is made.

Partition the banks into $\lceil n/k_0\rceil$ corresponding blocks of lengths differing by at most one. They are at most $k_0$ and at least $\lfloor k_0/2\rfloor$. Store the tuple of indices. Probe only the target block. Summing log counts proves FW5. In particular the unrestricted full-read two-bank asymptotic rate at these endpoints alone really is $r_{\rm pair}$ by the entropy calculation in FW4, not merely its tangent-plane lower bound.


### FW6. Finite construction II: posterior control at every label

An ordinary rate-distortion cover is **not** enough for a stopping theorem. A fitted center can be accurate on average while a rare label has the wrong actual posterior, invalidating the certificate. The following balancing lemma prevents that failure.

**Balanced shells.** For length $l$ and integer $j$ with $j/l$ in a fixed closed subinterval of $(0,1)$, all large $l$ admit a deterministic partition of the uniform sign cube into at most
$$
 \left\lceil l^8 2^l/\binom lj\right\rceil
$$
labeled cells with centers. Every member is at Hamming distance $j$ from its cell center. For every cell and every coordinate the conditional mismatch probability differs from $j/l$ by at most $10/l^2$.

**Proof.** We use the elementary concentration inequality for a sum of independent indicators of mean $a$:
$$
 P(|N-a|\ge ua)\le 2e^{-a u^2/3}\qquad (0<u<1,\ a>0).
$$
Indeed $E e^{sN}\le\exp(a(e^s-1))$ by $1+x\le e^x$; testing at $s=\ln(1\pm u)$ gives exponents $-a[(1\pm u)\ln(1\pm u)\mp u]$. For the lower tail integrate $-\ln(1-u)\ge u$; for the upper integrate $\ln(1+u)\ge u-u^2/2$ to get the bound.

Let $V=\binom lj$, $N$ the stated number of independent uniformly sampled centers and $a=NV/2^l\in[l^8,l^8+1]$. Each word has incidence count in $[(1-u)a,(1+u)a]$ with $u=l^{-2}$ simultaneously for all words on some list: union bound $2^{l+1}\exp(-l^4/3)<1$ for large $l$. Fix it, and independently for each word choose one incident center index uniformly. The expected size of each cell lies between $V/((1+u)a)$ and $V/((1-u)a)$; the bounds for the expected mismatch count at each coordinate are these endpoints times $j/l$, since $\binom{l-1}{j-1}=Vj/l$. These expectations are exponentially large by the type bound. The same inequality and a union bound over at most $N(l+1)$ counts give simultaneous relative error at most $u$ with positive probability. Their ratios differ from $j/l$ by at most $((1+u)/(1-u))^2-1\le10u$ for large $l$. Fix such an assignment. It is now deterministic and all cells are nonempty. $\square$


**Calibration code.** For fixed feasible parameters of FW3, for all large $n$ there is a deterministic code of rate at most $\mathsf R_{\ell H}+O(\ln(e n)/n)$ with the two actual loss inequalities satisfied, sound at **every** reached record. The constant may depend on the fixed parameters. In particular there are only three menu types as $(d,\ell,H)$ vary with fixed $(\beta,t)$.

Take an optimizing mixture of at most three atoms. On a block assigned to a stop or read mode of prescribed bias $m<1$, choose shell distance $j$ with $1-2j/l$ within $O(1/l)$ of $m$ on the permitted side of the boundary $t$. If $m=t$ move the intended bias at least $2/l$ into the selected side before rounding, for instance round the bias $t\pm4/l$ to the nearest attainable grid value. Near $m=0$ use $\lfloor l/2\rfloor$; the absolute posterior bias then still tends to zero. Each nontrivial fixed atom has $j/l$ bounded away from zero and one for all large $l$. The balancing lemma puts **all actual absolute biases** within $O(1/l)$ of $m$ in the required menu interval, since the posterior signed mean relative to the center is one minus twice the mismatch fraction. At $m=1$ transmit the block exactly. Permuting input signs between $0,1$ and $\pm1$ is fixed in advance.

For a nontrivial block the rate cost in nats is at most
$$
 l\ln2-l h(j/l)+O(\ln l)=l\Phi(m)+O(\ln l).
$$
Both losses change in total by at most a constant per block by FW3's continuity bound. Multiply label sets across the blocks. The prior is independent between them, so conditioning on the other labels cannot change the current posterior. In the final construction use these labels together with the **independent** bank code of FW5, whose first transcript is computed without calibration data. Thus the stopping rule still sees exactly the balanced-cell posterior, not a product approximation to a mixed archive.

For strict interior tolerances reserve $\lceil\ln(e n)\rceil$ positions for exact transmission and divide the rest according to the mixture weights, rounding each length within a bounded number of positions. A zero weight needs no block. On the nonreserved portion the two total losses are bounded by its length times $D,T$, respectively, plus a fixed constant. Each reserved position costs zero in the first constraint and $(1-\lambda)^2$ in the second. Hence both bounds hold for large $n$ with rate overhead $O(\ln(e n)/n)$. A vacuous edit constraint at $\lambda=0$ needs no reserve for that constraint. At the binding extreme cases in FW3 transmit all positions exactly. The decoder uses the true posterior, the prices of FW2, and ED1 on the clipped estimate, so this is an actual sound implementation, not an approximate classification of ties. The finite partitions in the proof can be found by searching centers and assignments with the integer count tests. No side randomness needs to be stored.


### FW7. The minimum safe-evolution cushion and its inversion

Write $\mathsf R_0(D)$ for the full-panel, full-lookahead rate in FW3 with the edit constraint deleted. Let
$$
 r_0=r_{\rm pair}+\mathsf R_0(D),\quad
 \epsilon_{\rm lab}=r-r_0,\quad
 \boxed{\epsilon_{\min}=\mathsf R_{\ell H}(D,T;\lambda)-\mathsf R_0(D).}
 \tag{FW7}
$$
The reference system protects the bank endpoints, deployed error and calibration paid loss, with unrestricted reads and no new revision request. In particular it does not get to pretend that an old protected task costs nothing. The quantity $\epsilon_{\min}$ depends on the specified experiment, its prices and the demand for an edit, not on an architecture name.

**Law.** Fix the noncritical assumptions of FW4 and feasible fixed calibration parameters. Then $r_0$ is the exact asymptotic baseline infimum. The correction is nonnegative and, for all sufficiently large $n$ and $k_0$ with $k_0\le n$, the minimum label rate $r^*$ under all four requirements satisfies
$$
 c_\gamma\frac{\ln(e k_0)}{k_0}
 \ \le\ r^*-r_0-\epsilon_{\min}
 \ \le\ C\frac{\ln(e k_0)}{k_0}. \tag{FW7a}
$$
Use an infimum if the implementation class is not closed. This is a finite-length statement, with an asymptotically exact intercept but not a leading coefficient for the tree term. If a total hard allowance $K$ may be divided into two deterministic caps fixed for all tapes and runs, take the minimum over the allocations $k+\ell\le K$, $0\le\ell\le d$. The lower bound applies separately to every allocation; the upper bound applies for sufficiently large $k_0$ in that allocation. With an enlarged upper constant this order comparison extends to bounded $k_0$: exact storage of all three words costs $3\ln2$ and works at every cap. Only $\ell=0$ and, if affordable, $\ell=d$ need comparison, since all strict partial panels have the same menu. There is no assertion here about borrowing contingent on realized outcomes or random cap allocations.

**Proof.** Apply FW4 and FW5–FW6 with the same endpoint pair. The order of the calibration overhead is absorbed since $\ln(e n)/n\le\ln(e k_0)/k_0$. A single label is the pair of the two constructed indices; it is not changed when the budget or request is revealed. For the baseline use $k=n$, $\ell,H\ge d$ and drop the edit constraint. The same converse and construction converge to $r_0$. The full menu can simulate every short sound outcome with no greater paid loss when there is no edit constraint: at $m<t$ it may strictly improve on stopping. Thus $\mathsf R_{\ell H}\ge\mathsf R_0$. $\square$

For a real-valued allowance $r$ read the cardinality cap as $\lfloor e^{nr}\rfloor$, not exact equality. Keep the tolerances and calibration law fixed; no uniformity as a strict tolerance approaches a binding endpoint is implied. Equivalently put $s=\epsilon_{\rm lab}-\epsilon_{\min}$. For $s\downarrow0$ with $n$ freely large, the minimum bank read cap is
$$
 \Theta_\gamma\big(s^{-1}\ln(1/s)\big)
$$
with dependence also on the fixed calibration parameters. Indeed for $x=A\ln(1/s)/s$, $\ln(e x)/x$ divided by $s$ tends to $1/A$; monotonicity gives both implications. For finite length the construction needs $n$ large enough for this cap, and $s\gtrsim\ln(e n)/n$ is necessary. The lower bound holds even when the archive is a joint stochastic code using arbitrary overlaps. At **negative** $s$ increasing read depth alone cannot save the system. If the protected targets are met and the hard $H$-step test is in force with $H<d\le\ell$, FW4a quantifies the forced premature-stop mass or edit miss:
$$
 (\mathsf R_{\ell H}+\alpha D+\chi T) P_{\rm bad}
   +\chi(\bar T-T)_+ \ \ge\ -s+c_\gamma\ln(e k_0)/k_0 .
$$
This uses a dual maximizer and the preconditions of FW4a. If $s>0$ the same bound expresses how too short a read cap can force a failure. If the protected tasks were infeasible already there would be no baseline to evolve; the law is conditional on retaining them. Protection cannot be dropped and silently replaced by a new archive. The structure also distinguishes a failed edit **within** an allowed response interval from failure of equivariance or preservation caused by leaving it.

**When is the intercept positive?** Set $z=1-2D$. For the full panel let $x_t\in(t,1)$ be the unique root
$$
 (x_t-t)\Phi'(x_t)=\Phi(x_t).
$$
The left minus right side starts negative at $t$, has derivative $(x-t)\Phi''(x)>0$ thereafter and tends to infinity. The exact baseline is
$$
 \mathsf R_0(D)=
 \begin{cases}
 0& z\le t,\\
 (z-t)\Phi(x_t)/(x_t-t)& t<z<x_t,\\
 \Phi(z)& x_t\le z\le1 .
 \end{cases} \tag{FW7b}
$$
Indeed the paid reliability $1-2d_j$ equals $t$ on a read and $m$ on a stop. A read at $m>0$ is dominated for this objective by $m=0$. The lower convex boundary of $(t,0)$ and $(m,\Phi(m))$ for $m\ge t$ is the tangent segment followed by the strictly convex graph: the derivative equation makes the slopes match, and the corresponding line lies below the graph by convexity. Jensen supplies the converse and a two-point mixture attains it. The boundary is strictly increasing above $t$.

For $z\le t$ equality requires $m=0$ almost surely; for $t<z<x_t$ it requires precisely the mixture of read at zero and stop at $x_t$ with stop weight $(z-t)/(x_t-t)$; for $z\ge x_t$ it requires stop at $z$. This follows from strict convexity and the unique contact, with the endpoints understood by continuity. To test $\epsilon_{\min}=0$, simply check whether these bias laws admit the allowed modes, paid bound and edit bound. For $\ell<d$ a bias zero can only stop, so check the **actual** cost in that menu. Necessity follows by improving any short-menu vote to the full menu without raising its rate; sufficiency is substitution. Compactness gives a strictly positive cushion in every other feasible case.


### FW8. An exact, strictly positive, two-constraint example

Choose
$$
 \beta=3/5,\quad t=2/5,\quad \lambda=1/4,\quad D=1/5,\quad T=57/80,
 \quad d\ge2 .
$$
One implementation is $H_{\rm prot}=(1,0)$, $A=(1,1)$, $\rho_{\rm edit}=1/4$: exact protection forces $u_1=0$ and $\sigma=1$. The primary task uses any FW4 noncritical parameters; the panel has zero single-column information and $\delta=\Phi(3/5)$ independent of $d$. For every $\ell,H\ge d$,
$$
 \mathsf R_{\ell H}=\tfrac12\Phi(4/5),\qquad
 \epsilon_{\min}=\tfrac12\Phi(4/5)-\tfrac15\operatorname{atanh}(x_{2/5})>0 .
$$
For either shallow or unavailable panels the required calibration rate is instead $\Phi(7/10)$, strictly larger. These are nats per pair, not bits.

**Proof.** On a read the smaller absolute posterior mean is at least $(\beta-t)/(1-\beta t)=5/19>1/4$. Thus both leaf estimates clip and $e_1=17/16-\beta/2$. At a full-menu stop $m\ge t$, $e_0=17/16-m/2$. All reads may be moved to $m=0$ and all stops to their mean by convexity of $\Phi$. For stop fraction $v$ and common stop bias $m$, the requirements are
$$
 v(m-2/5)\ge1/5,\qquad v(m-3/5)\ge1/10.
$$
Consequently $m\ge7/10$ and the objective is $\Phi(m)$ times the larger of $(1/5)/(m-2/5)$ and $(1/10)/(m-3/5)$. Below $4/5$ the second is active and the product decreases; above it the first is active and the product increases. Indeed $(m-t')\Phi'(m)-\Phi(m)$ is increasing above $t'$, negative at $4/5$ for $t'=3/5$ and positive there for $t'=2/5$. The signs follow by using $\Phi(4/5)=(9\ln9-10\ln5)/10$, $\Phi'(4/5)=\ln3$ (equivalently $3^{14}<5^{10}<3^{16}$). The optimum $m=4/5,v=1/2$ binds **both** constraints. The baseline contact lies strictly between $3/5$ and $4/5$: at $3/5$ the derivative expression for $t'=2/5$ is negative since $5^5<2^{12}$, and the upper endpoint was just proved. Hence the full-menu optimum is not the baseline optimum.

If no reading is allowed, including the short-test sound regime, $\psi(m)$ as a function of $\Phi(m)$ is decreasing and convex. Its slope is $-2\min(m,\lambda)/\operatorname{atanh}m$, increasing because $\operatorname{atanh}m/m$ increases (integrate $1/(1-m^2)$); take one-sided limits at the endpoints. Therefore Jensen forces $\int\Phi\ge\Phi(7/10)$ from the edit constraint; that single bias suffices for the paid constraint and is a sound stop. Strict comparison with $\Phi(4/5)/2$ follows, for example, from
$0.270<\Phi(7/10)<0.271$ and $0.184<\Phi(4/5)/2<0.185$ by the log series below. $\square$

Here the split rate can be smaller than the no-read rate even when $d$ is arbitrarily large. Conversely an allowed calibration rate strictly between these two rates, with a sufficiently small bank overhead, forces **both** $\ell\ge d$ and $H\ge d$ for this protocol. This is a lookahead blowup at fixed total correlation, not a claim that full knowledge of the parity model is intrinsically expensive to reason about.

A complementary sharp probability test isolates premature stopping. Take $\ell\ge d$, $H<d$, allow $D=1/2,T=1$ and insist on the literal truncated rule. Then $P_{\rm early}=P(m<t)$. The entropy argument gives
$$
 P_{\rm early}\ge\left[1-\frac{r-r_{\rm pair}-\mathscr L/(2n)}{\Phi(t)}\right]_+
$$
whenever the endpoints hold, since the other records cost at least $\Phi(t)$. Mixtures at biases zero and just above $t$ attain the linear boundary asymptotically with bank overhead tending to zero, by FW5–FW6 (the zero-bias block is left unencoded). On every such zero-bias record the missed paid gain is $t/2$. On arbitrary early records the missed gain is $(t-m)/2$; there is no uniform positive gain per early event near the tie.


There is also an explicit dual certificate for this contact. With $u=4/5$ choose
$$
 \alpha=10\Phi(u)-2\Phi'(u),\qquad
 \chi=4\Phi'(u)-10\Phi(u).
$$
Both are positive by the derivative signs. On the stop interval the derivative of the dual integrand is $\Phi'(m)-(\alpha+\chi)/2$, zero at $u$ and increasing. On the read interval only $\Phi(m)$ varies. The two minima at $(u,0)$ and $(0,1)$ both equal $\Phi(u)/2$. No discretization is needed for optimality.

For scale, outward rational enclosures (nats per position, displayed lower endpoints with interval width $10^{-13}$) are
$$
 \begin{array}{c|c}
 \mathsf R_0 &0.1801071775388\\
 \mathsf R_{d,d}&0.1840321035842\\
 \epsilon_{\min}\text{ with full lookahead}&0.0039249260453\\
 \text{short-test calibration rate}&0.2704380927539
 \end{array}
$$
Use $x=2^k z$, $1\le z<2$, and $r=(z-1)/(z+1)$; $\ln z=2\sum_{j=0}^{N-1}r^{2j+1}/(2j+1)$ plus a remainder in $[0,2r^{2N+1}/((2N+1)(1-r^2))]$ by integration of a geometric series. Apply also at $z=2$ for $\ln2$. The certificate bisects the unique tangent root, enclosing every evaluation with this rule. The logarithms in these intervals are illustrations of the analytic contact, not a numerical minimization.

### FW9. No second source: a positive threshold on the very bit being read

The preceding rate theorem charges missing calibration information. A different obstruction persists with **no** independent calibration source or panel. Take exactly AR1 at $2^n$ labels. A single stopped transcript must give the Bayes prediction of the erased sign $S_i$ and, via the ED3a protected table on that transcript, a reachable **mean signed** request ball of radius $y\ge0$. Freeze the prediction branch. Require paid error $D_\pi+c E N\le d_{\rm tar}=b+\tau$, where $D_\pi$ is the Bayes terminal error, $c\ge0$ and $N$ the number of survivor reads. Put $L=\rho_{\rm edit}\sigma>0$, $g_n\le\xi$ and
$$
 d_*=\min\{d_{\rm tar},(1-y/L)/2\},\qquad
 p=a+\xi,\quad q=\min(b+\xi,d_*),\qquad
 s=h(p)+h(q)-\ln2.
$$
For $L=0$ only $y=0$ is possible; then omit the second entry of $d_*$. A negative $d_*$ is impossible. Suppose $d_*\le e_*-\gamma$ for fixed $\gamma>0$, $\xi\ge0$, and $(p,q)$ sufficiently near $(a,b)$ as in AR1K and FW5. The endpoint threshold for zero price, as an infimum over growing lengths and budgets, is
$$
 \boxed{\qquad \xi_*=[h^{-1}(\ln2-h(d_*))-a]_+ .\qquad} \tag{FW9}
$$
Here if $d_*<b$ assume also that the threshold point lies in the stated neighborhood; $h^{-1}$ is on $[0,1/2]$. In particular $\xi_*>0$ for an edit demanding $1-2b<y/L<1$ sufficiently close to $1-2b$. This is an *error-slack* threshold at fixed storage, not a label-rate increment.

As $s\downarrow0$ from above, writing $k_s=s^{-1}\ln(1/s)$, we have, for sufficiently large available $n$:
* both minimum worst depth and minimum expected length at zero price are $\Theta_\gamma(k_s)$;
* the largest admissible per-read price has order
$$
 \Theta_\gamma\big((d_{\rm tar}-q+s)/k_s\big);
$$
* at depth $K$, any feasible finite implementation needs $s\gtrsim_\gamma\ln(eK')/K'$ with $K'=\min(n,\max(1,K))$, and in particular $s\gtrsim_\gamma\ln(e n)/n$.

The constants are uniform on sufficiently small reference neighborhoods. In the threshold limit with the request fixed, $s\asymp \xi-\xi_*$ on the right: the derivative in $p$ stays positive and finite, and the $q$ term is nondecreasing and Lipschitz there.

**Proof.** By ED3a the extra constraint is exactly $D_\pi\le(1-y/L)/2$. Consequently $D_n\le q$. The four-KL identity gives
$$
 s\ge\mathscr L/(2n)+h'(p)(p-D_0)+h'(q)(q-D_n).
 \tag{FW9a}
$$
It rules out $s<0$ and AR1K gives the finite-depth assertion, excluding $s=0$. Monotonicity yields precisely the infimum in (FW9) once right-hand feasibility is proved. The same identity gives $D_\pi\ge D_n\ge q-s/h'(q)$.

Take $l=\lfloor a_\gamma k_s\rfloor$ for a sufficiently small positive $a_\gamma$. If the decoder truncated at $l$ with optimal answers had error $\le e_*-\gamma/2$, AR1K would require $s\ge c_{\gamma/2}\ln(e l)/l$, impossible for small $s$. Shrink the reference neighborhood for $\gamma/2$ here and throughout. So the improvement after $l$ is at least $\gamma/2$. Truncating changes nothing on already stopped histories and can lose at most $1/2$ in conditional error on a continuing history. Hence
$$
 P(N>l)\ge\gamma,\quad EN\ge\gamma l,\quad
 c\,EN\le d_{\rm tar}-q+s/h'(q).
$$
The number of reads is therefore large on a positive mass of actual paths, not just on a worst branch.

For the reverse bounds choose $q'=q-\kappa s$ for a small fixed $\kappa>0$. By bounded entropy derivative $h(p)+h(q')-\ln2\ge s/2$ for sufficiently small $s$. Take $K=\lceil C_\gamma k_s\rceil$ and $n\ge K$. FW5 with $p,q'$ fits in exactly the allowed label cap (its overhead is at most $s/2$ for large enough $C_\gamma$). The decoder can use Bayes actions on the block transcript, which only improves error, and the ED3a edit on that same transcript. It meets both endpoint and response targets. Every price up to $(d_{\rm tar}-q+\kappa s)/K$ is feasible. This proves all assertions, including $d_{\rm tar}=q$ where the price scale is smaller by a factor of order $s$ than for fixed positive headroom. $\square$

In the special case $\tau\ge0$ and $y=0$, $s=h(a+\xi)+h(b+\min(\xi,\tau))-\ln2$. At small $\xi$ this equals $A\xi+B\min(\xi,\tau)+O(\xi^2)$ with AR's slopes. The AR1 noncritical order follows. For $d_{\rm tar}>e_*$ a **response demand alone** can put the same service back in the noncritical regime.


### FW10. A correlation and lookahead obstruction on the same transcript

Return to any finite binary target $T$, free context $W_0$, correlated ports and a fixed strategy of hard depth $K$ without repeated ports. Include all independent reader coins in the context. Let $D_l^\pi$ be the error using the optimal reply on the transcript cut at $l$, and put $\Delta=D_l^\pi-D_K^\pi$, $p_l=P(N>l)$. Define
$$
 \delta_0=E D(P_{Y|T,W_0}\Vert\prod_i W_i^T),\qquad
 W_i^t=P(Y_i\in\cdot|T=t,W_0),\quad
 b_i=\ln\sum_z\max_{t} W_i^t(z),
$$
using only supported target states at that context. Thus $0\le b_i\le\ln2$; a two-sided row diameter $B$ also gives $b_i\le B$ by comparison with any one row. If $p_l>0$,
$$
 \boxed{\quad
 p_l\,\Phi(2\Delta/p_l)
 \ \le\ I_{\rm tail}
 \ \le\ \delta_0+ E\sum_{r=l+1}^{N} b_{i_r},
 \qquad
 \mathfrak r_K-\mathfrak r_l=2L\Delta .
 \quad} \tag{FW10}
$$
Here $I_{\rm tail}$ is conditional mutual information of the remaining transcript given the prefix and context, and the last equality uses ED3a. All terms associated to improvements are zero for $p_l=0$. In particular if $b_i\le B_0$ then the exposure term is at most $p_l(K-l)B_0$ for $0\le l\le K$.

**Proof.** At a continuing history with current bias $m$ and risk improvement $u$ from the tail, concavity of binary entropy or DR3 gives information at least $\Phi(m+2u)-\Phi(m)\ge\Phi(2u)$ by increasing derivative. Average over continuing histories and apply Jensen. The decision to take the next read is measurable at the prefix. For the upper bound, at each read use the normalized row envelope $Q_i(z)=e^{-b_i}\max_t W_i^t(z)$ as an output predictor. The conditional information cannot exceed the expected conditional KL to this predictor: the difference is the output mixture's KL to it. For the actual conditional input row $P_i^t$ at this history,
$$
 D(P_i^t\Vert Q_i)\le D(P_i^t\Vert W_i^t)+b_i .
$$
The summed expected first terms are at most $\delta_0$ by the chain rule applied to the full transcript under the actual and the conditionally product experiments; conditioning on $T,W_0$ makes each unused reference row unchanged, and earlier costs are nonnegative. This proves the bound. At a fair root with FW1, full completion and $l=0$ we have $p_l=1$, $2\Delta=\beta$, all $b_i=0$ and both inequalities are equalities. To get a nontrivial continuation mass, first read a fair gate independent of the target. On $+$ let the next pair have law FW1, on $-$ two independent uniform signs; only read them on $+$. At $l=1$, $p_l=1/2$, $\Delta=\beta/4$, all exposures vanish and $I_{\rm tail}=\delta_0=\Phi(\beta)/2$. Both bounds are again equalities: the correlation charge cannot be multiplied by $p_l$. $\square$

For the actual bank in FW9 take $W_0$ to contain archive, tape, side and position. Then $\delta_0\le\mathscr L/2+\ln2\le ns+\ln2$. Indeed conditioning the survivor $V$ on the erased bit increases its total correlation by $I(V;T|W_0)-\sum_i I(V_i;T|W_0)\le\ln2$. Before this conditioning, total correlation is at most KL to any product law by adding the marginal divergences. XOR by the known predictions is harmless, and averaging the two sides uses half the sum of marginal costs. This is a bound for the whole bank, not a free constant per visited leaf.

For example in FW9 take $l$ as in its proof. Any prospective certificate asserting the service can finish by $l$ on mass $1-p_l$ must permit $p_l\ge\gamma$ and
$$
 p_l\,\Phi(\gamma/p_l)\le\delta_0+p_l(K-l)B_0 .
$$
This constrains *actual continuation depth*. It does not confuse depth with how many levels a mathematical proof of optimal stopping must expand. On a panel whose strict subpanels are blind, FW2 and BK8 give the distinct lookahead obstruction. That distinction is essential: a supplied joint witness can decide to continue without expanding the future tree numerically.

