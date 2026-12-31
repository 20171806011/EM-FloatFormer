# Specialist referee Y — exact lifting to binary prices and the three-action boundary

**Verdict.** The finite-slope pullback works for arbitrary word laws, including past-dependent tag kernels and decoders using future questions. I get the claimed equality of all information blocks on the stated interval. I also get the strict three-action separation. I found no substantive blocker. Two details worth making explicit are (i) which parameters must be fixed in the finiteness statement and (ii) how to duplicate a column equivariantly. Neither needs a new hypothesis. Below I give independent proofs and stress tests, a sharp size test for this coupling, and an alternative **135 × 50 × 3** transitive binary witness with an exact causal value. The latter requires neither a large existence search nor the lifting theorem.

**Scope and copies.** Line references to §19 are to §19 as reviewed, `stages/M3_96_binary.md` (86 lines, SHA-256 `583138DE254DAEE42CED52E427E7447A2CF646D60F8F9D724B6E9DAF5A78E0DA`). I also reviewed `repro/check_binary_lift.py` (169 lines, `047FF322458C5C0C159CEEA74D578B0E1769538AFC252188BEC396D0F017CAD7`) and the full `certificates/binary_24.json` (`103EEE962EFBA80EF1DADF9C998D4CD41557AE3AAE1FABDD18E2B111B86F9FA0`). I used the stated results of §§7, 10, 16 and 18 for the complexity corollaries; this is not a separate audit of their underlying source-problem theorems. The lifting argument itself needs none of the hardness machinery.

## 1. Model, scope and quantifiers

**19:1–5, 32–36, 60.** Use normalized **excesses** after the row subtraction of §1:5. Then $k_{xqa}$ is an integer between zero and $K$ inclusive. At zero all shifts cost zero. At one all shifts cost one. Otherwise exactly $k_{xqa}$ shifts cost one for every tag and map. Thus an old decoder, ignoring maps and using independent uniform shifts, has exactly its previous expected cost pointwise in the tagged word and complete new question. This works even for a strategy depending jointly on the whole old question. No encoder randomness, shared coin, or per-position budget has been added.

An old permutation $\pi$ of inputs with question permutation $\sigma$ and action permutations $\tau_q$ preserving entries lifts for any **single global** tag permutation $\gamma$ by
\[
 (x,u)\mapsto(\pi x,\gamma u),\quad
 (q,f)\mapsto(\sigma q,f\circ\gamma^{-1}),\quad
 (a,z)\mapsto(\tau_q a,z).
\]
This suffices for transitivity. Arbitrary different tag permutations at different old inputs are not needed and are not justified by this formula. Merely preserving $g$ need not provide literal action relabelings; the theorem asks for the latter as a hypothesis. The application tables have actual relabelings (e.g. §3:63–75, 95–99; §14:38–60; §16:119–127).

**What is fixed?** For a given old table and $d_0>0$ there is one choice of $S,K,N$ and one new table, not a sequence depending on $b$, $D$ or precision. The transfers of §§7.1–2 are effective: for a fixed interior rational $D$ set $d_0=D$, and for fixed error amplify **before** the last binary lift since an average of binary prices need not be binary. Exact equality, including contact in the second-level languages, survives. Upper bounds follow by restriction to a decidable table format. Section 16.5 supplies the degrees by equality at that same budget; §§10 and 18.7 supply the visibility reductions since the whole information sequence, not only its infimum, is preserved. In particular §18.7 permits any fixed interior rational budget. These implications inherit the premises of those earlier results.

The last sentence of line 5 should be read as: **with dimensions, budget and comparison threshold all fixed**, the possible binary tables form a finite domain. This lift does not transfer the fixed-shape, fixed-cut classification of §18. It would be false to infer decidability if the cut or the requested precision is an input. Indeed a noncomputable rate from §16.5 yields, after this lift, even a single fixed binary table at one fixed budget whose strict rational upper cut is undecidable (bisection would compute it). This is a degree statement, not a many-one completeness claim about that single cut. Likewise §16.6 followed by one lift on the whole indicated interval gives an affine function $A-BD$ there with noncomputable $A$ and rational $B>0$. For a rational $r$ strictly between its endpoint values, deciding $R_J(D)<r$ on rational $D$ in that interval would compute $(A-r)/B$ by bisection. So the finiteness caveat must not silently allow a variable budget either.

## 2. Balanced transport and its constants

**19:9–22.** The right margin is the uniform *product* on $(f,j)$. Tag permutations act transitively on $L$-subsets, so $f^{-1}(j)$ is a uniform such subset. Atoms with the same fiber may be pooled: given a sampled fiber and tag, disintegrate the original right law uniformly over the right atoms yielding that fiber, without changing success. For any coupling the forbidden mass is at least $p(C)-P(N(C))$, and the empty set gives zero. For the reverse, optimize a partial nonnegative array on allowed edges with row and column sums bounded above by the prescribed margins. Existence uses a finite closed bounded set. In the residual search each allowed forward arc has unlimited extra capacity and each positive entry allows a reverse arc of that capacity. A reached unsaturated column would give a finite strictly positive augmentation. Hence every neighbor of the reached rows is full, and every positive entry into those neighbors comes from a reached row. Conversely all outgoing flow of those rows goes to these neighbors. Every unreached row is full. Subtracting shows the deficiency of this cut is the entire residual mass. Completing arbitrarily cannot improve the optimum. This proves (19.2) even with real weights.

**19:24–28.** Write $v=p(C)$ and $\delta=v-1+P(\text{miss }C)>0$. Then $0<x=|C|/N<1$ and $y=1-x$. Each factor of the without-replacement miss probability is at most $y$ (or the probability is zero). The binary divergence after grouping is at least $v\log(1/x)-1$, since binary entropy is at most one, and at least $2(v-x)^2/\ln 2$ by the curvature argument of §4:15. Logs without a base designation are in bits.

* If $x<1/t$, $y^{-L}\ge1+Lx$ and $Lx\ge1/K$, so $v>1-y^L\ge1/(K+1)$. Thus the first divergence bound is strictly greater than $S+1$.
* Otherwise $y^{L-2}\le 2^{1-t}$: $t\ge2$, $t^2-2\ge t(t-1)$, and $(1-1/t)^{-t}\ge2$. Hence $v-x>y-y^L\ge y/2$. Divergence is at least $y^2/2$, while $\delta\le y^L$. The multiplier $2^{2-t}\le1/S$ follows already from $t\ge S+2$.

The estimates also work when some tags have zero probability. For $K=1$ all edges are allowed.

### Independent sharpening: exact optimal size for (19.1) with balanced maps

This is optional. It checks both the exponents and the finite example and avoids claiming the coarse exponent necessary. At fixed integer $K,L,S\ge1$, $N=KL$, (19.1) for **all** $p$ holds if and only if
\[
                  (N+2^S-1)^K\ \le\ 2^S N^K.                     \tag{Y.1}
\]
This characterizes the exact threshold for this coupling, not a lower bound on every possible binary representation.

Write $\beta_m$ for the neighbor mass for a set of size $m$. By (19.2), after multiplying by $S$, the conditions are
\[
 \sup_p\{S p(C)-{\rm KL}(p\Vert U_N)\}
       =\log(1+(2^S-1)m/N)\ \le\ S\beta_m .
\]
The supremum is attained by the law proportional to $2^{S1_C}$ by subtracting a divergence. At $m=1$, $\beta_1=1/K$, giving necessity and an explicit failing law if (Y.1) is violated. For sufficiency take $K>1$, since $K=1$ is trivial. Sets with $N-m<L$ have $\beta_m=1$ and need no check. For the others put $y=1-m/N$, $c=1-2^{-S}$. The condition is equivalent to
\[
      \prod_{j=0}^{L-1}\frac{Ny-j}{N-j}
           \le \frac{-\ln(1-cy)}{S\ln2}.
\]
The natural log of the left side is concave in $t=\ln y$: its summands have second derivatives $-jNe^t/(Ne^t-j)^2$. The log of the right side is convex there: writing $u=ce^t$, $w=-\ln(1-u)$, its second derivative is $u(w-u)/[(1-u)^2 w^2]\ge0$. The difference (right minus left in log units) is thus convex and zero at $t=0$. If nonnegative at $t_1=\ln(1-1/N)$, it is nonnegative for all $t\le t_1$ in the indicated domain by the secant inequality. These include every remaining positive $m$. This proves sufficiency.

One can thus take $L=2^S$ universally, since $K\ln(1+(1-2^{-S})/K)\le1-2^{-S}\le S\ln2$, or find the first successful $L$ by integer tests. For $K=2$ the exact condition is $2^S\le(2L-1)^2$. Hence for $S=4$ even $N=6$ suffices and $N=4$ fails; for $N=8$ even $S=5$ works. Keeping the reviewed example at $N=8$ is entirely valid.

## 3. Posterior experiment: where conditioning matters

**19:38–47.** A width-$b$ upper vector is tested by **all** posteriors, not one optimizing prior, by §1:44–49. In particular one may take a different tagged posterior for each complete map list. For $s>0$, let $Z_x=E_{U_N^b}2^{-s l'(x,U)}$. Then $p_x/U_N^b=2^{-s l'}/Z_x$. Taking the mean log of this identity gives exactly (19.3) with the **plus** sign in front of the divergence. For the clipped polytope $0\le l'\le b$, $2^{-sb}\le Z_x\le1$ gives $0\le l_s\le b$. Thus the pullback is in the correct box, not just an unbounded majorant.

**19:49–50.** At step $i$, conditional on $x$ and all earlier $(u,F,J)$, choose a joint kernel with margins $p_x(u_i\mid u^{i-1})$ and $U_{\mathcal F}\otimes U_K$, writing $\mathcal F$ for the balanced map set. The first margin depends on the **entire** $x$ but not on previous maps or residues once $u^{i-1}$ is given. Marginalizing all steps gives $P(U^b\mid x)=p_x$. For the second margin the conditional law is constant on every history, so iterated conditioning yields
\[
         P(F^b=f,J^b=j\mid x)=(|\mathcal F|K)^{-b}.
\]
This conclusion needs the constant conditional *pair* law, not uniform one-coordinate marginals alone. It ensures that conditioning on future maps cannot bias any past residue jointly with $x$. The chain rule gives
\[
 \sum_iP(M_i)\le S^{-1}E_\nu\sum_i E_{p_x}
    {\rm KL}(p_x(U_i\mid U^{i-1})\Vert U_N)
   = S^{-1}E_\nu {\rm KL}(p_x\Vert U_N^b),
 \qquad M_i=\{F_i(U_i)\ne J_i\}.
\]
No product assumption on $p_x$ is available or used. No corresponding bound is needed on each $P(M_i\mid F^b=f)$ individually.

**19:52–58.** For the old maximizing question $q_i$ chosen at $\nu_i$, fix any complete $f$ and any action $(a,z)$ there. Then
\[
 E\big[[(J_i+z)\bmod K<k_{X_i q_i a}]\mid F^b=f\big]
                  =E_{\nu_i} k_{X_i q_i a}/K .
\]
Replacing $J_i$ by $F_i(U_i)$ changes the left side by at most $P(M_i\mid F^b=f)$ **uniformly** over actions. Thus even the minimizing action selected from the full map list has expected loss at least $g(\nu_i)-P(M_i\mid F^b=f)$. There is no requirement that the posteriors of the tags given the maps retain their old law. The tagged maximum over questions is at least the value for the particular questions $(q_i,f_i)$. Apply (1.3) at the posterior of $(X,U)$ given $F^b=f$, and only then average in $f$. The original unconditional law is recovered; $1/S\le1/s$ pays the whole miss term. Since this holds for each $\nu$, the same vector $l_s$ passes (1.3) without proposing a decoder that knows $x$ or $J$. This is a static upper-vector proof via an ensemble constructed sequentially; it does not assume the actual adversary gets to adapt to decoder outcomes.

**Negative control for a tempting shortcut.** Take two equally likely old inputs, one question, with action $a$ charging $1/2$ only at input $a$. Give both inputs the same tag law $(35,31,31,31)/128$ with $K=2,N=4,S=s=3$, valid by (Y.1). Every balanced partition has masses $62/128,66/128$. On this *one unsplit* posterior $g'=31/128$ instead of $g=32/128$, yet $\mathrm{KL}/3<1/128$ because $35^{35}31^{93}<2^3 32^{128}$. This posterior really can arise as the tilt of a feasible vector: use $l'(x,u)=1/4+\frac13\log(p_0/p_u)$, which is in $[1/4,1]$ and dominates the uniform-action strategy. So simply asserting $g'\ge g-\mathrm{KL}/S$ on the unsplit Gibbs lift would invalidate a proof. The reviewed argument avoids this.

**19:60, moment orientation and cutoff.** Write $M(P,s)$ for the maximum moment over old upper vectors. Convexity gives the same maximum over vertices; similarly after lifting. For each new prior $P'$ the simulated vectors give $M'(P',s)\ge M(P'_X,s)\ge V_b(s)$ at **every** nonnegative slope. Conversely, on the prior $P_*\otimes U_N^b$ with $P_*$ minimizing the old game, each tagged moment equals the old moment of some $l_s$ by (19.3), hence is $\le V_b(s)$ for $0<s\le S$. At zero both games are one. The signed conclusions are $C'_b\le C_b$ globally and equality on the selected interval. Section 8:31–47 gives $C_b(s)\le b\log |X|$ even when $s$ is large. For $D\ge d_0$ the old maximizing slope can therefore be taken in that interval by taking $S$ at least the indicated quotient (and at least one). No enlarged-alphabet cutoff is needed. Section 8:49–65 transfers this to the timing rates. In particular this is not a finite-$K_n$ identity or a claim that joint strategies ignore future questions.

**Lower-budget stress test.** The positive lower cutoff is meaningful for this construction. In the two-input, one-question half-price example the old zero-loss rate is one. In a finite shift lift keep all $N$ tags at input 0 and one tag at input 1. For every map one can charge just input 1 with a shift avoiding that tag, so these $N+1$ letters share a zero decoder. Transitivity and §8.1 give new zero-loss rate at most $\log(2N/(N+1))<1$. Since the old positive-budget rate tends to one at zero by §9.1, no such fixed finite choice works for every arbitrarily small positive budget here.

## 4. Printed example and the proposed three-action graph

**19:62–68.** The first four missed-fiber counts out of 70 are $35,15,5,1$, and later ones are zero. This gives exactly the four printed masses and minimum margin $3/8$. For positive discrepancy $z$, the inequality is $(z+3/8)^2\ge4(3/8)z$, hence $\mathrm{KL}\ge3z/\ln 2>4z$. The series lower bound $1+0.7+0.7^2/2+0.7^3/6>2$ suffices. An endpoint pair at unit price has maximum Bayes price $1/2$, the half-price pair only $1/4$, and $5\log 3<8$. Thus $D=2/5$ and $S=4$ satisfy the cutoff. Complementing a map interchanges both shifts at both endpoints, including the high questions where this is inert. One representative per complement pair, with the compensating shift, suffices for every query history. The $35$ copies on each high pair are redundant but harmless. I separately checked all 10,080 entries of the JSON by their supports and the compensating action permutations for every one of the 28 tag transpositions on all 105 questions.

**19:72–76.** Row normalization preserves binary prices. For at most two actions §9.1 applies, including the no-edge case. For the new example each nonzero projective direction splits into $\{v,-v\}$ and $\{2v,-2v\}$; these are interchanged by multiplication by two since $4=-1$ in the field. Translation preserves differences. Distinct previously selected points stay distinct. Reject the old points and all translates of the $4\binom j2$ old nonzero representatives and multiples through each old point. This prevents repetition of an old direction. If two differences from the new point to old points are parallel, the new point lies on the affine line through those two old points. Those lines are excluded too (already covered by the previous exclusions; overcount is safe). The largest displayed bound, at $j=309$, is $59,054,535<2^{26}$. For an ordered 310-tuple with distinct directions all 47,895 independence requirements concern different fair bits. The union bound has slack $\binom{310}2-149\cdot310=1705$ bits. The selection from a hypothetical large independent set may depend on the graph: the union bound is over *all* eligible tuples and thus permits this. Testing the first successful choice is a finite decision, not a claim to have listed that graph. A uniform translate of any largest independent set witnesses uniform fractional coverage, so $t=n/\alpha(G)>2^{122}$ and the uniform vertex law is actually dual optimal.

**19:78–82.** Here $b=114$ is a price parameter, not visibility. For every posterior on one label fiber the group indices satisfy $i_2=2i_1+\mathrm{label}$ pointwise. Marks may be arbitrarily correlated. A pair charges the smaller of its two price-weighted *mark* probabilities, bounded by the corresponding group expressions. Two high-high maxima must pull back to **different** unordered pairs of groups, since adjacency flips. With any fixed tie order, at least one such pair contains a group outside the top two. Thus their sum is at most $H(p_2+p_3)\le2H/3<2C$. An asymmetric cross-group minimum is at most $Hp_2$ (the less massive group pays at most $H$), at most $Lp_1$, and at most $HL/(H+L)=8b/3$ since the two probabilities sum to at most one. Within a group this last bound is multiplied by at most $p_1$. If exactly one maximum is high-high, then $Hp_2+Lp_1\le L+(H-L)/2=2C$ by $p_2\le1/2$. Otherwise the two asymmetric costs together are less than $2C$. This proves the full posterior assertion in raw units. The checker below also supplies a direct mixed-action LP certificate for all endpoint-overlap patterns, including same-group pairs of different marks. It does not sample a posterior grid.

**19:84.** For minimizing marks at adjacent groups the half-half test gives $u_i+u_j\ge H$, hence $a_i+a_j\ge H-2C=2b$. If $u_i=m_*-y<m_*$, use the orientation charging it $L$. The probability on that endpoint is at most $u_i/L$, forcing each other mark's cost to be at least $H(1-u_i/L)=m_*+2y$. Thus the group bound follows from
\[
 2^y+(T-1)2^{-2y}\le 2^y+(T-1)2^{-y}\le T
\]
because $(2^y-1)(2^y-(T-1))\le0$. If $u_i\ge m_*$ use $C-u_i\le b/3-a_i$. Apply (9.3) with the parameter there equal to $2^b$ and both functions equal to $2^{-a_i/2}$. Every right-hand product is at most one by $b(E(i,k)-[j\ne k])\le b E(i,j)\le(a_i+a_j)/2$. The scalar $V$ is $2^{-b}$ since $t-1>2^b$. Consequently the uniform input moment of $2^{C-l}$ is at most $2^{-2b/3}$. This bounds the *maximum* moment at that prior and so is an upper bound on the minimizing game; $R_C\ge 76$ by raw slope one. It is not a bound deduced from a single feasible column.

Here is a second check not using the functional inequality (9.3). For an independent set $I$, a uniformly translated maximum independent set $J$ can be modified to $(J\setminus(I\cup N(I)))\cup I$, so taking expected sizes gives $|N(I)|\ge(t-1)|I|$. Put $w_i=2^{b-a_i}\le2^b$. On edges $w_iw_j\le1$. For $\lambda>1$, $I_\lambda=\{w_i>\lambda\}$ is independent and its neighbors have weights below $1/\lambda$. Integrating the counting inequality gives
\[
 \sum_i(1-w_i)_+
   =\int_1^\infty |\{w_i<1/\lambda\}|\lambda^{-2}d\lambda
   \ge (t-1)\sum_{w_i>1}(1-1/w_i)
   \ge \sum_i(w_i-1)_+ .
\]
This proves the required uniform moment directly.

**19:86.** The shift classes have size one on a high-supported column and two on a low-supported one, since non-endpoints have price zero and a balanced map takes both values. No question has two lows. Deleting duplicates and padding to three preserves every decoder up to relabeling its action probabilities. For literal transitive **table** symmetries after padding, arbitrary label-dependent duplication could be unsafe. Choose a representative of each antipodal difference pair by a fixed lexicographic convention. Orient each high-high edge by requiring the difference from its first to its second group to be the representative; duplicate the first endpoint column. This convention is invariant under all group translations, does not use the marks, and is compatible with global tag permutations. The two low/high orientations are already in the list. This proves transitivity in the stronger sense, not merely invariance of $g$. With $d_0=3/8$ the lift preserves the estimates by the equality of information blocks. No claim of undecidability at three actions follows.

## 5. Independent direct counterexample: 135 inputs, 50 questions, three actions

This optional second proof of the action boundary is small enough to check every input and every two-question decoder. It also separates the graph issue from any uncertainty about binary lifting.

Use inputs $(i,u)\in\mathbb Z/5\times\mathbb F_3^3$ and budget $D=1/3$. For each $i$ there are ten questions with three actions:

* $E_i$: the columns are indicators of groups $i$, $i+1$ and their union. The third column is dominated but distinct.
* $U_{i,f}$: for action $a\in\mathbb F_3$ charge one exactly on group $i$ at marks with $f\cdot u=a$. Use the nonzero forms with first nonzero coefficient one, omitting the three coordinate forms and $(1,1,1)$, leaving nine.

Every row has a zero. Translations by $(h,w)$ shift question indices by $h$ and translate the answer by $f\cdot w$ on the corresponding mark question. The edge answers remain unchanged. This gives literal transitivity.

**Triple separation.** Every three distinct marks obtain three distinct answers under some retained form. Subtract the first mark and call the other two differences $v,w$. If dependent, $w=-v$ and nine projective forms are nonzero on $v$, more than were omitted. If independent, the linear equations $f\cdot v=1$, $f\cdot w=2$ give three nonproportional forms, lying in the two-dimensional annihilator of $v+w$. Any three of the four omitted projective forms are linearly independent, so not all three solutions were omitted. Rescaling a form preserves separation.

**Joint upper bound.** Use just five labels at length two, $i_2-2i_1$. The group correspondence interchanges the five-cycle and its complement. On a given posterior in a label, sort the group masses as before. Edge questions cost at most $p_2$ and two edge maxima together cost at most $p_2+p_3\le2/3$. A mark question costs at most $p_1/3$ by averaging its three cells. One of each costs at most $p_2+p_1/3\le2/3$, and two mark questions cost at most $2/3$. Thus $K_2\le5$ and $R_J\le R_2/2\le(\log5)/2$. In the finite check below, the mixed actions for **each** of the $5\cdot50^2$ label and question-pair cases can be chosen in thirds.

**Short causal proof.** For any clipped one-letter upper vector let $u_i$ denote its minimum loss in group $i$ (reusing $u$ here for a loss). The edge constraints give $u_i+u_{i+1}\ge1$. Any three distinct losses in one group sum to at least one, because of the separating question. Conversely these constraints suffice: a mark question needs probabilities no larger than the three minima on its three cells, which sum to at least one; for an edge use its two ordinary columns.

Take $s=3\log 13$, so the moment after the budget shift is the mean of $13^{1-3l}$. Each group's mean is at most one. Indeed its three smallest losses $x\le y\le z$ satisfy $x+y+z\ge1$; bound the other 24 from below by $z$. If necessary scale the three losses down so their sum is one, which only increases that bound on the moment. The ordered simplex has vertices
\[
 (1/3,1/3,1/3),\quad(0,1/2,1/2),\quad(0,0,1).
\]
The convex sum $13^{1-3x}+13^{1-3y}+25\cdot13^{1-3z}$ there is respectively $27$, $13+26/\sqrt{13}$, $26+25/169$, all at most $27$.

Set $a_i=\min(1,(3u_i-1)_+)$. The group mean is at most $13^{-a_i}$, by the preceding bound when $u_i\le1/3$ and by the minimum itself otherwise. Moreover $a_i+a_{i+1}\ge1$. The vertices of this boxed five-cycle polytope are integral or all $1/2$: a component of fractional coordinates joined by tight edges allows alternating small perturbations unless it is the entire odd cycle, and a tight edge cannot connect a fractional coordinate to an integral one. By convexity the average of $13^{-a_i}$ is at most
\[
           \max\left(1/\sqrt{13},\ (2+3/13)/5\right)=29/65 ,
\]
since zero coordinates of an integral feasible vector are independent. Thus at the uniform input prior the shifted moment of **every** upper vector is at most $29/65$. Equation (8.1) gives $R_C\ge\log(65/29)>(\log5)/2$ since $65^2>5\cdot29^2$. This already proves the claimed strict separation directly.

### Optional exact causal value for this example

In fact
\[
 R_C=\log\frac{5z_*}{2z_*+3},\qquad z_*=\frac{25+\sqrt{1149}}4 .
\]
Here is an independent derivation to rule out a possible one-slope optimization mistake. Use $z=2^{s/3}\ge1$. Transitivity makes the uniform prior minimizing at every slope by §9.3. Thus $R_C$ is the negative log of the infimum in $z$ of the maximum uniform mean of $z^{1-3l}$. Two attainable upper vectors give lower bounds on this maximum:
\[
 A(z)=\frac{2+3/z}{5},\qquad B(z)=\frac{4z+131/z^2}{135}.
\]
For $A$ use losses $1/3$ on two independent groups and $2/3$ elsewhere. For $B$ use two zero marks in each of two independent groups and ones elsewhere. Both pass the constraints just proved. The equation $A=B$ off $z=1$ reduces to $4z^2-50z-131=0$ with positive root $z_*\in(14,15)$. Since $A$ decreases, and $B$ increases on $[14,\infty)$, their maximum is at least $A(z_*)$ everywhere.

It remains to bound the game **above** at $z=z_*$. With fixed minimum $v$ in a group, an upper bound on the sum of its 27 shifted moments is $27z^{1-3v}$ for $v\ge1/3$. For $v\le1/3$ it is
\[
 \max\left\{
  2z^{1-3v}+25z^{-2+6v},\
  z^{1-3v}+26z^{-1/2+3v/2}
 \right\}.
\]
Indeed with second smallest loss $w\ge v$, all others are at least $\max(w,1-v-w)$. On $v\le w\le(1-v)/2$ the bound is convex in $w$ so take an endpoint, and thereafter it decreases. These group bounds are convex on each side of $1/3$. Split the polytope $0\le u_i\le1$, $u_i+u_{i+1}\ge1$ at these five breakpoints. Each resulting vertex has all entries in $\{0,1/3,2/3,1\}$ or is the all-half point: tight edges propagate the complement of any bound value, and a component without such a value can be perturbed alternately unless it is the whole odd cycle.

The all-half mean $1/\sqrt z$ is below $A(z)$. At the other vertices the group upper sums at the four values in increasing order are
\[
 2z+25/z^2,\quad27,\quad27/z,\quad27/z^2.
\]
At zero the first option wins because $(z^{3/2}-1)(z^{3/2}-25)>0$; the four sums decrease strictly for $14<z<15$. The groups at $0$ or $1/3$ form an independent set, which one can extend to two by lowering further nonadjacent values to $1/3$. Put the remaining groups at their least possible values, $1$ next to a zero, $2/3$ otherwise. Two cheap groups of the same type give $A$ or $B$. One of each gives mean $C=(2z+27+27/z+79/z^2)/135$. Since $135(A+B-2C)=27/z-27/z^2>0$, this case is smaller at the intersection. The upper bound at $z_*$ follows, proving the exact formula. This computes the causal value, **not** the exact limiting joint value.

## 6. Implementation audit and independent finite controls

**Existing checker.** I executed `python -IB -X utf8 repro/check_binary_lift.py` without `--emit`; all four groups passed against the file already present.

* Lines 10–38 guard assertions, verify the small constants and enumerate all subsets with all 70 fibers. The coarse-size checks are finite arithmetic checks, not a proof for arbitrary $K,S$.
* Lines 41–83 test 427 integral matching calls (not necessarily distinct laws). Seen columns bound recursion; regardless of the matching algorithm, the final assignments give a primal witness and the sorted heaviest subset at each cardinality proves optimality by the matching cut. The powered inequality is exactly $70\,\mathrm{KL}\ge4\,\mathrm{defect}$, with $0^0=1$ for absent tags.
* Lines 86–118 enumerate precisely the zero fibers containing tag zero, one per complementary pair. Charges on the two shifted columns of each endpoint sum to $k$ there, and each column sum on the 16 contact rows is $4k$. The checker compares canonical JSON bytes; my separate support and transposition checks did not rely on the JSON generator.
* Lines 121–169 verify the large integers and exhaust the choices on all six projective directions in dimension two (64 assignments). This does not claim to draw the high-dimensional graph or enumerate its independent sets. The posterior grid is a control rather than a proof; the dual test below covers the continuum. The shift-count check is valid because both residues occur and the supports of the two endpoints are disjoint.

**Additional checker.** The first part compares all 2,392 finite cardinality inequalities at $KL\le12$, $1\le S\le8$ to (Y.1). For a nonproduct dynamic experiment, take the two-input half-price question from the negative control, two positions, $N=4,K=2,s=3$. At the first step favor the tag $2x_1+x_2$; at the second favor that tag plus the first realized tag modulo four. Each favored tag has probability $4/7$, the others $1/7$. This is exactly the Gibbs law of $3l'=2(1+\#\text{unfavored tags})$, a feasible clipped vector since uniform actions cost only $1/2$ in total. The transport uses a uniformly chosen residue and fiber, with positive misses of probability $1/14$ at each step. All 36 map lists, both positions, and all four actions are checked, including a change in a second-position action's price when only the earlier map changes. The code then checks the original §19 graph's constants and a dual bound for each of 760 ordered overlap patterns. For the small direct example it expands 20,250 prices, checks the translation generators, every mark triple, all two-position decoder cases, two primal one-letter strategies, and the finite extremal comparisons. For the exact optimal slope the affine comparisons at 14 and 15 are on **remainders** modulo the defining quadratic, not on the original rational functions.

```python
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import sys
if not __debug__ or sys.flags.optimize or not sys.flags.utf8_mode:
    raise SystemExit("Keep assertions enabled and use -X utf8.")

# Entropy dual of every Hall cut (all KL minimizations eliminated).
def singleton(k,L,s):
    n=k*L
    return (n+2**s-1)**k<=n**k*2**s

ncuts=0
for k,L,s in product(range(1,13),range(1,13),range(1,9)):
    n=k*L
    if n>12:
        continue
    den=comb(n,L)
    checks=[]
    for m in range(n+1):
        exp=s*(den-comb(n-m,L))
        checks.append((n+(2**s-1)*m)**den<=n**den*2**exp)
        ncuts+=1
    assert checks[1]==all(checks)==singleton(k,L,s)
assert [singleton(2,L,4) for L in (2,3,4)]==[False,True,True]
assert singleton(2,4,5) and not singleton(2,4,6)
assert singleton(2,2,3)
print("PASS: Y independent entropy cuts",ncuts)

def step(f,j,v):
    # K=2, N=4: each outcome weight is in sevenths.
    if f[v]==j:
        return [(v,7)]
    return [(v,1)]+[(u,3) for u in range(4) if f[u]==j]

words=list(product((0,1),repeat=2))
maps=[f for f in product((0,1),repeat=4) if sum(f)==2]
XU=Counter()
costs={}
for f in product(maps,repeat=2):
    X=Counter()
    atoms=[]
    for x,j in product(words,repeat=2):
        v=2*x[0]+x[1]
        n=0
        for u,a in step(f[0],j[0],v):
            for w,b in step(f[1],j[1],(u+v)%4):
                t=a*b
                atoms.append((x,(u,w),j,t))
                n+=t
                X[x]+=t
                XU[x,(u,w)]+=t
        assert n==49  # each residue pair, at every x, even after all maps
    assert X=={x:196 for x in words}
    for i in range(2):
        bad=sum(t for x,u,j,t in atoms if f[i][u[i]]!=j[i])
        assert bad*14==784
        for a,z in words:  # every action, for each complete map list
            y=sum(t for x,u,j,t in atoms if x[i]==a and f[i][u[i]]==z)
            r=sum(t for x,u,j,t in atoms if x[i]==a and j[i]==z)
            assert r==196 and abs(y-r)<=bad
            costs[f,i,a,z]=y
for x in words:
    v=2*x[0]+x[1]
    M=0
    mean=0
    for u in product(range(4),repeat=2):
        d=(u[0]!=v)+(u[1]!=(u[0]+v)%4)
        three_l=2*(1+d)
        assert 2<=three_l<=6  # feasible: uniform actions give 1/2 total
        p=F(XU[x,u],36*196)
        moment=F(1,2**three_l)
        assert p==F(4**(2-d),49)==moment/F(49,64)
        M+=moment/16
        mean+=p*three_l
    assert M==F(49,1024) and mean==F(26,7)
    # KL per step log(4/7)+8/7; s=3 and mean is E(3*l).
    assert 2**int(7*mean)*F(4,7)**14*2**16==1/M**7
    assert F(4,7)**14*2**16>2**3  # KL per step >3/14
assert len(costs)==288 and len(XU)==64
assert any(len({costs[(f,g),1,a,z] for f in maps})>1
           for g in maps for a,z in words)  # earlier map matters
counts=(35,31,31,31)
for f in maps:
    assert min(sum(n for u,n in enumerate(counts) if f[u]==z)
               for z in (0,1))==62
assert 35**35*31**93<2**3*32**128  # KL < 3/128
print("PASS: 288 full-map posterior tests; static shortcut fails")

# 3-action projective graph: integer union bound and independent LP dual.
assert max(j+(4*j+5)*comb(j,2) for j in range(310))==59054535<2**26
assert comb(310,2)-149*310==1705 and 2**148<5**64<2**149
assert 2**114+1<2**122 and 2*76>149
# Charge a convex combination of each pair's two alternatives. If the
# endpoints share a group, the marks are distinct, so take a maximum.
D={}
for i,j,h in product(range(4),range(4),(4,8)):
    if i==j and h==8:
        continue
    D[i,j,h]=[tuple(max((k==i)*8*w,(k==j)*h*(12-w))
                    for k in range(4)) for w in range(13)]
hist=Counter()
for a,b in product(D,repeat=2):
    if a[2]==b[2]==8 and set(a[:2])==set(b[:2]):
        continue
    best=min(max(x+y for x,y in zip(c,d)) for c,d in product(D[a],D[b]))
    assert best<=72  # units b/12; target 6b
    hist[best]+=1
assert sum(hist.values())==760 and hist[72]>0
print("PASS: 760 overlap patterns, exact two-slot LP dual",sorted(hist.items()))

# A separate small direct transitive binary counterexample.
Z=range(5)
A=range(3)
U=list(product(A,repeat=3))
forms=[f for f in U if any(f) and next(x for x in f if x)==1
       and sum(bool(x) for x in f)>1 and f!=(1,1,1)]
def dot(f,u):
    return sum(x*y for x,y in zip(f,u))%3
assert len(forms)==9 and all(Counter(dot(f,u) for u in U)=={0:9,1:9,2:9}
                             for f in forms)
for triple in combinations(U,3):
    assert any(len({dot(f,u) for u in triple})==3 for f in forms)
X=list(product(Z,U))
Q=list(product(Z,[None]+forms))
def row(i,u,j,f):
    if f is None:
        return (int(i==j),int(i==(j+1)%5),int(i in (j,(j+1)%5)))
    return tuple(int(i==j and dot(f,u)==a) for a in A)
T={(i,u,j,f):row(i,u,j,f) for (i,u),(j,f) in product(X,Q)}
assert len(T)*3==135*50*3 and all(min(v)==0 for v in T.values())
for j,f in Q:
    assert len({tuple(T[i,u,j,f][a] for i,u in X) for a in A})==3
for t,w in ((1,(0,0,0)),(0,(1,0,0)),(0,(0,1,0)),(0,(0,0,1))):
    for (i,u,j,f),v in T.items():
        up=tuple((x+y)%3 for x,y in zip(u,w))
        off=dot(f,w) if f is not None else 0
        dest=T[(i+t)%5,up,(j+t)%5,f]
        assert tuple(dest[(a+off)%3] for a in A)==v
# For every label and question pair, verify the existence of actual mixed
# actions in thirds with total loss <=2/3, for every mark pair in that label.
def dual(i,f):
    if f is not None:
        return [tuple(int(j==i) for j in Z)] # fair three-way
    return [tuple(w*(j==i)+(3-w)*(j==(i+1)%5) for j in Z) for w in range(4)]
du={q:dual(*q) for q in Q}
for q,vecs in du.items():
    for j,v in enumerate(vecs):
        w=(j,3-j,0) if q[1] is None else (1,1,1)
        assert all(sum(a*b for a,b in zip(w,T[(i,u)+q]))==v[i] for i,u in X)
for k,q,r in product(Z,Q,Q):
    assert any(max(a[i]+b[(2*i+k)%5] for i in Z)<=2
               for a,b in product(du[q],du[r]))
# Two feasible primal one-letter upper vectors, in thirds.
verts=[w for w in product(range(4),repeat=3) if sum(w)==3]
for L in ({(i,u):(1 if i in (0,2) else 2) for i,u in X},
          {(i,u):(0 if i in (0,2) and u in U[:2] else 3) for i,u in X}):
    for q in Q:
        assert any(all(sum(a*b for a,b in zip(w,T[x+q]))<=L[x] for x in X)
                   for w in verts)
assert 13*F(1,3)**2>1
assert max(13+26*F(1,3),26+F(25,169))<27
for a in product(range(3),repeat=5):
    if all(a[i]+a[(i+1)%5]>=2 for i in Z):
        assert sum((1,F(1,3),F(1,13))[v] for v in a)<=F(29,13)
assert 65**2>5*29**2
# Optional exact optimum. At z in (14,15), 4 z^2-50 z-131=0,
# 16 z^2=200 z+524 and 16 z^3=3024 z+6550. Test affine remainders.
assert 4*14**2-50*14-131<0<4*15**2-50*15-131
assert 14**3>25**2 and 4*14**3>262
for z in (14,15):
    second=200*z+524
    third=3024*z+6550
    vals=(2*third+16*25,27*second,27*16*z,27*16)
    rhs=54*second+81*16*z
    assert 2*vals[0]+3*vals[3]==rhs==2*vals[1]+3*vals[2]
    for a in product(range(4),repeat=5):
        if all(a[i]+a[(i+1)%5]>=3 for i in Z):
            assert sum(vals[v] for v in a)<=rhs
print("PASS: direct 135 x 50 x 3 transitive separation and exact causal cut")
```
