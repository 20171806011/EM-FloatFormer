# Role-selective realization is a common-isotropy problem

## 1. Input law and resource choices

All vector operations in this note are over \(\mathbb F_2\). There are \(m\ge1\) role bits \(X_i\), taken independently fair, and an independent, uniform calibration word \(W\in\mathbb F_2^d\). Fixed public degree-at-most-two corrections are \(q_i(W)\), with \(q_i(0)=0\) (a constant can be absorbed by changing the sensor's origin). Let hidden errors \(\eta_i\sim\operatorname{Bernoulli}(\rho_i)\), \(0<\rho_i<1/2\), be independent of \(X,W\). Observe the sealed, read-only vector
\[
   Z=(b,W),\qquad b_i=X_i+q_i(W)+\eta_i.
\]
The sensor records raw bits, not the inferred roles. A role intervention toggles \(X_j\) while holding \(W,\eta\), all other \(X\), and the reader's independent seed fixed. It toggles only \(b_j\). A selective predictor for role \(i\) is unchanged by every such spectator intervention and flips under its own intervention. Because \(X\) is uniform and fully independent, \(Z\) is uniform, \(\eta\) is independent of \(Z\), and the full-cache Bayes decision is uniquely
\[
     f_i(Z)=b_i+q_i(W).
\]
Thus \(\Pr(\widehat X_i\ne X_i)=\rho_i+(1-2\rho_i)e_i\) with clean decision error \(e_i=\Pr(\widehat X_i\ne f_i(Z))\). The Bayes risk is positive, and exact attainment means zero *excess* under the fixed noise. In this full-support model, exact decisions are selective and induce selective posterior scores taking the two values \(\rho_i,1-\rho_i\).

There are three distinct prices:

1. **Shared linear seal.** Replace \(Z\) by \(\pi Z\), where \(\pi\) is a fixed explicit binary linear sketch. Charge rank in stored bits. Its contents are immutable. Any computation after this compression is allowed.
2. **Shared reads before the role is announced.** Select a binary linear form of the original seal, get one bit, repeat. The next mask can depend on previous answers, but not on a future query. Charge the worst-case number of bits read. The final transcript/retained label must suffice for every possible late role, with no additional original-cache access.
3. **Role-conditioned reads.** Same linear-bit probe interface, but allow the mask to depend on the specified role and optionally on earlier probe answers in that request. Each query starts with the same unchanged seal. We price separate fresh requests, not an accumulation of answers from earlier queries.

A probe is **only one explicit linear form**; its binary mask is charged as public readout description and can be evaluated by addressed XORs. No single probe evaluates an arbitrary nonlinear statistic, sees a hidden bit or reads multiple masks at once. All immutable source bits and program parameters are distinct from readout state. A physical implementation may charge up to a full scan of the stored vector per probe; this note gives bit-access bounds, not memory-bus performance or a time lower bound on general RAM. We use known correction coefficients, not learning/prompt tuning or an arbitrary hidden table. The exact and approximate results below hold against independent public/private randomization; except where stated, the shared linear seal is fixed.

## 2. Main frontiers

Define alternating bilinear forms \(B_i(u,v)=q_i(u+v)+q_i(u)+q_i(v)\), their ranks \(2t_i\), joint radical
\[
 U=\{v:B_i(w,v)=0\text{ for every }w,i\},
\]
and
\[
 \nu=\max\{\dim L: B_i(u,v)=0\text{ for every }u,v\in L\text{ and every }i\}.
\]
The latter is a common totally isotropic dimension, not a dimension computed independently per role.

| Resource | Exact simultaneous role-selective Bayes threshold |
|---|---:|
| Shared linear seal (equivalently fixed pre-query probes) | \(m+d-\dim U\) |
| Adaptive pre-query probes | \(m+d-\nu\) |
| Adaptive probes once role \(i\) is known | \(t_i+1\) |
| Nonadaptive probes once role \(i\) is known | \(2t_i+1\) |

The shared optimal linear seal and the entire list of optimal post-reveal role depths **can be realized together**. The optimal pre-reveal adaptive scheme can also read this smallest exact-capable linear seal. By contrast an unrestricted nonlinear stage may precompute \(f_1,\ldots,f_m\) and store just \(m\) bits if unrestricted access/computation is allowed upstream. Fewer than \(m\) such bits cannot encode every response vector. That is a different resource promise.

For one known role, define \(A=1-2e_i\) (the correct-minus-wrong probability in the clean problem). With at most \(k=0\) probes, \(A^*=0\). For \(k\ge1\) the exact values are
\[
   A_{\rm ad}^*=2^{-\max(0,t_i+1-k)},\qquad
   A_{\rm fixed}^*=2^{-\max(0,t_i-\lfloor(k-1)/2\rfloor)}.
   \tag{1}
\]
The optimal policies in (1) are selective despite their errors. Thus the bound does not cheat by sacrificing spectator invariance. In the strict noisy model the corresponding risk is \(\rho_i+(1-2\rho_i)(1-A^*)/2\).

## 3. The exact common linear seal

Write \(f=(f_i)_i\). Translating the cache by \((a,v)\) changes a response by
\[
 f_i(b+a,W+v)+f_i(b,W)=a_i+q_i(v)+B_i(W,v).
 \tag{2}
\]
This vanishes at every \(W\) iff \(v\in U\) and \(a_i=q_i(v)\) for all \(i\). Thus the full simultaneous stabilizer \(K\) is the graph of \(q|_U\), which is linear and has dimension \(\dim U\). Any sketch \(\pi\) preserves the exact decision vector iff
\[
        \ker\pi\ \subseteq\ K=\{(q(v),v):v\in U\}.
 \tag{3}
\]
Necessity follows from equal observations on each kernel translate; sufficiency follows by taking the response from any representative of the coset. Choose \(\ker\pi=K\) to attain the stated rank. Compute \(U\) by eliminating the stacked polar matrices and encode the graph kernel by linear equations. The factors-of-cache proof is algebraic; no exponential lookup table is required.

For an explicit view of the shared seal and later selectors, write each correction in pair-standard form
\[
 q_i(W)=\ell_i(W)+\sum_{j=1}^{t_i} x_{ij}(W)y_{ij}(W).
 \tag{4}
\]
This follows by eliminating a vector pair of nonzero polar product, splitting its perpendicular space, and recursing. The remaining restriction on the radical is linear. The essential pair forms vanish on that role's radical and hence on \(U\). Also \(b_i+\ell_i(W)\) vanishes as a linear form on \(K\), since \(\ell_i(v)=q_i(v)\) on \(U\). All masks used by the single-role optimal construction therefore factor through any exact-capable shared linear seal, at the same probe count. A deterministic decoder chooses the role's public program, not a role-dependent encoding.

## 4. Shared adaptive reads and the common-isotropy obstruction

Fix a seed. A transcript of \(k\) linear questions, even chosen adaptively, defines an affine leaf \(z_0+V\): for the sequence of answers fixed by that transcript, the masks are fixed and the transcript imposes their equations. Thus \(\dim V\ge m+d-k\). All roles must be constant on the leaf if it produces an exact readout. If \(V\) contains \((a,0)\) with \(a\ne0\), a target role changes while the transcript does not. Hence the projection \(V\to W\) is injective. Its range \(L\) has dimension \(\dim V\), and \(V\) is the graph of a linear map \(h:L\to\mathbb F_2^m\). On the leaf centered at calibration \(W_0\), (2) implies
\[
   h_i(v)=q_i(v)+B_i(W_0,v)\quad(v\in L).
 \tag{5}
\]
Since the left side and the second term on the right are linear, all \(q_i|_L\) are linear. Equivalently \(L\) is isotropic for all \(B_i\). This proves the necessary bound \(m+d-k\le\nu\), **for each nonempty exact leaf**, so it also applies to the expected count of an exactly correct variable-length protocol. Full support makes zero error force the property on every possible input; almost every fixed seed must be exact.

For sufficiency choose a common isotropic \(L\) of dimension \(\nu\). Ask the \(d-\nu\) fixed parity bits specifying \(W\bmod L\). From the answers, form a canonical representative \(W_0\). On that coset the derivative in (5) is linear in \(v\in L\). Extend it to a linear form \(g_i\) on the whole \(W\) space by solving the constraints on an explicit basis of \(L\). Then one dependent probe per role, \(b_i+g_i(W)\), gives \(f_i\) after adding the known \(g_i(W_0)+q_i(W_0)\). The sequence knows no query and can retain the resulting \(m\) bits for the later role. No unknown calibration is supplied by the query. Gaussian elimination computes \(W_0\) and the extension, and the role mask generator uses the known polar matrices. Condition (3) remains compatible: a largest \(L\) contains \(U\) (adding \(U\) preserves isotropy), so the initial coset masks vanish on \(U\), and \(g_i(v)=q_i(v)\) on \(U\). All the resulting raw-cache masks vanish on \(K\), as required to operate using the smallest exact linear seal.

### Graph calibration, identical marginal budgets and unequal shared ones

Let \(G\) be a public graph on the \(d\) calibration coordinates with one role per edge, \(q_{uv}(W)=W_uW_v\). Each role has \(t=1\); \(U\) is spanned by isolated vertex directions. The common invariant is
\[
       \nu=\alpha(G),\qquad k_{\mathrm{shared,ad}}=m+\tau(G),
 \tag{6}
\]
where \(\alpha\) is maximum independent set size and \(\tau=d-\alpha\) is minimum vertex cover. An independent set provides a common isotropic coordinate space. Conversely, on any common isotropic \(L\), consider restricted coordinate forms \(\phi_v:L\to\mathbb F_2\). If two adjacent forms are nonzero and distinct, some two directions in \(L\) give a nonzero two-by-two determinant, which is exactly that edge polarization. The restricted coordinate forms span \(L^*\); choose \(\dim L\) independent ones at vertices. They are nonzero and distinct, hence an independent vertex set. The cover implementation of the upper bound is especially transparent: read \(W_v\) for each cover vertex, then for each edge use one parity probe \(b_{uv}+W_vW_u\) with its coefficient \(W_v\) **already known**, not an oracle for the product.

The 6-vertex star and 6-vertex path each have five roles, no radical, the same full-cache Bayes error per role, individual adaptive depth 2 and nonadaptive depth 3. Both need rank 11 for a fixed linear common seal. With shared adaptive probes before the role arrives the star takes only **6** bits and the path **8**. Those numerical differences are not visible from the per-role ranks and risks or from their common radical. Finding the optimal shared schedule from a general graph contains minimum vertex cover (Karp's node-cover problem), even though verifying a proposed common \(L\) and compiling its masks are polynomial in the descriptor size. No polynomial optimal optimizer is claimed.

## 5. Exact risk when the role is already known

Under (4) transform that role's problem to a fair independent bit \(c=b_i+\ell_i(W)\) and \(2t\) uniform essential coordinates with goal \(c+\sum_{j=1}^t x_jy_j\), \(t=t_i\). Other transformed coordinates are independent and irrelevant. For a lower bound condition on them, granting any benefit of freely knowing their values; for an upper bound ignore them. The following analysis therefore uses \(N=1+2t\) actual relevant bits. Relaxing lower bounds to all decoders, selective or not, is safe since our attaining policies satisfy selectivity.

### Adaptive

At a leaf with at most \(k\) equations, if its direction contains the pure \(c\)-flip, conditional bias is zero. Otherwise projection of its direction onto the \(2t\) calibration bits is injective, with codimension \(j\le k-1\). The \(c\) term restricts to an affine function on its image. Restricting a bilinear form to a codimension-\(j\) subspace reduces its rank by at most \(2j\) (in a basis adapted to the subspace, deleting one row and one column drops rank by at most two). The restricted quadratic sign has magnitude of mean at most \(2^{-\max(0,t-j)}\). Indeed its polarized rank is even; split off that many symplectic coordinate pairs and a radical, as in (4). Any nonconstant linear term on the radical makes the mean zero; otherwise each pair contributes absolute mean \(1/2\), even after an arbitrary affine shift. Thus every leaf has bias bounded by \(A_{\rm ad}^*\) in (1). Average over leaves and seeds.

To attain, for \(k\ge1\) read \(\ell=\min(t,k-1)\) of the \(x_j\), then read \(c+\sum_{j\le\ell} (\text{observed }x_j)y_j\) as one mask. Predict that bit. Each missing independent product equals 1 with probability \(1/4\), so its sign correlation is \(1/2\), giving \(A=2^{-(t-\ell)}\). The final mask contains no spectator role coordinate in the standard coordinates.

### Nonadaptive

With \(k\ge1\) fixed linear probes, suppose the actual rank is \(r\le k\). If none involves \(c\), the best bias is zero. Otherwise reduce the rows to one measurement \(c+g(x,y)\) and \(j=r-1\) pure calibration measurements. The homogeneous direction \(H\) of a calibration coset has \(h=2t-j\) dimensions in a nondegenerate symplectic space. Let its own radical have dimension \(u\). Then the restricted rank on \(H\) is \(h-u\). Across the uniformly likely cosets, the linear term on the radical varies by the map \(z+H\mapsto B(z,\cdot)|_{\operatorname{rad}H}\). It is well-defined because these vectors are orthogonal to \(H\), and surjective by nondegeneracy of the ambient form. The affine term caused by \(g\) does not affect this surjectivity. Hence a fraction exactly \(2^{-u}\) of cosets have no nontrivial linear term on the radical; other cosets have bias zero. The absolute bias on those viable cosets is \(2^{-(h-u)/2}\). The extra measured bit \(c+g\) is itself fair and independent of the calibration coset, so the average optimal bias is
\[
     2^{-u}2^{-(h-u)/2}=2^{-t+(j-u)/2}.
\]
Here \(u\equiv h\equiv j\pmod 2\), giving \(A\le 2^{-t+\lfloor j/2\rfloor}\), capped at 1. This holds for smaller-rank probes and averaging over independent choices of masks. The exact upper reads \(c\) and both coordinates of as many full pairs as possible, using at most \(1+2\min(t,\lfloor(k-1)/2\rfloor)\) probes, then predicts from the retained products. This achieves (1), selectively.

## 6. A positive risk gap below shared exact thresholds

The shared conditions are not artifacts of demanding a literally exact posterior under a full-support noise law.

* For any **fixed** linear seal of rank \(<m+d-\dim U\), choose a kernel direction not in (3). For some role, (2) is a nonzero affine function of uniform \(W\), hence toggles the correct decision on at least half the translated pairs. A predictor with the same observed seal cannot be right on both sides of a toggled pair. Averaging the translation involution gives \(e_i\ge1/4\) for that role. With a free seed selecting the low-rank seal, the failed role may vary, but \(\sum_i e_i\ge1/4\).
* For \(k<m+d-\nu\) shared adaptive probes, every nonempty leaf lacks simultaneous purity. Some \(f_i\) is a **nonconstant degree-at-most-two** function on that leaf. Its absolute bias is at most \(1/2\): a nonzero purely linear part has mean zero and positive polar rank is at least two. Conditioned on the leaf, some role incurs clean error at least \(1/4\). The role may vary per leaf. Summation and averaging over seeds gives \(\sum_i e_i\ge1/4\), hence \(\max_i (R_i-\rho_i)/(1-2\rho_i)\ge1/(4m)\).
* The \(1/(4m)\) shared gap is sharp in general: for \(m\) disjoint edges, the exact shared adaptive depth is \(2m\). At depth \(2m-1\), with a fresh independent uniform choice of ignored edge (not leaked after sealing), fully correct the other \(m-1\) roles using two probes each and answer the ignored role from \(b_i\) alone. Its clean conditional error is \(1/4\), making every role's average \(1/(4m)\). Predictions are spectator-invariant and target-responsive with the seed fixed. With deterministic linear masks, dropping one calibration coordinate for a chosen matching edge similarly attains the \(1/4\) worst-role clean gap when one bit short of the optimal linear rank.

**Whole answer vector.** At the deficient shared adaptive budget, the same leaf argument yields the stronger event bound \(\Pr(\hat f=f)\le3/4\) for clean predictions from the transcript: matching the whole vector requires matching the role whose conditional bias is at most \(1/2\) on that leaf. The disjoint-edge example attains \(3/4\). If the physical sensor errors are also mutually independent, the best possible noisy joint success from full cache is \(C=\prod_i(1-\rho_i)\). Whenever a nominal decision vector is wrong at any coordinate, the conditional noisy success is at most \(C\max_i[\rho_i/(1-\rho_i)]\), so a deficient read budget obeys
\[
  \Pr(\widehat X=X)\le C\left[\frac34+\frac14\max_i\frac{\rho_i}{1-\rho_i}\right].
\]
For equal \(\rho_i\) the disjoint-edge example also attains this bound one probe short. In particular two roles at \(\rho=1/8\) fall from \(49/64\) joint success with four probes to at most and exactly \(77/128\) with three. The conclusions for marginal risk above did not require mutual independence of the error vector.

Weakening the architecture to unrestricted nonlinear reads would change these budgets; weakening the objective to distributional average invariance would be a different gate. The result removes the hidden assumption that individually accessible Bayes decisions can all be reached by a single cheap pre-query readout. It identifies a **jointly affine direction space**, not just an information count. A more general theorem would need to characterize common low-loss affine restrictions or another explicitly computable readout geometry for nonquadratic families. Independent-cache equality alone cannot provide that certificate. There is no inference about any particular empirical system here.

