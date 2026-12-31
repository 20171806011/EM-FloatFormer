# Focused independent referee report: Theorem N

**Verdict: PASS, conditional on the stated source theorem S.** No mathematical repair required. I checked §10 against §§1, 3–6, 7.4 and 8; I did not re-review H or take an infinite-model soundness statement as a substitute for finite extraction. Line references below refer to the 85-line §10 draft beginning “The additivity decision itself” (SHA-256 77F8A532C2BC68795FF4884CCA39F1FB69E5CA17BFC734A3C72013F1ED9B25C4). The proof works even when the violating Gibbs law is arbitrarily close to the passive boundary. There is a simpler direct verification of the auxiliary-component step below.

## Source and discount (lines 5–44)

* The new letter's cycle at a point of a model of size at most $N_0$ has length in $[1,N_0]$, so acceptance is zero there, not just bounded away from one. In the large-size no case, forgetting the fresh letter can only increase acceptance. In the yes case the direct product with a free $(N_0+1)$-cycle preserves the original fixed-point vector. Use the effective rational gap $0<\lambda\le1$ of S, or a smaller such bound, and compute **all** compiler constants for the enlarged test.
* Put $Z=\sum 2^{-l'}$. The candidate witness satisfies $ns=n\log M_h-\log Z-nP_0<0$. This is an exact identity, not a counting approximation. The upper-vector test (1.3) applies to each posterior of any split. For a main-word split, lift by the same kernel $Y\mid X$; average conditional entropies before discarding any slack. There is no requirement that a word fiber be uniform.
* For fixed posterior main cost $g$, put $D_p=l_p+C+\theta(g-C)+J_p-\zeta\theta$ in the notation of §6.2. The two **separate** lower bounds are
  \[
  (1-\sigma)(g+b_p)\ge D_p+(1-\theta)H',\qquad
  P_0\ge D_p+\theta H'.
  \]
  Indeed the discount on a Bayes cost is at most $\sigma(2B+2h)\le\zeta\le1$, paid at $\theta=0$ from the unit of penalty and at $\theta=1$ by the final term of $D_p$. The price bound here is on the Bayes value, not a single response's maximum price. Concavity of $g_b$ permits averaging the active inequality; take the minimum **after** averaging both. Using $C+C_b=P_0$ gives precisely the right side $H(X)-n\log M_0+ns'$ and the unchanged nonnegative $\Gamma$.
* With $H'=2048qB-1/2$, both $H'/2-8B$ and $H'/q-2B$ exceed one. Conditional on raw data the §6.3 correlation estimate gives $m_i\le4p_i^{\rm diff}$. The pair penalty minus the cost of replacing the active weight is at least $(H'/2-8B)p_i^{\rm diff}$. Thus (6.2) holds with $s'$, and $|a-a'|\le4s'$. Since $s<0$, $(1-4\zeta)s'<\zeta a$ with $1-4\zeta\ge1/2$. In particular $a>0$ **before dividing** and $s'\le a u^2/4$ for $u=u_*$. Nothing below divides by $s'$ or assumes a positive lower bound on $a$.

## Attacks on localization (lines 46–67)

1. **Selection of atypical signal or tag histories.** Conditional on the entire raw word, the active indicator is fixed before the paired histories. Ordinary first-side divergences on active signal steps sum in expectation to at most $2ns'$; Pinsker and weighted Cauchy–Schwarz give TV sum $\le n\sqrt{la s'}$. The exceptional count is $\le ns'$. Conditional modal disagreement is at least $(1-\tfrac34)(1-\max p)$ for the law $p$ of the history mode, and modes agree on ordinary steps. Freezing the modes therefore costs at most $4ns'$. This gives $\le na(l+5)u$ for signals and, without freezing, $\le2nau$ for tags. The Gibbs inequality at each frozen signal center gives (10.4) by multiplying the TV error by at most $S_a$; the other entropies need only their trivial maxima.
2. **Raw masks can depend on future true symbols.** An unconditional TV bound cannot simply be multiplied by the mask. For the sequential maximal kernel, given the whole true word, mismatch at step $j$ is $(p_x-1/q)_+/p_x$ on positive mass symbols, where $p$ conditions on the true past. This follows by drawing the true word first, using fresh conditional maximal kernels with no feedback into its continuation. The ideal raw marginals given both pasts are uniform. A positive numerator implies $p_x\ge1/q$, so this ratio is at most $q\,{\rm TV}_j$. The factor really can approach $q$: put excess $1/q^2$ on symbol zero alone and select that symbol via a later copy of it. Its conditional mismatch divided by TV is $q^2/(q+1)$. With the repeated raw mask $W_j$, the needed bound is
   \[
   q\sum_j E[W_j{\rm TV}_j]\le q\sqrt{(4na)\sum_j E{\rm TV}_j^2}
   \le qn\sqrt{2a s'}\le2qnau .
   \]
   The second factor uses the **unweighted** chain-rule raw deficit. Reversing the joint kernel with an independent seed preserves this joint expectation and the true raw word used by the center and mask maps. Summing the three edit bounds even gives $l+7+2q\le J_0$.
3. **No conditioning on a successful coupling.** The replacement of weights costs at most $4ns'(2B+H_0)$ by the Lipschitz property of the minority penalty. Move $r_a na$ left; $C-r_a=B+d_s$. At all-active sites compare with the ideal probe by subtracting $2B$ for each role edit, whether or not noise and edits are correlated. Conditional on raw data and seeds only, the ideal surplus is nonnegative: a non-Latin center field contributes at least $A/(2q)$ before the possible $\epsilon K$ loss, and if all are Latin the score is nonnegative. At mixed sites even a zero main cost leaves net surplus $\ge H'/q-2B\ge1$. All-passive sites have zero weight. The four charges are bounded by $na u$ times $1,S_a(l+5),4(2B+H_0),2BqJ_0$ respectively. This proves the $E_3$ estimate without charging inactive edits.
4. **Very rare random sets.** For the first two Latin roles with independent seeds, the nonconstant spectrum is bounded above by $(q-1)^{-2}$ (not the absolute spectral radius). For a bit of mean $p$, disagreement is at least $2(1-(q-1)^{-2})p(1-p)$. Rounding to the nearer endpoint thus costs at most twice the disagreement, which is supported on mixed sites. Consequently $|m'-na|\le2naE_3u\le na/2$. In particular, an attempted violation with $0<na<2/3$ is already impossible by integrality. For all other violations the denominator $m'$ is positive and at most $n$.
5. **Adapting the probe direction after rounding.** Freeze the center extension first. Treat outside raw slots as independent per-role seed data. Within $S$, when the previous mask was one, preserve the earlier ideal field and use the one-role lift; otherwise debit a whole changed position once. This costs at most $na(J_0+2E_3)u$ per role for every direction. The newly forced probe needs disjoint noise; the lifted true words do not. Dropping the penalty and $\Gamma$, changing the entropy term, weights and probes gives coefficient
   \[
   1+S_a(l+5)+2BE_3+2B(4+2E_3)+2Bq(J_0+2E_3)
   = E_4-2BE_3-4H_0 .
   \]
   After division the right side of (4.4) on $S$ is at most $2E_4u$. The subsequent §5 bounds are linear in that right side and its original coefficient in (4.4) is at least one. Hence the extracted permutations on the **same $m'$ points** have defect $\le2L_*E_4u\le\lambda/2$. This contradicts $v_{\le n}\le1-\lambda$ without taking an infimum over model sizes. In particular no quantitative gap at the entirely passive strategy is required.

## Joint decoding of the added component (lines 69–73)

The stated ensemble/minimax argument is valid: the dual lets the query depend on the old word; grouping by the query yields posteriors whose coordinate Bayes cost at that query is bounded by the maximum defining $g$. The reverse inequality follows from (1.3). The auxiliary conditional-entropy lower bound is independent of which split was used.

**Shorter independent verification.** For any combined strategy project onto the old responses, and for each old word $w$ choose a query $Q_w$ maximizing its old expected loss $l'(w)$ alone. Let $D^n$ denote the auxiliary shift draw at this query. For an upper vector $l$ and uniform independent auxiliary word $Z$,
\[
 E_Z 2^{-l(w,Z)}
 \le 2^{-l'(w)} E_Z 2^{-E_D\sum_i c(Z_i-D_i)}
 \le 2^{-l'(w)} E_D E_Z 2^{-\sum_i c(Z_i-D_i)}
 =2^{-l'(w)}4^{-n}.
\]
The second inequality is Jensen; no independence among shifts or between shifts and old responses is used. The query was fixed before averaging $Z$. Averaging $w$ and applying (10.2) proves the claimed bound; uniform is a permissible prior in $V_n$. Evaluating (8.1) at raw slope one gives $R_n\ge n$.

Conversely under **any** combined input law use the passive response and channel $D_i=Z_i-E_i\bmod 6$, with independent errors of law $p=(16,4,1,1,1,1)/24$ independent of the input. Its expected loss is $n(P_0+1)$ and information is at most $n(\log6-H(p))=n$. Decompose the strategy vectors into vertices as in §8.2; this preserves the mean and cannot increase information. Thus $R_n\le n$ even for dependent inputs. This concerns information rates, not a finite code of exactly $2^n$ labels.

## Strict side and classification (lines 75–85)

The six costs have tilted mean one and uniform mean three. In fact $\chi^2(U\Vert p)=15/8$, so $\mathrm{KL}(p_t\Vert p)\le(15/4)t^2$ in bits; 48 is safe. Since $f g=2t$ and $r_f/g=1-\beta$, the claimed upper bound is $1-2\beta t+48t^2\le1-\beta t$. Taking $t$ equal to the displayed minimum gives an effective rational margin, independent of knowing a perfect model's size. The rational fraction $f\le1/2$ permits repetitions with compatible lengths; type rounding toward the zero-cost symbol never requires excess budget. The old and new row zeros can be chosen simultaneously. Scaling both losses and budget as specified preserves the raw calculation and gives a transitive rational table.

For each fixed $b$, strict improvement is witnessed by the exact algebraic comparison $(2^{R_k})^b<(2^{R_b})^k$ for some $k$. In the nonhalting case the no-side inequality holds for all $n$, so the infimum is one, not merely bounded below for a finite initial segment. In either case it holds through $N_0$. With $N_0=b$ this proves both hardness claims; $b=1$ uses $R_C=R_1$. **Editorial only:** update §8.4's earlier disclaimer of completeness to point forward to §10.

## Reproducible arithmetic spot check

The following tests the coefficient identities, a nearly sharp selection factor, the tangent arithmetic, and a two-position correlated, query-dependent auxiliary strategy. The parameter tuples are arithmetic stress cases, not generated S instances. Finite tests do not replace the universal arguments above.

```python
from fractions import Fraction as F
from itertools import product

for q, l in ((32, 1), (64, 7), (256, 19)):
    S = 64*q*((1 << l)-1)
    B = 100*(S+10)
    h = (1 << 14)*q*B+4
    P = B+l*(q.bit_length()-1)+h-1
    H, J = F(h, 8), l+9+2*q
    assert min((H-1)/2-8*B, (H-1)/q-2*B) >= 1
    assert 2*q*B+2*h+4 <= 4*(P+1)
    base = 1+S*(l+5)
    A = base+4*(2*B+H)+2*B*q*J
    C = A*(1+8*B+4*B*q)
    bill = base+2*B*A+2*B*(4+2*A)+2*B*q*(J+2*A)
    assert C-bill == 2*B*A+4*H
    u = min(F(1), F(1)/(4*A), F(1, 5)/(4*31*C))
    z = u*u/8
    assert z/(1-4*z) <= u*u/4 and 2*A*u <= F(1, 2)
    assert 2*31*C*u <= F(1, 10)
    assert q-1 < 1/(F(1,q)+F(1,q*q)) < q
    d = B+F(1,2)
    saving = z*d/(4*h)
    g = P-d+saving
    beta = saving/g
    t = min(F(1,2), g/4, beta/100)
    assert 0 < 2*t/g <= F(1,2)
    assert (2*t/g)*(P-d)+1-2*t+48*t*t <= 1-beta*t < 1

c = (0,2,4,4,4,4)
p = tuple(F(1, 2**x)*F(2,3) for x in c)
assert sum(p) == 1 and sum(x*y for x,y in zip(c,p)) == 1
assert sum(c) == 18 and sum((x-F(1,6))**2/x for x in p) == F(15,8)
for old in product(range(3), repeat=2):
    def loss(a,b,j):
        # A shared fair coin chooses (j,j) or (j+1,j+2).
        return old[j]+(c[(a-j)%6]+c[(b-j)%6]+c[(a-j-1)%6]+c[(b-j-2)%6])//2
    total = sum(F(1, 2**max(loss(a,b,j) for j in (0,1)))
                for a,b in product(range(6), repeat=2))
    assert total/36 <= F(1, 16*2**max(old))
print("PASS: localization, tangency, and joint auxiliary checks")
```
