# A feasible critical-risk cache with large local-positive score energy

## Reverse-order translations, with no duplicate action values

For $t=j/J+u$, $0<u<1/J$, $j=0,\dots,J-1$, set
$$ a_J(t)=(J-1-j)/J+u.$$
At each knot put $a_J(j/J)=1-j/J$. The open intervals map bijectively by translations to disjoint open action intervals and the knots are bijected separately; thus the map is exactly one-to-one and onto, not just almost everywhere. It preserves uniform Lebesgue measure, has on each open interval slope $+1$, and obeys
$$ \sup_t|a_J(t)-(1-t)|\le 1/J.$$
It has no exact-action collisions, so the prior fiber-pruning argument removes no positive mass from it. Take $J=\lceil r^{-4}\rceil$.

## The actual original decoder and cache

Let $p=r^{2/7}$. If $Z\le p$, store nearest quantized values of $Z,F(S)$ at step $r/4$. The real decoder may take and ignore its one read; its squared risk conditional on this part is at most $r^2/4$. This part uses $O(p/r^2)$ distinct messages.

Otherwise partition $S$ into bins of width at most $h_0=r^{4/7}/4$, write $s_i$ for the left endpoint, $d_i=d(s_i)$ and $c_i=F(s_i)-d_i s_i$. Store $i$ and a quantization $q_m$ of
$$ W_i=Z+d_i V-d_i S $$
at step $\Delta=r^{8/7}/4$. This variable lies in a fixed bounded interval. Use the real decoder $B_t-d_iY$, where $B_t=q_m-tc_i$ only depends on the known message and query. Write $X=V-a_J(t)S$ and $\delta_t=T_t+d_i X-B_t$. The exact algebra is
$$ \delta_t=(W_i-q_m)-t(F(S)-d_iS-c_i)+d_i\bigl(1-t-a_J(t)\bigr)S.\tag{1}$$
Since $2\le d\le3$, $F''\le2$ on the physical $S$ support, and $S\le\log2<1$, the magnitude is at most $\Delta/2+h_0^2+3/J\le r\sqrt p/2$ for all sufficiently small $r$, uniformly including the query knots. The real error is $-\delta_t-d_i\sigma G$. Its bulk contribution to the unconditional squared risk is at most $(1-p)p r^2/4+(1-p)r^2$. The second bound uses independence of $S$ and the $Z$ split, along with $d_i\le d(S)$ and $\sigma^2D^2=r^2$. Add the direct strip's contribution $pr^2/4$: the total is at most $(1-p/2)r^2<r^2$ at every query. The bulk has $O((h_0\Delta)^{-1})=O(r^{-12/7})$ messages, as does the direct strip. No decoder uses the later fictitious variable below.

## Applying the wrong sign to this lawful source partition

Now use the **proof's** source bins of width $h=r^{7/25}$ (up to the last outer interval), with anchor derivative $d_*=d(s_*)$. In the old per-piece rule $g=d_* / a'_J$, so $g=+d_*$ away from query knots. Take $\lambda=r^{26/25}\le r$ and introduce the fictitious observation
$$ Q_+=T_t-d_* X+\lambda E,\qquad E\sim N(0,1)\text{ independent of everything else.} $$
The proof-only residual observed via $(Q_+,Y)$ is
$$ U=Q_++(d_*+d_i)Y-B_t=\delta_t+(d_*+d_i)\sigma G+\lambda E.\tag{2} $$
Fix a bulk message, proof source bin and query, with nonzero cell probability $p_c$. Conditional on these coordinates the two noises stay independent standard normals, while $\delta_t$ is a source function with $|\delta_t|\le r/2$ for small $r$. Write $L=\mathbb E[G\mid Q_+,Y,\mathrm{cell},t]$. Since $U$ is measurable in the conditional observation coordinates, (2) implies
$$ \mathbb E[LU/r\mid \mathrm{cell},t]=\mathbb E[GU/r\mid \mathrm{cell},t]=(d_*+d_i)\sigma/r\ge 4/D. \tag{3}$$
Also $\mathbb E[L^2\mid \mathrm{cell},t]\le1$ and $\mathbb E[(U/r)^4\mid \mathrm{cell},t]\le C$ uniformly, by conditional Jensen and the normal moments. For $\mathcal B=\{|U|\le Ar, |Y|\le3\}$, take $A$ a fixed large constant; the omitted contribution in (3) is bounded in magnitude by $C\Pr(\mathcal B^c\mid \mathrm{cell},t)^{1/4}$ via two applications of Cauchy–Schwarz. This quantity can be made uniformly smaller than $2/D$ by the fourth moment of $U/r$ and the Gaussian tail of $Y$ (the noiseless sensor mean is uniformly bounded). Thus $\mathbb E[|L|\mathbf1_{\mathcal B}\mid\mathrm{cell},t]\ge 2/(AD)>0$ for small $r$.

Let $w_c(q,y;t)$ be the joint conditional density multiplied by the original cell probability $p_c$, so it is the unnormalized subprobability density used in the old proof. By Gaussian differentiation,
$L w_c=-\sigma\partial_y w_c$, with $q$ held fixed. The region $\mathcal B$ in $(q,y)$ has area exactly $12Ar$: at each $y\in[-3,3]$ the allowed $q$ form a band of width $2Ar$, with center $B_t-(d_*+d_i)y$. Therefore Cauchy–Schwarz on that real band gives
$$ \int_{\mathbb R^2}|\partial_y w_c|^2\,dq,dy\ge c\frac{p_c^2}{\sigma^2 r}\ge c'\frac{p_c^2}{r^3}.\tag{4}$$
The constants are uniform in the query and cells. Fine coding bins of width $h_0<h$ intersect at most two consecutive proof bins up to zero-mass endpoints; thus there are at most $2N$ nonempty bulk cells. Their masses sum to $1-p$. Consequently $\sum_c p_c^2\ge(1-p)^2/(2N)$. Integrate (4) in uniform $t$ and sum the bulk cells:
$$ \sum_c\int_0^1\!\int_{\mathbb R^2}|\partial_y w_c|^2\,dq,dy\,dt
\ge c/(N r^3)\ge c' r^{-9/7}. $$
All other cells only increase the energy. In particular this disproof uses an actual admissible refinement count and genuine prior, not just an oscillatory test function unrelated to a cache. It does not show that a derivative estimate made with a different gain is false.
