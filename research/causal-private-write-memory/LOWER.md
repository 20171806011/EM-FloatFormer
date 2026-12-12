# The unary lower bound: a finite Markov clock costs names

A state may be unlikely to recur exactly when it would be harmful. Pumping the deterministic unary path is therefore not a lower bound for the fixed-word expectation in [this model](MODEL.md). The following argument is finite. No stationary distribution, mixing time, stopping-time exchange or infinite series is required.

## 1. An estimator lemma for any homogeneous finite chain

Let $I_n$ have any initial distribution and transition matrix $K$ on $m$ names. Fix $1/2\le q<1$. Suppose that for every finite $L$ there is a scalar table $z_i$ with
$\mathbb E (q^n-z_{I_n})^2\le d$ for $0\le n<L$, where $d\ge0$ is independent of $L$. Then

$$
\frac1{64}\le m\,[6d+4(1-q)]. \tag{1}
$$

Only one sufficiently long finite test is needed. Choose $L$ with $q^L<\min(1-q,1/8)$. Put $w_{ni}=\Pr(I_n=i)$ and

$$
W_i=\sum_{n<L}q^n w_{ni},\qquad
y_i=\frac{\sum_{n<L}q^{2n}w_{ni}}{W_i},
$$

using 0 at zero mass. Then $0\le y_i\le1$ and for every fixed function $b$ of the name,

$$
\sum_{n<L}q^n\mathbb E[(q^n-y_{I_n})b(I_n)]=0.
\tag{2}
$$

This table is only an analytical comparator, not a source of free time. It minimizes weighted squared error. Write $D_n=\mathbb E(q^n-y_{I_n})^2$, $S=\sum_{n<L}q^nD_n$. Then $(1-q)S\le d$ and $D_L\le1$.

### Upper bound on the sum of squared changes

Expand $q^{n+1}-y_{I_{n+1}}=q(q^n-y_{I_n})+(q y_{I_n}-y_{I_{n+1}})$. The cross terms vanish **after weighting and summing**, by (2) with $b(i)=2q\sum_j K_{ij}(qy_i-y_j)$. Homogeneity and the absence of a hidden persistent seed are essential here. Telescoping gives the exact identity

$$
D_0+q\sum_{n<L} q^n\mathbb E(qy_{I_n}-y_{I_{n+1}})^2
=(1-q^3)S+q^L D_L .
\tag{3}
$$

Replace $qy_{I_n}$ by $y_{I_n}$. Since $(a+b)^2\le2a^2+2b^2$ and $|y_i|\le1$,

$$
B:= D_0+q\sum_{n<L}q^n\mathbb E(y_{I_n}-y_{I_{n+1}})^2
\le6d+4(1-q).
$$

The two extra terms come from the endpoint and the geometric sum of $(1-q)^2$. Using (3), the stronger upper estimate with $(1-q)S$ in place of $d$ also holds.

### Lower bound from the finite set of levels

Sort the distinct $y_i$ together with 1 in descending order. Let $V_i$ be the sum of squared adjacent gaps down from 1 to $y_i$. There are at most $m$ gaps. Cauchy's inequality and nonnegativity give

$$
0\le V_i\le(1-y_i)^2,\qquad
mV_i\ge(1-y_i)^2,\qquad
V_j-V_i\le(y_i-y_j)^2 .
$$

These estimates also follow by inserting one new minimum at a time, as in [Stairs.lean](Stairs.lean). Charge $D_0$ for the initial potential. Telescoping over the actual transitions and dropping the nonnegative endpoint yields

$$
mB\ge (1-q)\sum_{n<L}q^n\mathbb E (1-y_{I_n})^2 .
$$

The first moment in that same measure is, by (2),

$$
(1-q)\sum_{n<L}q^n\mathbb E(1-y_{I_n})
=(1-q)\sum_{n<L}q^n(1-q^n)
=\frac{(1-q^L)(q-q^L)}{1+q}\ge1/8 .
$$

The total mass is at most 1. Using $x^2\ge x/4-1/64$ gives $mB\ge1/64$. This proves (1). See [MarkovPrice.lean](MarkovPrice.lean). No independence of successive $I_n$ is assumed.

## 2. Transferring the physical error to the discounted target

Set $a=\delta^{2/(p+2)}$, $q=1-a^p$, $x_n=(1+n)^{-1/p}$. First suppose $a^p<1/2$. We claim

$$
a|q^n-q^k|\le4p\,|x_n-x_k|. \tag{4}
$$

For $n\le k$, write $s=1+n,t=1+k$. The elementary geometric bound $1-q^j\le j(1-q)$ gives

$$
t(q^n-q^k)\le (t-s)q^n[1+s(1-q)] .
$$

Indeed use $t=s+(t-s)$, bounding the first part by $s q^n(k-n)(1-q)$ and the second by $(t-s)q^n$. Also $(t-s)x_n\le pt(x_n-x_k)$ by the finite difference of powers, and $a\le x_n[1+s(1-q)]$ by taking $p$th powers. Finally,

$$
q^n[1+(1+n)(1-q)]^2\le q^n[2+n(1-q)]^2\le4.
$$

The last expression is nonincreasing by $q[X+(1-q)]^2\le X^2$ for $X\ge2$. Combining proves (4), including equality of dates.

For the actual stop plan of name $i$, write $E_i(x)$ for the normalized excess. Pick $k_i$ minimizing $E_i(x_k)$ over $0\le k\le L$ and use the auxiliary estimate $z_i=q^{k_i}$. From the one-read loss identity, for every $n<L$,

$$
\|V(x_n)-V(x_{k_i})\|^2 \le 2E_i(x_n)+2E_i(x_{k_i})\le4E_i(x_n).
$$

By (4) and the lower chord bound $4|x-y|/5$ we obtain

$$
a^2(q^n-z_i)^2\le100p^2 E_i(x_n).
$$

Take the expectation under the actual name distribution *at $n$*. The physical guarantee gives $d=100p^2\delta^2/a^2=100p^2a^p$ in (1). No individual realized name was assumed accurate. Hence

$$
m\ge \frac{a^{-p}}{64(600p^2+4)} .
$$

When $a^p\ge1/2$ the same estimate is trivial from $m\ge1$. This proves the unary bound and therefore the all-word lower bound. The formal chain runs through [Proxy.lean](Proxy.lean) and [PrivateLower.lean](PrivateLower.lean).
