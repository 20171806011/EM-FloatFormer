# Critical rounding: a written refinement, not a formal claim

Fix d >= 1 in the reset/flip model with returned receipts. Use the minimal
copy trajectory for each fixed public schedule. Let A be the tensor matrix
from the main note, lambda = phi^d, h = log2(lambda), and w the d-fold
tensor of the column (phi,1). Then w^T A = lambda w^T. Its smallest entry
is 1, its largest is lambda, and W = sum w = phi^(2d). Put P_t = w^T m_t
and M_t = sum m_t. All coordinates are positive, so

    W <= P_t,       M_t <= P_t <= lambda M_t.

Write e_t for the word on update t to t+1 and E_t for bits spent *before*
that update. Let r_t = 2^(e_t) m_(t+1) - A m_t. These integral remainders
lie between 0 and 2^(e_t)-1 in each coordinate. Thus

    P_(t+1) = 2^(-e_t) (lambda P_t + w^T r_t).                 (1)

## Unavoidable rounding

A run of l exact updates (zero remainder vectors) beginning at i costs
b = E_(i+l) - E_i, so A^l m_i = 2^b m_(i+l). The inverse of the one-bit
matrix is [[0,1],[1,-1]], integral. Its tensor power is an integral inverse
of A. Each coordinate of m_i is therefore divisible by 2^b and positive.
Consequently

    P_(i+l) = lambda^l P_i / 2^b >= lambda^l W.

If M_t <= C throughout the run, its length is at most
L(C) = log_lambda(lambda C/W). For C >= 2^d the expression is nonnegative.
In n updates with R nonzero remainder vectors there are at most R+1 runs
of exact updates. Hence R >= (n-L(C))/(1+L(C)). This argument is independent
of the timing or magnitude of public word widths.

## Fixed capacity

Taking logarithms of (1) and summing gives

    E_n = n h + log2(W/P_n)
          + sum_{t<n} log2(1 + (w^T r_t)/(lambda P_t)).       (2)

Nonzero terms in the sum contribute at least
delta(C) = log2(1+1/(lambda^2 C)). Thus for any admissible schedule

    E_n >= n h - log2(lambda C/W) + delta(C) (n-L(C))/(1+L(C)).

The same lower bound holds for a nonminimal implementation, by replacing
its copies by the canonical trajectory with the same widths. In particular
r(C) >= h + delta(C)/(1+L(C)) > h at every finite capacity.

For completeness the gap is O_d(1/C) from above. If C >= 2*2^d,
e=d+1 suffices for every update: the column sums of A are at most 2^d,
so total after division and rounding is at most C/2 + 2^d. Greedy pays a
positive width only when sum A m_t > C, and then lambda P_t > C.
Thus in (2) no summand exceeds log2(1 + (2^(d+1)-1)W/C), and the endpoint
logarithm is nonpositive. The bounds need not give the same order of the
gap.

## A balanced critical clock

Now fix E_t = floor(t h). Put J=ceil(h). Iterating (1) yields

    P_n = (lambda^n / 2^E_n)
          [ W + sum_{t<n} (2^E_t / lambda^(t+1)) w^T r_t ].

The outside factor is in [1,2). The summand coefficient is in
(1/(2 lambda), 1/lambda]. Since e_t <= J, with
K = 2 W (1+(2^J-1)/lambda) we have, for t <= n,

    M_t <= P_t <= K (n+1),       P_n >= W + R/(2 lambda).

Apply the exact-run bound at C = K(n+1). Then R is at least of order
n/log n, and so M_n >= P_n/lambda is also at least of order n/log n.
Consequently the **minimal** terminal state count under this public
schedule satisfies

    Omega_d(n/log n) <= M_n <= O_d(n),
    ceil(log2 M_n) / log2 n -> 1.

Both inequalities concern the least copy trajectory; larger controllers
are not claimed to fit the upper bound. This does not say the state count
is Theta(n), nor that all schedules of the same limiting average have this
width profile. The count of returned command bits is still d*n.

The integer replay computes floor(t h) without floating point: for k=dt>0
the Lucas integer L_k = phi^k + (-1/phi)^k gives floor(phi^k) = L_k for
odd k and L_k-1 for even k. Taking its binary length minus one suffices.
For d=1 after 1,024 updates the canonical vector is (306,189), i.e. 495
states / 9 internal bits with 710 disposal bits and 1,024 returned receipt
bits. For d=2 it is (538,333,333,206), i.e. 1,410 states / 11 internal
bits with 1,421 disposal bits and 2,048 returned receipt bits.

**Scope:** the one-bit exact divisibility implication is in Lean
(rf_exact_divisor). Tensor inversion, eigenweight arguments, inequalities
involving logarithms, and all limits here are written mathematics.
