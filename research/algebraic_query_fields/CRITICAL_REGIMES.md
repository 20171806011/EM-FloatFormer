# Which changes can actually threaten the saving?

## 1. A uniform sufficient condition in a fixed field

The quantitative quotient construction gives, for a finite Q_r in one
FIXED K subset R, with common integral denominator D_r and conjugate
product P_r,

    b <= (7/8)L_epsilon+d log2 D_r+2 log2 P_r+O_K(log L_epsilon).

It applies independently at each r; no union bound over the queries is
needed because risk is a supremum of individual expected errors. If

    d log2 D_r+2 log2 P_r=o(L_epsilon),                  (1)

then the upper leading coefficient remains7/8. With endpoints included,
the inherited lower bound makes it matching. For example, rational grids
with subpolynomial denominators, or number-field query families with only
polylogarithmic denominators and conjugate sizes, are covered. This is a
sufficient condition, not a converse; degree and the chosen basis stay
fixed in this uniform statement. The simple offset route also proves this
when log G_r=o(L_epsilon), since its small-H condition then holds eventually.
The quotient route does not require H to tend to zero.

## 2. Cardinality and algebraic height alone cannot cause a phase change

Here is a rigorous counterexample to those two proposed diagnostics. Let
Q_0 be any fixed finite algebraic family with endpoints and let S_r be ANY
subset of [0,1] lying within distance r/8 of Q_0. It may be uncountable.
For each t in S_r choose a nearest representative q(t) in Q_0, with a fixed
tie order. Use the Q_0 cache and its decoder for q(t), including action

    a=q(t),

not a=t. This is still one admissible original sensor read and one action
per complete message and actual query. Since F(s)<=3,

    |T_t-T_q|<=3r/8.

The original code has MSE<=5r^2/16, uniformly in source state and q.
The pointwise inequality (f+g)^2<=2f^2+2g^2 gives

    E[(estimate_q-T_t)^2]
      <=2*(5r^2/16)+2*(3r/8)^2=29r^2/32<r^2.           (2)

Transfer.risk_transfer proves this expectation inequality on an arbitrary
probability space under the stated integrability and perturbation bounds.
The clipped outputs and bounded targets ensure the integrability required
here. Selection of q(t) is a measurable finite nearest-point partition.

For instance, for small r,

    S_r={0,1} union [1/2-r/8,1/2+r/8]

is an UNCOUNTABLE set of questions with matching coefficient7/8. Each
interval contains rational numbers of arbitrarily large denominator and
algebraic numbers of unbounded height, as well as transcendental numbers.
Thus neither query count nor coefficient height by itself forces loss of
the saving. This does NOT cover a fixed positive-length interval: these
neighborhoods shrink with r. A fixed new separated transcendental query
is not supplied by this perturbation argument. The mechanism is geometric
redundancy of nearby targets, not arithmetic recovery at a new direction.

## 3. The next clean distinction

A growing family that spreads over a fixed interval remains a serious
candidate obstruction, but large cardinality alone does not describe it.
The other clean test is a FIXED transcendental query separated from the
known algebraic questions. The present norm proof stops there: multiplication
by that coefficient does not preserve any finite-dimensional number field.
That failure is only a limit of this proof. It is not a lower bound on
all nonlinear finite-message encoders.

A deliberately bold conjecture is that every FIXED finite real query set,
even one containing transcendental numbers, still admits coefficient7/8.
Intuition: the cache can be an address offset whose projections are designed
for just those finitely many future questions; algebraic norm may be one
sufficient way to achieve this geometry rather than a necessary mechanism.
The opposite hypothesis, that a fixed transcendental direction already
forces a positive extra coefficient, is also compatible with this work.
NEXT_TASK.md defines a concrete test and stopping conditions instead of
asserting either hypothesis as a theorem.
