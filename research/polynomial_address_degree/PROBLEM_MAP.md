# The same memory can be usable or unusable depending on its reader

The new result is the fixed-cache degree exponent in ORBIT_LOWER.md and
UPPER_BOUND.md. The probability decompositions below are INHERITED, not
new discoveries or new formalization claims. Their exact laws, actual-
measure Lean proofs and written operational boundary are in
[POSTERIOR_AND_LIMITS.md](../sensor_bin_certificates/POSTERIOR_AND_LIMITS.md).
Historical circuit/source limitations remain as recorded in SOURCES.md.

For known mechanism, let I contain exactly the counted message, revealed
query, selected action, one observed Y and allowed independent seeds.
For a chosen policy and reader g, squared risk decomposes into

    E Var(T | I) + E [g(I) - E(T | I)]^2.

The first term describes unavailable state information GIVEN this whole
experiment. It is not necessarily a loss caused only by compression:
sensor noise and information absent at the encoder can also contribute.
The second term is the reader's failure to compute the correct answer
from information actually available. Changing the action changes I and
therefore both terms; the identity does not assume actions are fixed
across alternative policies.

| Obstruction | What would distinguish it | Intervention with a chance to help | What cannot be concluded |
|---|---|---|---|
| State remains uncertain even with the correct mechanism | Positive posterior variance for the target under the available cache and observations | A different cache or genuinely informative new observation | More arithmetic on the same information cannot remove that variance |
| Information is available but the allowed reader cannot use it accurately | A sufficiently expressive reader succeeds while the restricted class has a proven gap | A different operation or a higher-degree reader | A larger class alone does not identify an unknown mechanism or restore lost state |
| Feedback has not identified the right mechanism | Two mechanisms have identical laws for all existing probes but different target means | A probe whose likelihoods differ in a task-relevant direction | Recomputing the same feedback cannot distinguish identical feedback laws |

This stage makes the second row quantitative in a KNOWN mechanism. With
one fixed 7/8 cache and the same one read, a raw polynomial reader exists
at degree O(epsilon^(-1/4) sqrt(log(1/epsilon))). Every raw polynomial reader
for that cache, even with free message/query-dependent action choice,
requires degree Omega(epsilon^(-1/4)/sqrt(log(1/epsilon))). The low-risk
trigonometric intermediary is not secretly called a polynomial: it is
replaced by an explicit real polynomial with a global Gaussian L2 bound.

It would be incorrect to say the cache has zero posterior variance. What
is proved is sufficient accuracy at the requested scale for an expressive
reader, and an additional degree requirement for a restricted one. It
would also be incorrect to give this degree lower bound to a jointly
redesigned encoder: the repeated-cache orbit is code-specific.

For the EXPLICIT extension with unknown binary mechanism Theta, write
w=P(Theta=0|I), m_i=E[T|I,Theta=i], V_i=Var(T|I,Theta=i). The inherited
pointwise decomposition is

    w V_0 + (1-w) V_1
      + w(1-w)(m_0-m_1)^2
      + [g(I) - (w m_0+(1-w)m_1)]^2.

The three terms are state uncertainty given the mechanism, relevant
mechanism uncertainty, and implemented-reader error. A new observation
may simultaneously inform state and mechanism; no general claim of
strict non-substitutability is made without specifying the experiment.
When m_0=m_1 for the intended tasks, mechanism ambiguity need not matter.

## Storage and operation accounting

Any source-dependent weight block is part of the counted message. A
finite list of globally shared coefficients/operators and the rule for
selecting one from the message can implement the reader; it cannot carry
unrecorded information about this source sample. Here selection occurs
BEFORE Y. Selecting different coefficients after Y would introduce a
branch outside the raw-polynomial class.

Degree counts neither physical neurons nor coefficient precision, runtime,
training cost or numerical stability. The very high precision used in the
regression is visible in NUMERICS.md. No efficient hardware realization or
unseen-task transfer has been established. The old exact multiplication
and filtering constructions establish particular operations under their
operand assumptions, not a general guarantee that probe feedback finds
the right patch. This stage does not fill the missing raw Antigravity
receipts or replay the historical 4B/9B/27B recordings.
