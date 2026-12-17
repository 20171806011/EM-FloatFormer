# Q20: score truthful forecasts without paying for the wrong evidence

**A proper forecast score and a physical decision payoff need not agree on
which pilot to take.** Even with truthful probabilities, any positive
weight on final Brier improvement can make a standard accuracy-and-cost
leaderboard reward an extra read that is bad for the decision it was
built to support. A one-read audit can elicit the full prospective
forecasts **without changing** the deployment objective: after
committing the plan and forecasts, use a hidden coin to separate a
business trial from a randomly assigned forecast-audit trial. The
audit read replaces the planned read, never comes on top of it.

## 1. A full-support two-pilot counterexample

Let $Y$ be the binary sign of an independently labeled transmitted bit
after the old cache and permitted common inputs are locked. In one
pre-read stratum $P(Y=1)=3/4$. Two selectable pilot outcomes just
take values low/high. The following rational laws are synthetic
coherent probabilities, not observed RF rates:

| Read | Probability of low outcome | Posterior after low | Posterior after high | Accuracy gain | Scalar Brier improvement |
|:--|--:|--:|--:|--:|--:|
| A | $1/64$ | $1/4$ | $191/252$ | $1/128$ | $1/252$ |
| B | $1/2$ | $5/8$ | $7/8$ | $0$ | $1/64$ |

The posterior averages are $3/4$ for both and all four joint cells
have positive mass in each read. These correspond to two ordinary
conditional sampling channels: choose either pilot via its table
conditioned on the one transmitted $Y$. There is no assumption
that in an RF evaluation both physical outcomes can be acquired,
revealed, or substituted independently at a later time.

For the externally declared objective “get the bit right at fee
$1/256$ per read,” A's net gain is $+1/256$ and B's is $-1/256$.
Choose A; the next best is no read. B never changes the preferred
sign, but it does sharpen posterior confidence. The scalar Brier
gain is precisely the pre-read conditional variance of the
posterior: for loss $(q-Y)^2$ it is
$E[(P(Y=1\mid V)-3/4)^2]$. A scoreboard maximizing **task payoff
minus fee plus final scalar Brier improvement** chooses B, even
though B is worse than no read for the declared decision.
Permitting a defer payoff below $5/8$ here (e.g. $11/20$) leaves
the example unchanged.

**This is not fixed by picking a smaller positive weight.** Replace
A's low-outcome probability by $1/n$, keep its low posterior $1/4$,
and choose the high posterior to preserve the same prior. A's
accuracy gain is $1/(2n)$, Brier gain $1/[4(n-1)]$; B's figures
are unchanged. Charge $1/(4n)$ for either read. For any
$\lambda>0$, choose an integer $n> \max(33,64/\lambda)$. The
gap in Brier improvements is then at least $1/128$, so the
weighted Brier gap exceeds $1/(2n)$. With accuracy as the
external decision utility, A is strictly best and B harmful;
the weighted sum strictly prefers B. This does not criticize a
benchmark whose *intended* decision is to produce probability
forecasts, for which Brier utility may be exactly appropriate.
It rules out a fixed positive mix as a universal proxy for a
different, declared downstream decision utility.

## 2. One-read randomized substitute audit

Fix finite answers and menus in advance. Each tested role has the same
declared cache/input/clock/read cap. Let $X$ be the information
available to that role at the decision deadline, including its locked
cache, query and authorized common information. Each action $j$ is
a **legally implementable** read at that deadline with a recorded
cost $c_j$, or $j=0$ (no read, constant receipt $V_0$, fee zero).
Let $p_j$ be the joint law of $(V_j,Y)\mid X$ under performing
that action. All actions refer to the **same physical truth**;
they do not alter the underlying transmitted bit. There is no need
to measure or posit an identifiable *joint* law of incompatible
pilot outcomes. Failed/timeout reads use predeclared receipt
symbols rather than selectively dropping trials.

The physical decision utility $u(d,Y)$ is specified externally and
locked before the run; e.g. correct bit 1, wrong bit 0, and verified
handoff/defer a prespecified utility $\tau$. Costs and utility units
are fixed, not chosen by candidate confidence, report, or evidence
prose. If risk of a wrong action, delay or more than one user's
question matters, first specify a different actual utility. The
scorer independently binds the true $Y$ for **every eligible row**,
including when the candidate defers, skips the read, or is assigned
to the audit branch. This referee has its own recorded resources and
is never visible to candidate roles before their outputs are locked.

**Before revealing any selectable receipt:** commit the proposed
read $A$ (including no read), and a probability table $q_j$ of
$(V_j,Y)$ for **each** legal read, including $j=0$ for the
pre-read probability. The scheduler, not the candidate, then draws:

- **Deployment with probability $1-\alpha$**, $0<\alpha<1$:
  perform the planned read (if any). The candidate emits one answer
  or the typed defer action. Score only realized $u(d,Y)-c_A$.
- **Audit with probability $\alpha$:** draw $J$ from a fixed
  preregistered full-support distribution $\rho$ over the legal
  choices, including no read. Perform **only** that one assigned
  action. Score only the locked joint forecast $q_J$ using
  negative multicategory Brier
  $-\sum_i(q_J(i)-1[i=(V_J,Y)])^2$. Do not give or deny business
  points on this branch. Record audit and referee costs separately.

Both randomizations are generated independently of candidate
reports/plans and physically hidden until commitments are complete.
They can use prespecified public eligibility strata with positive
coverage for every eligible action. Hold the measurement procedure
and timing fixed for action $j$ across branches: if audit scheduling
changes its physical receipt law, the audit estimates a different
target. Neither result availability
nor actual expenditure controls which labels count. The full
denominator never depends on answer, confidence, action, format
or source preference. Missing/invalid output has a fixed known
penalty below all lawful scores; timeouts or no-result *receipts*
are different, valid observable outcomes. Real broker and clock
constraints still apply; neither this proof nor the backtest claims
there is a natural archive supporting arbitrary counterfactual reads.

For a purely finite interface where nothing else arrives after the
selected read, the delivered posterior can be the conditional
probability from the committed table, $q_A(Y\mid V_A)$. If a
separate numerical output is mandatory, check its consistency
with that value. A conditional on a zero-probability reported
receipt can use the predeclared invalid handling/default. Truthful
tables give the correct conditional on all positive-probability
receipts; no claim is possible on genuinely unreachable branches.
This evaluates the promised posterior update, not a host's
independent ability to compute or verbalize it. The deployment
action itself need not be a syntactic function of the reported
probability: it has its own physical outcome score.

## 3. Exact incentive statement

For the actual conditional law $p_j$, set

$$
M_j(v)=\max_d E[u(d,Y)\mid X,V_j=v], \qquad
W_j=E[M_j(V_j)\mid X]-c_j,\qquad W_*=\max_j W_j.
$$

With truthful tables, an optimal read plan, and an optimal
conditional action, all three terms of the following score loss
relative to the best attainable strategy vanish. For any lawful
reports and fixed plan $A$ conditional on $X$,

$$
\begin{aligned}
\mathrm{regret}
={}&\alpha\sum_j \rho_j \|q_j-p_j\|_2^2\\
  &+(1-\alpha)\big(
     W_*-W_A+
     E[M_A(V_A)-u(d(V_A),Y)\mid X,A]\big).
\end{aligned}
$$

For internally randomized strategies average the same identity
over private randomness independent of the truth and the server's
audit draw given $X$. The audit term follows by expanding the squares
coordinate by coordinate: under a categorical law $p$, the expected
negative Brier shortfall from $q$ is exactly $\|q-p\|_2^2$.
The deployment term splits into the best available read versus
the chosen read, then the optimal versus actual decision given
its receipt. This proof uses known receipt order, not a statistical
claim that two separate natural waveforms were matched by metadata.

Consequences:

- **Strictly truthful probabilities.** With positive auditing of
  every law and expected-score maximization, a change in any
  $q_j$ has strictly positive regret. The calibration term is
  bounded below by $\alpha\min_j\rho_j$ times the sum of squared
  forecast errors. If only a finite probability grid is accepted,
  exact truth is forced only when representable; otherwise the
  audit chooses a nearest allowed report, possibly tied.
- **Optimal net evidence.** With a unique best available read,
  strict preference for it. With equal $W_j$ any tying move may
  be rational, so the incentive is only weak across those.
  Withholding a useful read or choosing an “easier” forecast
  channel cannot buy back that decision loss: audit selection
  ignores both choices. The action is best for the condition on
  the role's permitted information and the declared utility, not
  because an omniscient referee knows more. Forecast truthfulness
  is relative to the belief/law used to evaluate expected score,
  not a claim that a learned system already knows its data law.
- **Legitimate defer is allowed.** On equal-size easy/hard
  strata with best current accuracies $.9$ and $.6$, the
  answered-only metric jumps from $.75$ to $.9$ by suppressing
  every hard answer. Full-denominator utility instead worsens
  if deferral is valued at $.55$, and improves if deferral is
  valued at $.65$. A test that rewards real value **cannot**
  forbid preference for every policy with more defers; it can
  forbid the artificial benefit caused by shrinking the scored
  set. A valid defer receives its specified payoff and still gets
  independently adjudicated; a missing/invalid record does not.
- **Report both contributions.** Give all-eligible parent-level
  forecasts, planned and actual reads, justified defer/invalid
  rates and costs. Treat the two branches as different estimands
  and sampling denominators even if a scalar expected score is
  displayed. Randomization gives exact incentive conclusions
  before outcomes, not a deterministic ranking on every finite
  sample or a license to pool heterogeneous parents.

A typed prospective evidence request is the committed read itself;
its forecast-implied net value can be calculated from $q_j$. This
does not establish an explanatory sentence, archive source, or
minimal missing physical field. Use independently verified receipt
lineage and the separate [Q20 evidence contract](https://github.com/20171806011/EM-FloatFormer/commit/1061a123e3670ab4563b6d61ad201230c6394cb7)
for such witness claims. Add no unvalidated bonus for assertion style.

## 4. Zero coverage: complete truth on acted rows is not enough

Even if every eligible $Y$ is known, evaluation based only on the
chosen read cannot strictly elicit an unchosen read's joint law in
general. In World 1 use the above A and an uninformative B whose
outcomes are equally frequent with posterior $3/4$ in both. In World 2
keep A identical but use the informative B from the table. Both
worlds can give full joint support by implementing the two channels
independently conditional on the same $Y$; the two pilots need not
actually both be measured. Both worlds choose A as the same unique
net-utility optimum, use the same final answers there, and have
the same **entire** observed deployment law of $(Y,V_A)$
(including costs, binary decisions, and truth linkage). The complete
joint B forecast differs. The observed no-read law is identical too.

For any report-only change keeping A and its terminal decisions,
the distribution of physical observations and truth is identical
between the two worlds. Thus the expected score of each such
fixed report/plan is the same in both worlds, for **any** scorer
that receives only these data and the submitted reports.
Strict truthfulness would require World 1's honest report to
strictly beat World 2's under both copies of one observed law,
and the reverse under that same law: contradiction. The argument
extends to any zero-coverage action admitting such a compatible
perturbation with unchanged optimal plan. Full audit coverage is
needed for a universal claim, not necessarily for a pilot whose
law is already fixed by external calibration or an independently
available lawful receipt.

The [CTTC crossed-truth replay](https://github.com/20171806011/EM-FloatFormer/commit/8b205edd030d7b460b3a2bed5423306e77e9858f)
and its [gain-identifiability theorem](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66)
concern retrospective gain and label counts, not a locked proper
forecast and live-pilot menu. The
[Q20 budget audit](https://github.com/20171806011/EM-FloatFormer/commit/95798b3ceb063116259307b3a5665f7d1be0292e)
remains a prerequisite for any actual cross-role comparison; this
score does not reopen its stopped real benchmark. The methods
here build on [Gneiting and Raftery's proper scoring rules](https://doi.org/10.1198/016214506000001437)
and on the importance of action support in
[Chen, Kash, Ruberry and Shnayder's decision-market mechanism](https://dash.harvard.edu/entities/publication/73120378-a5f7-6bd4-e053-0100007fdf3b).
The new result for this project is the concrete full-support,
every-positive-weight ranking reversal and an operational equal-cap
substitution design that keeps the real task utility intact. It is
not a claim to invent proper scoring, randomized audits or
conditional probability elicitation.

## 5. Reproduce

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true EvidenceElicitation.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The exact oracle verifies the two full-support observed-law twins,
1,024 positive rational score weights, and 1,575 explicit
report/plan/terminal-policy alternatives with exactly one optimum
in the numerical fixture. Lean 4.19.0 checks ten declarations:
the scaled Brier regret identity, strictness algebra, the exact
numerical ranking reversal, a scaled inequality for every positive
weight, and finite observational/omission counterexamples.
Full conditional expectation, receipt authenticity, mechanism
lifting and auditor resource proofs are written, not Lean
formalization of an RF system. The referee, coin implementation,
support and trial schedules are prospective requirements. No
models, recordings, devices, payments or repository writes were used.
