# M8: sequential calibration removes log K from healthy-path cost, not from changed-path diagnosis

In the [exactly masked expiry experiment](https://github.com/20171806011/EM-FloatFormer/commit/249a929fab1d94d383e7375335c57481d22fc294),
a physical source step and an equal opposite clock step leave **all**
ordinary waveform laws unchanged. With $K$ deadline blocks, a
fixed-count noisy reference schedule paid a logarithmic multiple
testing cost on each block. If the apparatus can instead take
fresh sequential reference samples within a checkpoint epoch,
the optimal expected number of acquisitions on the no-change
law is

$$
\Theta\!\left(K\Big[1+\frac{\log(1/\delta)}{I}\Big]\right),
\qquad I=\Delta^2/(2\sigma^2).
$$

There is no $\log K$ inside the brackets. A real change in
**some** block still requires worst-case expected local work
$\Theta(1+\log(K/\delta)/I)$. This is an expected-work result,
not a deterministic latency or sample bound.

## 1. Match the old premise exactly

Use the masked subfamily of the prior M8 contract, with an
uncancelled physical truth bit but fully cancelled ordinary
reports. The true jump time $s$ is an unknown epoch in
$1,\ldots,T$ or there is no jump. Each **new independent**
known-reference acquisition in a given epoch reports
$R\sim N(0,\sigma^2)$ before the step and
$R\sim N(-\Delta,\sigma^2)$ at or after it, for fixed
$\Delta,\sigma>0$. Their private errors are independent
conditional on the jump. Immutable duplicates/replays produce no
additional draws. The true same-epoch state, reference binding
and oscillator bias are held fixed during a within-epoch batch.
This does not certify the masked model from finite ordinary
archives or characterize more general uncancelled/signed drift.

After each legal completed acquisition a controller may continue
or stop **within that epoch**; it may not use a later epoch's
value or reuse an older error draw. Divide the integer epochs
into $K=\lceil T/(d+1)\rceil$ consecutive blocks of length
$d+1$, truncating the last at $T$. Testing occurs at the last
epoch of each block; a jump at $s$ lies within $d$ epochs of
that checkpoint and no test uses data beyond $T$. The probability
of any alarm in the no-step world must be at most $\delta$.
For every real step $s$ the probability of a **first** alarm in
$[s,\min(T,s+d)]$ must be at least $1-\delta$. Earlier false
alarms and unissued or late alarms count as failures under that
criterion. Count every actual new reference up to the first
issued alarm (even if later judged false or late), or until $T$
if none. No-change expectation is over the no-step law including
its rare false-alarm paths, not conditioned on never alarming.
We give uniform order constants for $0<\delta\le1/4$,
$K\ge1$ and $I>0$.

## 2. One sequential test per checkpoint

For a checkpoint use the log likelihood ratio for post-step
versus pre-step, with single fresh increment

$$
\ell(R)=-\Delta R/\sigma^2-\Delta^2/(2\sigma^2).
$$

The increments are $N(-I,2I)$ under $H_0$ and $N(I,2I)$
under $H_1$. Reset the accumulated value $L$ to zero at each
checkpoint. Stop and alarm at $L\ge A$; stop without an alarm
at $L\le-b$; otherwise take an actual new reading of the
same reference. Without a hard cap choose
$A=\log(2K/\delta)$, $b=\log(2/\delta)$.
This is the classical [Wald–Wolfowitz sequential probability
ratio test](https://doi.org/10.1214/aoms/1177730197), here
allocated asymmetrically across the archive's expiry deadlines.

The stopped likelihood ratio has expectation one at each
bounded stopping time under $H_0$; on an upper crossing it
is at least $e^A$. Thus $P_0(\text{upper exit})\le e^{-A}$,
by first truncating the stopping time and then taking the
limit. Similarly $e^{-L}$ under $H_1$ gives
$P_1(\text{lower exit})\le e^{-b}$. Independence of private
acquisition errors implies the same conditional bounds for
every reached checkpoint (condition on earlier epochs, not
on the current errors). The no-step world has at most
$K e^{-A}\le\delta/2$ probability of any alarm. For any
real jump, the probability of having alarmed *before* the
first post-jump checkpoint is at most $\delta/2$; this term is
an upper bound on all invalid earlier alarms because the
checkpoint schedule contains no intermediate output. On
reaching that checkpoint the probability of not alarming
there is at most $\delta/2$. It triggers no earlier than $s$
and no later than $\min(T,s+d)$ in the declared epoch model.

### Explicit overshoot and finite expected time

Let $C(I)=I+2\sqrt{I/\pi}$. Under $H_0$, at any lower boundary
crossing the helpful increment $X=-\ell(R)$ has law $N(I,2I)$;
if the remaining distance is $h\ge0$, the overshoot is
$X-h$ conditional on $X\ge h$. Its mean is at most $C(I)$
uniformly in $h$. To see this, for $h_2\ge h_1\ge0$ the
ratio of the densities of the two nonnegative overshoots is
a positive constant times
$\exp[-(h_2-h_1)y/(2I)]$, nonincreasing in residual $y$.
The normalized densities therefore have at most one crossing,
and the larger-$h$ law has no larger upper tails. At $h=0$
the mean is
$I+\sqrt{2I}\,\phi(-\sqrt{I/2})/\bar\Phi(-\sqrt{I/2})
\le C(I)$, using $\phi\le1/\sqrt{2\pi}$ and
$\bar\Phi(-\sqrt{I/2})\ge1/2$. The same bound applies to
the helpful increment under $H_1$ at the upper boundary.

For a truncated stop $\tau\wedge n$, independence of the next
sample from the decision to take it gives
$E_0[-L_{\tau\wedge n}]=I E_0[\tau\wedge n]$ by summing
finitely many conditional means. On a nonexit or an upper
exit, $-L_{\tau\wedge n}\le b$; on a lower exit it exceeds
$b$ by exactly the overshoot. Conditioning at each step and
summing over the disjoint lower exits bounds the extra
expectation by $C(I)P_0(\text{lower exit by }n)\le C(I)$.
Reflect signs for $H_1$. The finite bounds pass by monotone
convergence and imply almost-sure termination without invoking
an unverified unbounded optional-stopping identity:

$$
 E_0\tau\le U_0=(b+C(I))/I,\qquad
 E_1\tau\le U_1=(A+C(I))/I.
$$

Thus total no-step expected work is at most $K U_0$.
The single true changed test, **conditional on reaching it**,
is bounded by $U_1=U_0+\log K/I$ at the original thresholds.
This is a difference between the two *upper bounds*, not an
identity for their expected sample counts or a lower bound
on every possible jump time. If monitoring continues after
a missed first post-jump checkpoint, all later tests are
again under $H_1$. By independence and the miss bound,
the total expected post-jump work is at most
$U_1/(1-e^{-b})$; before that it is at most the number of
pre-jump checkpoints times $U_0$. A rescue after that
miss does not retroactively meet the original delay guarantee.

## 3. Order lower bounds even against other causal strategies

The lower bound applies to any legal randomized strategy that
can spend new references at any admissible epoch, not just
the proposed sequential tester at each block end. For each
block $i$, make the alternate jump start at its first epoch.
Compare its stopped transcript through that block's last
epoch with the no-step case. Let $A_i$ be the event that the
first issued alarm lies in block $i$, and $p_i=P_0(A_i)$.
The $A_i$ are disjoint on the no-step law, so
$\sum_i p_i\le\delta$. Correctness requires
$P_i(A_i)\ge1-\delta$.

Write $N_i$ for actual new references taken within block $i$
before the first alarm, if one occurs. In either direction,
the likelihood-chain rule for the truncated adaptive transcript
charges exactly $I$ per such reference in expectation,
and zero for ordinary, archival/replayed and pre-block data.
The choice to take another read is a function of the transcript
and private randomization, not new evidence. One may include
these random bits and pad a stopped trace with dummy returns;
finite truncations and limits justify the likelihood accounting
for integrable work (otherwise an infinite count already
satisfies the lower bound). Event data processing gives

$$
 I E_0 N_i\ge\operatorname{kl}(p_i,P_i(A_i))
   \ge\operatorname{kl}(\delta,1-\delta).
$$

Couple the two worlds until the first genuine block reference.
If none is taken they cannot differ in the alarm event; its
probability gap is at least $1-2\delta$. The probability of
taking at least one block reference is identical before that
first read under both laws, hence both expected counts are at
least $1-2\delta$. Summing the no-step bound over blocks
gives the stated lower order: for $\delta\le1/4$,
$\operatorname{kl}(\delta,1-\delta)\ge
\frac14\log(1/\delta)$ and $1-2\delta\ge1/2$.

For **at least one** block $p_i\le\delta/K$; reverse the KL
orientation there to obtain the cost under that real jump:

$$
 I E_i N_i\ge\operatorname{kl}(P_i(A_i),p_i)
   \ge\operatorname{kl}(1-\delta,\delta/K)
   \ge (1-\delta)\log(K/\delta)-\log 2
   \ge \tfrac14\log(K/\delta).
$$

This is an unavoidable worst-case-over-jump-blocks expected
cost, not a requirement that every change position be equally
costly. If $p_i=0$, positive required power and finite noisy
work are incompatible for that block. The upper bound above
matches both orders with absolute constants
(e.g. bound $2/\sqrt{\pi I}$ by $1+1/I$). The earlier
fixed-count lower bound pays the large false-positive
threshold cost in **every block** even on healthy paths.
Sequential sensing limits healthy paths using the less
stringent continued-validity direction instead.

## 4. Worst paths, finite caps, and latency

The uncapped rule permits a random number of genuine reads
per epoch with **no finite hard upper bound**. For every $n$,
there is positive probability that the first $n$ increments
are all within $\min(A,b)/(2n)$ of zero, in either state.
Such a path has not stopped. Expected work does not prove
that a physical device can fit the sequence in its time slot.

If the hardware and inference budget instead provably support
at most $M$ sequential reads in the checkpoint epoch, a simple
**sufficient finite-cap version** retains both expected-work
orders. Keep $A=\log(2K/\delta)$, use
$b=\log(4/\delta)$ and take

$$
 M=\left\lceil
        \frac{\max\{2A,\ 16\log(4/\delta)\}}{I}
     \right\rceil .
$$

If neither barrier is hit by $M$, close that checkpoint with
**no alarm/timeout**; this is not a certificate of freshness.
Under $H_0$ truncating in this way cannot increase false
alarms. Under $H_1$, on $\{\tau>M\}$ the potential (not
extra, actually acquired) first $M$ cumulative Gaussian
increments satisfy $L_M<A$. With $MI\ge2A$ this has
probability at most
$\exp[-(MI-A)^2/(4MI)]\le e^{-MI/16}\le\delta/4$.
The lower-exit miss probabilities are at most another
$\delta/4$, so the earlier union bound still holds.
Truncation cannot increase any checkpoint's work; total
reads on every capped path are at most $KM$, even though
expected healthy-path work has no $\log K$ factor. After a
real jump, if the protocol continues following a missed cutoff,
the capped version's total expected post-jump count is at most
$U_1/(1-\delta/2)$ by the same geometric argument.
The reverse-KL lower bound also requires a common per-block
hard cap of order at least $1+\log(K/\delta)/I$; if reads are
restricted to one checkpoint per block, this gives a matching
order for the required hard per-epoch cap. It does not imply a
single-epoch lower bound for policies allowed to spread reads
across a block. Costly read latency or instability within a batch
is a different interface and is not relaxed by this theorem.

Every real repeated pilot costs a reference acquisition and
its processing. Besides those counts, book checkpoint setup,
clock/phase synchronization, independent reference
verification and per-read round-trip and processing latency.
The numerical algorithm uses one accumulated log likelihood
and constant arithmetic per acquired scalar; arbitrary-real
arithmetic is the analytical abstraction, not a verified
finite-word implementation. If reading plus processing takes
non-negligible time, fit the capped worst-case count (and fixed
overheads) in the real within-epoch window before claiming a
deadline guarantee. No changing state, future sample, duplicate
receipt, or stale calibration is licensed.

## Reproduction and scope

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true SequentialDeadlines.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The finite independent conformance test uses an exact binary
likelihood random walk ($p=1/4$ under $H_0$, $p=3/4$ under $H_1$,
increment $\pm\log 3$). A rational absorbing-chain solve tests
the exact probabilities and expected stopping times for each
starting state; a separate forward exact capped propagation
tests all forecast/monitoring outcomes for six $K$ values.
Null work stays close to eight fresh binary reads per
checkpoint while true-change work rises with the upper
threshold. These are **finite synthetic controls**, not an
empirical Gaussian approximation or receiver data.
Lean 4.19.0 checks nine finite/algebraic statements: the
likelihood harmonic recurrence and scaled exit-probability
bound, the null mean expression bound, the cap/error split
and stopped work and threshold inequalities. The Gaussian
conditional overshoot argument, likelihood process, adaptive
KL bounds and hardware time assumptions remain written
proofs/conditions. No acquisitions, models, spend or push.
