# A calibration loophole in the three-read voltage comparison

**Synthetic, prospective, no acquisition.** A companion to the immutable
[voltage design](https://github.com/20171806011/EM-FloatFormer/blob/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14/01-continuous-frontier/PREREG.md)
(SHA-256 0568798fa8659be5dd0eb5f32a9f13ccd5c7f90949ebfbd219fabf706df1724a).
This audit does not edit that design or change any gate. It asks what the *frozen*
density decoder reports when the real channel differs from its planned model.
It is not a test of a 7-versus-8 memory transition or a claim of a lab result.

**Finding.** Even with no electronic memory, a stable truth-dependent error can
keep every *branch-average* crossover within 0.01 and the four second-reply
frequencies inside their windows, yet reduce the mean paired gain to **0.077198**
bit, below the required 0.08. It does not defeat an exact independent dither
implementation. The distinction between a branch average and an independently
verified physical noise mechanism matters more here than another fit.

| Actual channel, same uniform physical state per episode | Mean F-minus-W gain, bits |
|---|---:|
| Ideal nominal | 0.1320845092 |
| Every command × truth error within ±0.01, current command and truth only, shared first channel | ≥0.0902386335, sharp |
| Independent nominal dither after analog error, each F excess error ≤0.01, same first error mean in both arms | ≥0.0916794092 |
| Same dither assumption, first error means not necessarily equal | ≥0.0812497159 |
| Explicit branch-average defect below | 0.0771982557 |

These are **population** values, not statistical lower confidence limits. The
classes are not nested. The defect permits both positive and negative deviations;
a separately verified nominal dither after comparator error forbids negative
deviations. A crossover tolerance estimated from calibration is not an oracle
bound on held-out conditional error.

## Fixed score ledger

In each known old half-bin, remap voltage to \(x\in[0,1)\). Reply 1 means
\(x<c\) before error; choose this half-open convention before acquisition.
Both F (feedback) and W (wrong receipt) first use \(c=1/2\). Write
\(A=9/28\). F then uses \(A\) after 1 and \(1-A\) after 0. W exchanges only
those two commands, retaining what it actually received. Both use the median
of the **nominal** posterior using their own actual command and reply history at
read three. The static diagnostic S repeats 1/2. No refitting. All 21 commands
and nominal branch probabilities are listed in [bench.txt](bench.txt);
all four third thresholds of F are disjoint from those of W.

Let \(P=2/9,Q=8/39,R=2/7\) be the planned error rates. Let \(e_i^a\)
be disagreement of the observed reply with the true noiseless bit for the
actual command of arm \(a\). Write \(Z=1\{Y_1^W=Y_2^W\}\),
\(T=194/273\), \(B=\log_2[2(1-T)]\), \(C=\log_2[T/(1-T)]\);
\(L,M,N\) are the nominal log-odds of *correctness* in chronological order.
Then the reported log-density contrast at a common truth is **pointwise**

\[
D = B+CZ+L(e_1^W-e_1^F)+M(e_2^W-e_2^F)+N(e_3^W-e_3^F).
\]

Indeed, the common old-density factor cancels, as do all response
normalizers except read two: F uses 1/2, W uses \(T\) on agreement and
\(1-T\) otherwise. Each error costs the corresponding log-odds. This is a
ratio of fixed reported densities, *not* a refitted mutual information.
It is exact even on nonnominal data if the model decoder and commanded
thresholds are unchanged. The CPU check builds the posterior trees directly
and compares rational density ratios against this identity on 12 voltage cells
times all 64 paired transcripts. The model-wide range width is
\(C+2(L+M+N)\approx11.463091\), not the range observed in an ideal run.

Let \(t=1\) on the outer strips \(x<A\) or \(x\ge1-A\), zero otherwise;
\(s=\Pr(t=1)\), nominally 9/14. Before the second error, W disagrees with
its first reply exactly on \(t e_1^W=1\). Thus nominal W agreement is
\(1-Q-(1-2Q)Ps\), or \(T\) at the planned prior. Reflection gives the two
W positive frequencies \(T,1-T\); F gives 1/2 in both branches. Under
prior drift alone the mean score derivative in \(s\) is
\(-CP(1-2Q)\approx-0.169863\) bit per unit of outer mass.

## Sharp pointwise calibration bound

Assume the fresh channel at each read depends only on that command, stage and
truth, with the same law for both arms. Each effective error lies within
\(d=0.01\) of its nominal value, **pointwise**. At fixed \(x\), denote by
\(p\) the first error and by \(u,v\) the second errors on W's commands after
a correct and an incorrect first reply, respectively. F interchanges these
commands. No assumption on cross-arm coupling is needed for expectations.
The conditional lower envelope is \(B+g_t(p,u,v)-2Nd\), where

\[
 g_t=C[(1-p)(1-u)+p((1-t)(1-v)+tv)] + M(1-2p)(u-v).
\]

The coefficient of \(u\) is \(M(1-2p)-C(1-p)>0\); that of \(v\) is
\(Cp(2t-1)-M(1-2p)<0\) in this box. Therefore minimize with
\(u=Q-d,\ v=Q+d\). The remaining slope in \(p\) is
\(C(2Q-1)+4dM<0\) on outer strips and \(2d(2M-C)>0\) on the inner strip.
Use \(p=P+d\) outside and \(P-d\) inside. Set F's third errors to \(R+d\)
and W's to \(R-d\); this can be done by command alone since their actual
third command sets are disjoint. Fresh draws attain all corners simultaneously.
The two conditional floors are 0.0293662752 and 0.1998088787; mix them with
weights \(s,1-s\) to get the sharp bound. Its equality with 0.08 occurs
at \(s\) in (0.70292800, 0.70292801). No uniform guarantee for arbitrary
sample selection follows. This is not an optimization over alternative decoders.

## Branch-average counterexample

Keep a uniform prior and independent fresh error draws at each stage. Use
\(p=P+1/105\) in both arms. Define the same stage-two response law at a
fixed command and truth regardless of arm:

* If the command is \(1-A\) in the lower half or \(A\) in the upper,
  use \(u=Q-1/56\).
* For the other command use \(v=Q\) on the outer strips and \(Q+1/20\)
  on the inner strip.
* At stage three use \(R+1/105\) on the four F commands, \(R-1/105\)
  on the four W commands.

There is no arm input, old reply, or time drift hidden in this channel.
The within-half average of \(v-Q\) is \((1-s)/20=1/56\).
Given either first reply, the F and W second error rates become \(Q+J\)
and \(Q-J\), \(J=(1-2p)/56=169/17640\). Thus all 14 mean crossover checks
conditioned on the arm and available receipt prefix are within tolerance.
The first-positive branches give

\[
 q_F=Q+s(1-p)(1-2Q)+J=116029/229320,\quad
 q_W=1-Q-sp(1-2Q)+J=164329/229320 .
\]

The first-negative branches give the complements. All four are inside
the windows. But \(E D=B+Cq_W-2MJ-2N/105<0.07721\).
The pointwise violations are visible if inspected by command and truth.
This stress law contradicts the ideal BSC; it does **not** pass a
requirement for truly independent constant crossover. It shows why the
branch summaries by themselves cannot certify that requirement.

## What independent sealed dither buys

If a fresh, independent nominal bit flips an analog result with conditional
error probability \(r\), the effective error at that history and truth is
\(p_i+(1-2p_i)r\). In particular all conditional excesses are nonnegative.
Assume the F stage-mean excesses \(f_i\le d\); denote W's by \(w_i\).
Let \(a\in[0,w_1]\) be W's first excess integrated over the outer strips.
Split W's second excess into masses \(u',v'\ge0\) over \(te_1^W=0,1\).
W agreement is \(1-Q-(1-2Q)(Ps+a)-u'+v'\). Relative to the nominal
score at the same \(s\), W contributes

\[
 L(w_1-a)+[L-C(1-2Q)]a+(M-C)u'+(M+C)v'+Nw_3 \ge 0 .
\]

Subtract at most \((L+M+N)d\) for F. If first errors have equal means,
their direct terms cancel, leaving at most
\([C(1-2Q)+M+N]d\) total penalty. This does not assume pointwise *upper*
bounds, but **does** require the independently established sign of each
conditional excess. The lower bounds are for the stated population, not for
any correlated field instrument. Even their passing values do not guarantee
a finite-sample pass.

## Reports and verification

[Scoring and drift controls](SCORING.md) specify a prospective implementation,
including independent units, known-bin requirement, calibration precision,
the conservative meter envelope and exact design assurance. Under the ideal
shared-flip design and a covering interval of reach 0.0003 within the old bin,
the conditional probability of passing the branch and primary score tests
is at least **97.2202%**. This excludes calibration, XOR and any lab failure.

Run from this directory in Python 3.12, standard library only:

~~~sh
sha256sum -c SHA256SUMS
python3 -B bench.py | diff -u bench.txt -
python3 -B meter.py | diff -u meter.txt -
python3 -B assurance.py | diff -u assurance.txt -
~~~

The maths proof replay uses the same Linux Lean 4.36.0 and built Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 as the
[original lock](https://github.com/20171806011/EM-FloatFormer/blob/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14/01-continuous-frontier/toolchain-lock.json).
The verifier checks binary and metadata digests, builds from the single source
in a fresh directory, prints all theorem axioms, then runs both checkers.

~~~sh
export PATH="/path/to/lean-4.36.0-linux/bin:$PATH"
export MATHLIB_ROOT=/path/to/mathlib4
python3 -B verify.py | diff -u kernel.txt -
~~~

[Voltage.lean](Voltage.lean) and [kernel.txt](kernel.txt): 13 named results,
compiler trust 0, normal and fresh replays, no nonstandard axiom. These cover
the scalar ledger algebra, Boolean branch identity, corner inequalities,
weighted numerical floor, dither decomposition and inequalities, and
rational counterexample arithmetic **conditional on supplied log brackets**.
The log brackets, transcript enumeration, arm/command mapping, exact binomial
tails and finite numerical stress checks are Python, not Lean. The statistical
theorems, physical assumptions, probability conditioning, construction and
attainability arguments are written. No claim that hardware noise follows
one of these laws or that this closes the general LV5 problem.
