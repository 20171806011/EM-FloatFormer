# Robust handoff when the front end misreports and repeat reads erase

**Result.** A physically debited late-query controller can be transferred from trusted labels to a finite, faulty sensing interface with a measured additive loss correction. Its **spending cap remains pathwise and exact**, even on badly mislabeled or out-of-class paths. The correction separates wrong mode telemetry, detector false alarms, silent misses, false accepted values, and a weighted shortage of genuinely useful repeat evidence. Averages of accepted receipts cannot substitute for these quantities.

This is a finite mathematical model for repeatable sensing of nonchanging records, together with new synthetic checks. It is not evidence that a real waveform has a certified reference read, that a match detector is calibrated on deployment traffic, or that a learned host uses its retained features. The [predeclared synthetic checks and hardware gate](HANDOFF_AUDIT.md) specify the relevant denominators.

## 1. Contract and fault model

Use the quiet-prefix calibration and late-query stages of [COMPOSITION.md](./COMPOSITION.md). The initial quiet interval has \(N\) ticks, and ends in a paid calibration. The actual debit is recorded, at most \(cN\); it is not inferred from how helpful the signal looks. The resulting retained tag \(u\) has declared possibilities \(p\in S_u\), a fixed finite set of true drift caps \(0<p<\gamma=1-1/m\), a per-attempt cost \(r>0\) and a declared reference quality \(q\in[0,1]\). These data may differ jointly by tag. To simplify displays fix one context and set \(a'=a/r,\ c'=c/r,\ b_*=a'/\gamma\). The actual budget admits at most the amount affordable at that prefix, including the debit. The rate (a) denotes the budget left after known compulsory first-read and telemetry costs; if an audit consumes additional resources it must be debited as well. In a variable-cost implementation, reserving a known upper bound \(r\) per attempt gives conservative safety; a mean energy cost does not.

For each fixed trace the true modes \(\theta_t\), raw records \(x_t\), and late questions \(i_t\) are oblivious to the code and forecast coins. They may be arbitrary and nonstationary. At each tick all record-dependent information crossing the packet cut goes through a \(B\)-bit label; current clock, calibration tag and account are separately counted. Let \(K_t\) count true mode changes starting from the known quiet mode. A qualifying class \(p\) has \(K_t\le pt\) at every prefix. The intervention made an experiment costly, not a physical claim that data are available for free.

The first arm \(a_t\) is chosen by a separate forecast draw. Its **true mismatch indicator** is \(m_t=1[a_t\ne\theta_t]\), not necessarily observable. The sensor provides a flag \(f_t\) and a mode report. Flag \(1\) means erasure/try fallback; flag \(0\) means an accepted value. The report may be wrong or absent; fix an imputation convention, e.g. reuse the last report if absent, producing \(\widetilde\theta_t\). The controller does not inspect true \(\theta_t\), true \(m_t\), or its previous fallback correctness. Faults in flag and telemetry may depend on the actual fresh first arm and the code; there is **no** assumed independence of these faults from the choice they corrupt. They cannot change the underlying fixed packet, true mode or late question. Code selection and the first forecast draw use independent fresh coins, and the forecast does not consult current packet or code. The controller ignores current telemetry in its current fallback decision.

A first flag permits at most one charged reference attempt. The fallback code specifies both a hypothetical answer (ordinary loss \(b_t\in[0,1]\)) and an intended-attempt bit \(z_t\) from the label and the late query. It must be able to issue that same fallback on explicit reference erasure or refusal. A reference reply may be a certified true answer, an erasure, or a false certificate that looks valid. The ordinary reader cannot tell the first and third apart; the proof and audit use independent truth. If flagged and denied, use the fallback. If reference admits a purported certificate, trust its value. Erasure is not interpreted as a negative label.

On prefixes write the following audit quantities, counting only ticks after setup:
\[
\begin{array}{ll}
D_t=\#\{\widetilde\theta_h\ne\theta_h\}, & \text{imputed mode label errors},\\
E_t^+=\#\{f_h=1,m_h=0\}, & \text{false first-read erasures},\\
E_t^-=\#\{f_h=0,m_h=1\}, & \text{silent first-read mismatches},\\
W_t^{(1)}=\#\{\text{wrong accepted first replies}\},&
W_t^{(2)}=\#\{\text{wrong valid-looking paid reference replies}\}.
\end{array}
\]
The flag counts are classified by **mode match**, not correctness of the physical value. For example a matched first arm can return a wrong accepted value; it belongs to \(W^{(1)}\), not \(E^-\). If a wrongly matched value is nevertheless correct it does not enter \(W^{(1)}\). A physical mismatched reply may be harmless to error yet affect scheduling. For general bounded loss, counting wrong replies is safe since each contributes at most one.

The final audit quantity is **signed**:
\[
S_t(q)=\sum_{\text{paid }h\le t} b_h\big(q-I_h^{\rm good}\big),
\]
where \(I_h^{\rm good}=1\) only if the reference is a genuinely correct, usable certificate. Do not combine erasure and false certificate as two kinds of accepted success. The fallback in \(b_h\) is the counterfactual answer on erasure, not the used answer on success. This audit can be computed from a preserved fallback and a reference truth record. It does not require the deployed controller to know its future losses.

## 2. Transfer theorem

Compute the packet fallback curve \(F_q\) using the [certified-receipt price game](RECEIPTS.md), not \(F_1(qs)\). Select any nonincreasing service profile \(s_1,\ldots,s_k\in[0,1]\) satisfying the two budget/loss inequalities of the [priced handoff](./COMPOSITION.md) with \(F_q\) and the known \(a',c'\). In particular selecting the hull-inverse profile there works when feasible. For \(p_j\in S_u\), exposure \(x_j=\gamma p_j/(\gamma-p_j)\), and target \(J_{u,p_j}\), put
\[
e_i=F_q(s_i),\quad e_{k+1}=F_q(0),\qquad
L_* = e_1+\sum_{i=1}^k (e_{i+1}-e_i)(1+x_i/\gamma).
\]
At fixed context the same forecast, tier scheduler, debt/code selector and real charged ledger attain for any \(T\ge N\) and any fixed qualifying trace
\[
\begin{split}
\mathbb E\max_{N\le t\le T}\Big[\sum_{h=N+1}^t\ell_h-tJ_{u,p_j}\Big]_+
\ \le {}& C_u\sqrt T
   +L_*\,\mathbb E(2D_T+E_T^+)
   +b_*\,\mathbb E(D_T+E_T^+)\\
 &+3\,\mathbb E(E_T^++E_T^-)
   +\mathbb E\!\left(W_T^{(1)}+W_T^{(2)}
          +\max_{N\le t\le T}[S_t(q)]_+\right).
\end{split}
\]
The finite constant includes tier rounding and forecast/code fluctuations, not hidden asymptotic charges. The bound holds even when individual receipt outcomes are selected by the observed attempted query or depend on past outcomes. It becomes a stochastic sublinear term for receipts **only** if, at each paid attempt,
\[
\Pr[I_t^{\rm good}=1\mid\text{current target and record, calibration context, past, current code,
fallback, first arm and flag, actual admission}]\ge q .
\]
Equivalently use the pre-receipt history including these variables. This is stronger than a marginal success rate, and does not require independent reference outcomes. Under it, \(\mathbb E\max_{t\le T}[S_t(q)]_+=O(\sqrt T)\) by bounded differences. False certificates still enter \(W^{(2)}\). Alternatively keep the weighted term, or add the positive conditional shortfalls against the declared \(q\) weighted by the fallback loss. A useful model does not automatically follow from a vacuous upper bound when faults are dense.

A hard physical cap holds on **all** trajectories:
\[
\text{actual debit}+r\times\text{number of paid attempts through }t\ \le at .
\]
This is independent of \(q\), of the tag's correctness, of forecast quality, and of proof or audit coverage. Spending must be admitted before acquiring, from a measured account or a reservation that safely upper bounds consumption. In particular testing the cap by successes after the fact is not a controller.

### 2.1 Mode prediction: compensate errors without treating telemetry as truth

After a mode report, update a convex mixture \(v\in[0,1]\) of the sticky predictor (last imputed mode) and a uniform predictor. In doubling calendar epochs of length \(d\), start from zero and project
\[
v'\ =\operatorname{clip}_{[0,1]}\big(v-(\gamma-\widetilde k)/\lceil\sqrt d\rceil\big),
\qquad
\widetilde k_t=1[\widetilde\theta_{t-1}\ne\widetilde\theta_t].
\]
The true conditional mismatch probability is
\(\bar k_t+v_t(\gamma-\bar k_t)\) with \(\bar k_t=1[\widetilde\theta_{t-1}\ne\theta_t]\).
The observed gradient differs from the true gradient by at most \(1[\widetilde\theta_t\ne\theta_t]\). Also \(\bar k_t\le 1[\theta_{t-1}\ne\theta_t]+1[\widetilde\theta_{t-1}\ne\theta_{t-1}]\). The squared-distance update gives the usual \(O(\sqrt d)\) comparison to either constant mixture over **every interval** of an epoch, from any starting mixture. This is a pathwise inequality for the observed gradient, even if its final report was chosen after seeing the fresh arm. The centered true mismatch count is a martingale because the actual mode is fixed before that arm is drawn. Its expected maximum absolute deviation through \(T\) is \(O(\sqrt T)\); twice that maximum covers any interval. Combining and summing epoch bounds gives a nonnegative \(R_T\) with \(\mathbb E R_T=O(\sqrt T)\). Let \(M_t=\sum_{h\le t} f_h\) be the observed flag count. Then simultaneously for \(N\le u_0\le t\le T\),
\[
M_t\le K_t+R_T+2D_T+E_T^+,\qquad
M_t-M_{u_0}\le\gamma(t-u_0)+R_T+D_T+E_T^+ .
\]
Only false alarms increase the flag count. This step does not condition a would-be mode forecast on the label's being correct.

### 2.2 Eligibility and the physical account

Feed the observed \(M_t\), not true misses, to the quiet counter \(N_t=\max_{h\le t}(h-M_h/\gamma)\) and the priority tier scheduler from the priced handoff. Before any new record select the first tier with unused integer capacity \(\lfloor w_iN_{t-1}\rfloor\), else use a zero-service overflow tier. Only a **flagged** packet consumes the offer. Nonnegative loss increments \(e_{i+1}-e_i\) and the same peak overflow identity hold pathwise. Substituting the sticky bound for \(M_t\) gives the assigned-risk excess over \(tJ_{u,p_j}\) at most
\[
L_*(R_T+2D_T+E_T^+)+\sum_{i=1}^k(e_{i+1}-e_i)(x_i+i).
\]
The interval bound gives \(N_t\le t-M_t/\gamma+(R_T+D_T+E_T^+)/\gamma\). As \(N_t\ge N\), total planned attempts through \(t\) are bounded by
\[
(a'-c')N_t+b_*M_t\le a't-c'N+b_*(R_T+D_T+E_T^+).
\]
The actual account starts with \(aN-\text{actual debit}\). Only paid attempts reduce it, exactly once per purchase. Use the code debt on *intended* requests even when refused. Its price and hard debt cap from the preceding theorems imply that total intended requests exceed planned service by at most \(O(\sqrt T)\) at every prefix: sum the capped debts over doubling epochs of observed flags. Greedy refusals equal the peak positive integer shortage against the real account. Thus the extra errors charged for refusals are bounded by \(1+b_*(R_T+D_T+E_T^+)+O(\sqrt T)\). No stochastic term is needed for the **validity** of the debit recorded at admission.

### 2.3 Code selection: when selecting on a noisy flag biases the packet game

For each tick let \(v_t^{\rm code}\) be the debt price \(\lambda_t\) before sealing, a predictable value. Choose a finite mixed code minimizing \(L_q(\lambda_t)\) independently of the current forecast coin. On a flagged packet with assigned service \(s_t\), update
\(Q'=(Q+z_t-s_t)_+\) with step size \(\eta=1/\lceil\sqrt d\rceil\) in its doubling flag epoch. The code is chosen never to request at price at least 1 (an optimal such code exists). Therefore \(\lambda_t=\eta Q\le1+\eta\le2\) on every path.

Let \(g_t=(1-q z_t)b_t+\lambda_t(z_t-s_t)-F_q(s_t)\). Conditional on the pre-packet history and fixed current record and query, \(\mathbb E[g_t]\le0\) by the minimax code and the definition of \(F_q\). The hidden true mismatch \(m_t\) is independent of the fresh code coin at this point, hence \(\mathbb E[m_t g_t\mid\text{past}]\le0\). We have \(|g_t|\le3\). The actual flag \(f_t\) need not be independent; replace \(f_t g_t\) by \(m_tg_t\) with additive upper bound \(3|f_t-m_t|\). This is why a purely empirical match-rate correction does not replace the two detector counts.

The squared debt increment on a flag is at most \(2Q(z_t-s_t)+1\); on an unflagged tick the debt is unchanged. Thus by adding the price-weighted potential, summing it through whole or partial epochs (terminal potential nonnegative), applying the martingale maximal bound to the bounded differences of \(m_tg_t\), and paying \(\sum\eta d/2=O(\sqrt T)\), the expected maximum excess of
\(\sum f_t(1-qz_t)b_t\) over the assigned \(\sum f_tF_q(s_t)\) is at most \(C\sqrt T+3\mathbb E(E_T^++E_T^-)\). The proof does not assume that forecasts or flags form an action-independent pre-record trace.

Finally compare real and modeled losses **before averaging**. An unflagged accepted first reply costs at most its error indicator. On a paid repeat, actual loss is at most \(b_t(1-I_t^{\rm good})\) plus the false-certificate indicator. A refused attempt adds at most one over the modeled fallback. Therefore
\[
\sum_{h=N+1}^t\ell_h\ \le\ \sum_{h=N+1}^t f_h(1-qz_h)b_h
+\#\mathrm{refused}_t+W_t^{(1)}+W_t^{(2)}+S_t(q).
\]
Under the conditional reliability lower bound, the increments of \(S_t(q)\) have nonpositive mean conditional on the pre-receipt history and are bounded, so the positive maxima are \(O(\sqrt T)\) in expectation. Without it, the signed term is retained as an auditable quantity. These estimates give the theorem.

## 3. False calibration tags and admissible comparisons

A stochastic initial calibration can report a tag whose promised set excludes the true \(p\). Use \(J_{u,p}\) and the above conditional corrections only on the branch \(p\in S_u\) with the declared hardware/price conditions. For other branches use trivial risk bound 1 unless independently certified; their probability and their actual debit are not discarded. Averaging these conditional bounds over \(u\) is sound because they are uniform over legal fixed suffixes, and the truth reference required for the error counts is not given to the controller. If the tag may be wrong about the hardware cost, the admission guard must still use the measured debit and a safe per-attempt reservation or refuse; the statistical profile calibrated to a cheaper cost is not certified. If the physical attempt cost is unknown with no safe bound, this theorem cannot establish safety. No expected energy penalty can fill that gap.

Observed selection quality and initial confusion may depend on common latent faults. The useful contract is joint: retain or certify the tuple of actual debit, possible worlds given the tag, lawful acquisition costs, and conditional receipt guarantees or weighted error diagnostics. Fault-rate estimates on two different mixtures, e.g. all raw probes versus only eligible late reads, cannot be multiplied to obtain an end-to-end additive correction. The theorem here is a sufficient robust transfer guarantee; it is not asserted to be the optimal minimax correction for general faulty sensors.

## 4. Execution and negative controls

[robust_certificate.py](robust_certificate.py) enumerates 4,096 fallback/request tables for the two-bit seal, and verifies 1,180,980 exact sticky and interval inequalities on 59,049 true-mode/report words of length five. It checks two reference ledgers with equal success count and opposite weighted shortage, and verifies the intentionally unsafe success-only charge counter. [Exact output](robust_certificate.json).

[robust_replay.py](robust_replay.py) executes 144,000 late two-bit queries in eight fixed synthetic runs, using three modes, one record bit, genuinely late indexes, a paid warm-up and narrow/open calibration contexts. The physical account charges each attempted reference. A deliberate context mistake, action-dependent detector corruption, false certificates, and an all-switch out-of-class path are included. Every replayed prefix passed hard admission, virtual-debt and signed trajectory checks. In the two selected-success failure cases the true-valid receipt fractions were \(341/690\) and \(347/709\), close to one half, but **no fallback errors were repaired**. Signed shortages at \(q=1/2\) were \(349/2\) and \(362/2\) error units respectively. Placing the same truth receipts on different attempts can instead help: the exact 1,024-attempt control changes error from zero to 512 with the same count of truthful receipts. [All denominators and raw trajectory aggregates](robust_replay.json).

Run \(\texttt{python3 -B robust\_certificate.py}\) and \(\texttt{python3 -B robust\_replay.py}\) without external dependencies. The analytic gate needs a **different ground truth reference** than the reader itself and logs of rejected as well as accepted reads; inspecting only accepted replies cannot measure false erasures or selection. The proof uses the standard [online projection](https://www.cs.cmu.edu/~maz/publications/ICML03.pdf) argument. The accounting and error decomposition are for the interface above; no literature-priority claim is made. No validation on field recordings, neural training, original engineering holdouts, or real retrieval systems was performed.
