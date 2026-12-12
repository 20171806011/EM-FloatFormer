# Timing, resources and units

## One world, many questions

The world is a fixed function $h:\{0,1\}\to\{0,1\}$. Neither controller nor selector receives a live readout of $h$. The performance statement quantifies over **every pair** (world, selector), so a lower-bound witness may pick a world and compile a selector table for it before execution. The selected world does not change by branch. A selector's run-time inputs are only the public transcript.

1. Before play the controller gets a private source point $\omega$ with a fixed known distribution on a finite set, independent of $h$, all truth bits and all channel randomness. A controller is deterministic given its private resources and observations. There is no uncharged randomization over programs.
2. At round $t$, the selector announces $q_t\in\{0,1\}$. In the precommitted case it uses a word chosen in advance. In the adaptive case it may use all previous $(q,a,z)$ triples. No future question or selector program is revealed to the controller.
3. The controller selects $a_t\in\{0,1\}$ before observing $z_t$. Its matching event is $a_t=h(q_t)$. The controller may use the public past and the private information allowed by its source interface. The preannounced question is not a private coin. A static seed may be independent of the initial environment without remaining independent of the transcript.
4. The truth $Y_t$ is fresh and fair. The sensor produces a raw sign $Z_t$. With $d\in[0,1/2]$,
   $$\Pr(Z_t=Y_t\mid Y_t,a_t,q_t,h)=1/2+d\,\mathbf 1\{a_t=h(q_t)\}.$$
   Channel randomizations are independent across rounds given the inputs. At $d=1/2$ a match returns the truth; a miss returns independent fair noise. The controller reports a bit. The public record contains the chosen action and raw sign, **not** the truth, correctness, any subsequent score, or an arbitrary additional report signal. A controller cannot signal through a strategic report. In the sign-forgotten control, only the first action is retained by the parties, not its raw sign, report or any function encoding the sign.

No prior on the world is assumed. Uniform averages over the four worlds bound a minimum or exhibit a tight strategy. They are not a change to a Bayes objective. Random selectors formed by independent mixing of deterministic tables cannot decrease the minimum further. An extra source of randomness for the controller would be a different experiment.

## Why match units are valid

Condition on all inputs before a read, including the private point, the world and the current action. Summing over the two values of $Y_t$ gives $\Pr(Z_t=z)=1/2$ for either $z$. This holds even at perfect reliability on a match; it does **not** assert that the sign and truth are independent on a match. At a miss no report beats $1/2$; at a match, reporting $Z_t$ attains $1/2+d$ and is optimal. Reports have no separate effect on the future. Thus the sign is public fair randomness *after* the current action. It does not teach either party which coordinate value is correct.

Let $H$ be expected matches and $N$ expected paid receipts. With a fee $dc$ in correct-report units per purchase the optimal report yields
$$
\mathbb E[\text{number correct}]-dcN=T/2+d(H-cN).
$$
The normalized net score is $H-cN$. The perfect-match fee is $c/2$, not $c$ lost correct reports. For $d>0$ this positive affine transformation also converts guarantees, using baseline $1/2$ for a one-stage guarantee. At $d=0$ prediction accuracy is always chance with the optimal report and this fee convention is free; match-unit distinctions are then not accuracy distinctions. Theorems about exact randomness requirements concern match units, or positive $d$ after conversion.

## Resource boundaries

For [unpriced play](FRESHNESS.md), the controller either has arbitrary deterministic tests on the finite source or a specified legal interface. The public transcript is available without a memory cap. We do not identify a source-cardinality cost with a persistent register, read bandwidth, random-bit generation rate or energy cost. A $T$-bit source sampled at time zero may suffice.

For the [priced problem](PRICES.md), $T=2$. The only initial private variable is a prepaid fair $B_1$. The first action is an arbitrary function of $(q_1,B_1)$. After the second question the controller may optionally acquire a correlated second bit exactly once. A decision to purchase, if made, precedes observing that bit. There is no buying before $q_2$, waiting for a free randomizer, or conditioning purchases on the unobserved flip. Already public observations and $B_1$ may be used again. The first raw sign is independent of the entire pair of receipt bits before conditioning on an adaptive question.

These restrictions matter. For example, if the first raw sign were **private** instead of public and the first action used $B_1$, that hidden sign could supply the final fair action for free. If both sides forget it, it cannot even be used to choose public response orientations.
