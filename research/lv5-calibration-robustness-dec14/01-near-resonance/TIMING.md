# Exact timing and feedback threshold

Use the model, notation and inequalities in [LOCAL.md](LOCAL.md).
Set \(p=1/4,\ r=3/10,\ t=p+r-2pr=2/5\),
\(J=D_0(1/8)\), and \(\epsilon=39/50000\) nats.
By (3), \(1/128\le J<.007834\).
Both orders have **the same full-history ceiling**. Seven and eight refer
to alphabet sizes, not rounded bit counts.

## A positive seven-state witness: order \(p,p,r\)

Take \(a=319/1280,\ b=319/640\). Use face A with
\(U=1/2,\ V=41/240,\ R=79/240,\ H=0\).
Here is the entire menu actually used (a positive answer means membership,
then flipped by the noisy channel). All endpoints are rational.

| Prior replies | Command |
|---|---|
| none | \([0,1/2)\) |
| 0 | \([0,1/2)\cup[401/480,1)\) |
| 1 | \([161/480,1)\) |
| 00 | \([0,961/1440)\) |
| 01 | \([41/480,1/2)\cup[281/480,401/480)\) |
| 10 | \([0,107/480)\) |
| 11 | \([41/480,161/480)\cup[281/480,1)\) |

Retain each prefix, then replace 011 by the same label as 111. Predict
the true posterior **conditional on the stored label**, not on the
unavailable third-step path. The label probabilities in lexical order
(omitting 011) have numerators
\(321,321,319,321,321,319,638\) over 2560.
Only the second receipt is slightly biased given its past;
\(\Pr(Y_2=1\mid Y_1=c)=319/640\).
From the grouped distribution and tight rows in (1) and (4), the deficit is
\[
 D_0(1/320)+(79/800)D_0(1/8)
 \ <\ .000778389\ <\ \epsilon.
\]
Indeed \(4a=2b=319/320\), and the \(3+\) component has total
target mass \((79/240)(2/5)(3/4)=79/800\); the other supporting
rows merge at zero internal cost. Applying (3) gives the strict inequality
using rationals only. Six labels are impossible by [LOCAL.md](LOCAL.md).

## Three ablations and a timing control

The following are lower bounds for **every** policy in the indicated
class, including adaptive searches over different command sets. Shared
randomness may be revealed for free to the decoder in the lower bound.
Restrictions on commands and on full-transcript balance hold conditionally
on the independent tape, so hidden mixing does not evade the restrictions.
For any merged pair not diverging at tick 1 or a deterministic controller
with a skip, the stronger exclusions of [LOCAL.md](LOCAL.md) apply.

1. **All branches balanced.** If each reply is fair conditional on the
   full earlier replies then \(a=1/4,\ b=1/2\). The A plane forces a
   deficit at least \(J/10\ge1/1280>\epsilon\). A greedy policy keeping
   the full transcript maximally informative lacks the needed skew.

2. **Second command blind to the first reply.** Both root branches
   must use the same second predicate. If the targeted second digits
   agree, the two second agreement indicators agree at each point.
   Only \(3+,3-\) among the four matched rows are possible, so
   \(K\ge S/128\) (also true for unmatched rows).
   If the digits differ, matched rows require \(B_2=3/8\).
   Unmatched rows have \(K\ge S/36\ge .30 B_2/36\);
   in either case \(K\ge(B_2-3/8)/120\).
   By (2), the two alternatives give respectively
   \[
   1/512-1/256^2,\qquad 1/960-1/240^2 .
   \]
   Both exceed \(\epsilon\). This disables the read-1 to read-2
   control link only; the controller may still store the first reply.

3. **Third command blind to reply 2.** Allow it to depend arbitrarily
   on reply 1. For each of the two first-digit branches mark as special
   the third digit of *its* targeted leaf, also on the off-target
   second branch. Let \(Z\) denote the conditional likelihood of
   seeing that special third digit, summed over both earlier replies.
   Integrating out the second channel gives
   \[
      Z=(3/4)(.30+.40k)+(1/4)(.30+.40k'),
   \]
   because the third predicate ignores the second receipt.
   For all sixteen orientation patterns the following rational
   certificate holds:
   \[
   K\ge \frac{B_2-3/8}{160}
          +\frac{(8/3)S-(16/15)(B_2-3/8)-Z}{1000}. \tag{5}
   \]
   To reproduce, use the four matched rows of LOCAL, replacing
   \(J\) by \(1/128\) and \(j\) by zero, and the other twelve
   rows with \(K\) replaced by \(S/36\). For each pattern compute
   \(A=(3/4)(1/4+i/2)(.30+.40k)\),
   \(B=(1/4)(1/4+i'/2)(.30+.40k')\);
   \(S=A+B,\ B_2=(3/4)(1/4+i/2)+(1/4)(1/4+i'/2)\).
   The sixteen inequalities are checked in the Lean profiles and by
   independent rational CPU arithmetic. The contrast is constant on
   the pair (both have the marked digit), both siblings, off-prefix
   marked leaves and off-prefix unmarked leaves respectively. Before
   the additive constant these four coefficients are
   \[
    1/160-16/15000+8/3000-1/1000,\quad
    1/160-16/15000,\quad -1/1000,\quad 0 .
   \]
   Range at most \(1/125\), nominal means
   \((S,B_2,Z)=(1/4,1/2,1/2)\). By (2) the deficit is at least
   \(1/1280+1/30000-1/250^2>\epsilon\).
   This is strictly an immediate-link statement. It does not classify
   every arbitrary coarsening of the second label.

4. **Interchange ticks 2 and 3, unrestricted feedback.**
   For \(p,r,p\), the B plane is \(2J(S-3B_2/8)\).
   On a negative bracket use nonnegativity instead. Thus
   \(K\ge(S-3B_2/8)/64\), of contrast range \(1/64\).
   By (2), the lower bound is
   \(1/1024-1/128^2=15/16384>\epsilon\).

In all four cases the preset Gray code satisfies the restrictions with
eight stored labels and zero loss. Thus each minimum is exactly eight.
Neither memory accounting nor the third-read feedback restriction
silently removes the right to retain a receipt for the final prediction.

## A real fourth *model* read on the same latent

At each of the seven labels, ask whether \(X\) is below the **merged
label posterior median**, not a new sample. Keep the old label and the
new noisy answer (14 names). At error \(1/4\), all seven conditional
reply probabilities are \(1/2\). This attains the whole added capacity
and preserves the previous deficit. A deliberately wrong lookup on
the merger alone replaces its median \(1/2\) by another label's
\(7369/10080\). The reply probability becomes \(1037/1740\).
Even under optimal posterior decoding that costs an additional
\[
 (319/1280)(1037/1740-1/2)^2 > .0022957
\]
as a **lower bound** by weak Pinsker. This checks the actual state-to-action
link; it does not claim that every different action would fail. These are
exact synthetic probability calculations, not observations from hardware.
