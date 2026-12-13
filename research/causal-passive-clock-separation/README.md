# P4 · When the same posterior must get different forecasts
**Independent new four-letter example.** This is not the missing earlier six-level
package and does not verify any of its theorems. There is no choice of sensor,
adaptive second probe, delayed question, or action here. Every word is generated
by the same stationary passive source. “Two steps” below means two ordinary
arrivals, not a two-round active information-gathering theorem.

## Result

After seeing a finite word, forecast whether the next visible symbol is A.
Minimize the supremum of absolute probability error over every word, including
the empty word. A deterministic controller remembers only a label. Its update
reads the label and next symbol, its report reads just the current label. Where
stated, the clock t is also a free input to both maps. No previous report or
random tape is available. “Same-time tie” means equal posterior implies equal
report at a common t; “global tie” compares all pairs of words, irrespective of t.
Neither restriction explicitly requires equal labels.

| At most two labels | Optimal error through t=2 | Optimal error for all times |
|---|---:|---:|
| Free reports, clock allowed | 1/16 | 1/16 (stationary strategy) |
| Same-time tie, clock allowed | 5/64 | 1/12 (alternating strategy) |
| Global tie, clock allowed | — | 1/8 |
| Same-time tie, stationary update and report | — | 1/8 |

The dashes mean not used. At 1/16 tolerance, **two** labels are necessary
and sufficient without a tie; **three** are necessary and sufficient with
either tie. The tie obstruction appears on the second arrival, not merely
asymptotically. This shows why the clock and the exact meaning of report
consistency belong in the statement of a memory theorem.

## A finite, stationary, noisy signal source

Let x be the hidden-state-1 posterior; initially x=1/2. The four symbol
matrices, with current hidden state indexing rows and next hidden state
indexing columns, are given after multiplying by 8:

    A = [1 0; 3 0]   B = [0 3; 0 1]   L = [2 0; 1 1]   H = [1 1; 0 2].

Their sum divided by 8 has both rows (1/2,1/2), so the hidden marginal
is stationary. Multiplying (1−x,x) by each matrix, summing and normalizing
gives the following recursion.

| symbol | conditional probability | posterior after observation |
|---|---:|---:|
| A | (1+2x)/8 | 0 |
| B | (3−2x)/8 | 1 |
| L | 1/4 | x/2 |
| H | 1/4 | (1+x)/2 |

The symbols have positive probabilities at every posterior. Individual joint
transition entries need not be positive. All updates are strict contractions,
with Lipschitz constants 0,0,1/2,1/2 summing to 1. An initial stretch of L,H
has the same likelihood under every prior. The first A or B changes relative
likelihood by at most 3 and erases all prior dependence of the suffix. This
proves the bidirectional likelihood-ratio bound 3 for every word, sharp
on A at the two pure starts.

Write p(x)=1/8+x/4. Measuring reports in x-units by the inverse affine
map changes the error budget e to r=4e. Readouts outside [0,1] in x-units
are allowed in all lower bounds. All explicit upper-bound readouts are in
[0,1]. Words in this text and Python are chronological; in Lean the most
recent arrival is at the head of the list.

## The two-arrival obstruction

At every positive time, the resets give reachable posteriors 0 and 1.
For r<1/2 these need two distinct reports and hence use both labels, called
low and high at that time. The low report is ≤ r and the high report ≥ 1−r.
Thus x<1−2r forces low, and x>2r forces high. The labels can be renamed
afresh at each time; this argument makes no stationarity assumption.

At the first arrival the posteriors for A,L,H,B are 0,1/4,3/4,1; no
tie is possible. If r<5/16 then A,L are forced low and H,B are forced high.
After the next arrival HL has posterior 3/8 and is forced low, so BL must
also be low by deterministic updating. LH has posterior 5/8 and is forced
high, so AH must also be high. Yet **BL and AH both have posterior 1/2**.
Their reports differ by at least 1−2r in x-units, although their distance
is at most 2r by accuracy. Thus r≥1/4 even without a tie, and at r=1/4
the reports are exactly 1/4 and 3/4, i.e. forecasts **3/16 and 5/16**.
If the tie is required then r≥5/16.

Free reports: use low after A,L and high after B,H; initialize low. The
posterior is always in the appropriate closed half, with midpoint reports
1/4 and 3/4. This works forever. One label cannot even fit the first resets
at this tolerance.

For sharpness with the same-time tie at horizon 2, start with the same
first update. At t=2 send A to low, B,H to high, and L to the previous label.
The low set is {0,1/8}, high set {3/8,1/2,5/8,7/8,1}. Use their respective
midranges. The worst radius is 5/16, or 5/64 in probability.

## A clock is worth something, not everything

For any t≥1, let q and 1−q be posteriors reachable at time t, q<1/2.
Use these two parents in place of the two nonreset symbols above. The
same low/high collision is forced if

    2r < min(1−q, (1+q)/2).

Indeed the parents must share the labels of 0 and 1 respectively, and
the children H(q), L(1−q) must be high and low respectively. Appending
H to 0 or L to 1 yields the same posterior 1/2 but opposite reports.
Starting at 1/2, words of length t on L,H give every dyadic midpoint
(2k+1)/2^(t+1), by the two half-interval maps. Take k=floor(2^t/3);
the resulting q tends to 1/3 as t increases. Consequently any r<1/3
violates the tie after finitely many steps. This is a limit of valid
finite obstructions, not a numerical extrapolation.

A matching time-dependent controller uses a low/high cut c=1/3 at even t
and c=2/3 at odd t. Low means x<c. A,B reset as before. With the even
cut, L always goes low and H preserves the label; with the odd cut, H
always goes high and L preserves it. Thus the controller can track the
proper interval using the parity of the clock and a single label bit.
Use interval midpoints at each time. The largest interval width is 2/3,
so e=1/12. Equal posteriors within a time always receive equal forecasts.
This construction does not count clock parity against memory.

## A stationary controller or a cross-time tie removes the benefit

Suppose r<1/2. With a global tie, the 0 and 1 reports do not change from
one positive time to another. The common report for 1/2 from time 2 onward
must always be one of those two values. If it is the high value, applying
L to the high label keeps the report high at every step, since 1 maps
to 1/2 and reports distinguish the labels at a fixed time. Starting from
1, repeated L therefore reports high while x tends to 0, which contradicts
high ≥ 1−r. If the common report is low, repeat H from 0 instead.

For stationary decoder and update with just the same-time tie, the
decoder's two fixed distinct values determine which label serves 0 and
which serves 1 at every time. Applying L to the latter always yields the
same label, as does H to the former, and the two resulting reports must
agree. The preceding drift argument applies. Constant forecast 1/4
attains e=1/8 in both models. **A fixed decoder alone with a time-varying
update is not being asserted sufficient for this lower bound.**
In fact the parity schedule can use fixed reports 1/3 and 2/3 in x-units:
low covers [0,2/3], high [1/3,1], both with radius 1/3.

A third stationary name repairs both forms of consistency. Use the bins
[0,1/3), [1/3,2/3), [2/3,1]. L sends the bins to low, low, middle;
H to middle, high, high. A,B reset. Use the bin midpoints, giving e=1/24.
This is an upper bound for three names, not a claim of optimality here.

## Reproduction and scope

See PREREG.md, cpu.json, exact.py and CHECKS.md. The exact radius of a
fixed two-name schedule with free time-indexed reports is half its largest
within-name diameter. If the names share a posterior at a given time and
the tie is compulsory, merge their report sets at that time only. Counts
refer to labeled transition tables including potentially unreachable entries.
The permanent statements above have analytic proofs; finite tests alone
do not certify an infinite horizon. There is no claim of a minimal alphabet
or a universal result for arbitrary models, task classes or noisy active probes.

## Does the phenomenon need zeros in the hidden kernel?

No. The separately registered [strictly positive realization](P4_PLUS.md)
has every joint entry at least 1/96, the identical stationary visible law,
and exactly the same ties and errors. Its pure-start likelihood bound is
5 instead of 3. This is an exact conjugacy, not a robustness claim.
