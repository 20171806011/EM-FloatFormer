# One fresh polarity anchor can require two old orientation bits

A receiver can know exactly which of two old modes is relevant and still not know its signed response. One independent known-positive pilot resolves the **fresh** sign, but does not restore either of the **old** signs discarded by a cache built only to report uncertainty. Which old sign matters is revealed after encoding. This is a finite minimax statement under a shared-gain, bounded-error contract, not a device or learned-receiver result.

## What each side can see

The old record has two real coefficients $x,y$. The encoder sees both once and writes a deterministic fixed message before the two new binary signs $r_1,r_2\in\{-1,1\}$ or the gain are known. Define old sum/difference modes $a=x+y$ and $b=x-y$. Initially take $a,b$ independently in $\{-L,\ldots,L\}$ (all pairs allowed; $x=(a+b)/2$, $y=(a-b)/2$). The target is the physical signed matched sum $x r_1+y r_2$.

There are **two actual fresh payload observations** $Y_i=g r_i+e_i$, not free old bits. A trusted certificate gives $|g|\ge g_0>\eta\ge0$, $|e_i|\le\eta$, and assures the same fixed gain, timing and sign convention for both; it does **not** specify $\operatorname{sign} g$. Both gain polarities are allowed for every original record. No assumed stochastic noise or independent-error averaging. Thus the signs of the reports tell the true relative parity $p=r_1r_2$. The target is $r_1v$, with $v=a$ if $p=1$ and $v=b$ otherwise. Analog amplitudes are available to the decoder. For every feasible analog pair the transformation $(g,r_1,r_2)\mapsto(-g,-r_1,-r_2)$ leaves both numbers **exactly unchanged**, even with the same error realizations. The feasible target set given the exact old record and the pair is therefore $\{-|v|,|v|\}$; its tight enclosing interval is $[-|v|,|v|]$. Interior values need not be feasible.

One optional extra physical observation is the response to an independent calibrated, known-positive pilot of amplitude $A$: $P=gA+e_P$, $|e_P|\le\eta_P$. This means an independently identified reference, **through the same current gain**, not independent noise. If $Ag_0>\eta_P$, the pilot identifies $\operatorname{sign} g$ and therefore both true signs, though not necessarily $|g|$. A stale pilot, one probing a different gain, and repeating either unknown data sign are not such an anchor. If $Ag_0\le\eta_P$, the two opposite gains at magnitude $g_0$ can both report zero for the pilot. For example $g_0=3$, $A=1/3$, both error bounds 1: the two raw reports $(3,-3)$ and the pilot report 0 coexist with target $+2$ or $-2$ for $a=1,b=2$. Keeping all old samples cannot fix that ambiguity. The familiar underlying BPSK polarity/known-sequence issue is described in [CCSDS, TM Synchronization and Channel Coding](https://ccsds.org/Pubs/130x1g1e1s.pdf); the question here concerns *old cache and uncertainty report costs*, not a new carrier-recovery principle.

## Two service contracts, two exact prices

Fix an **integer** permitted half-width $0\le T\le L$. All interval endpoints can be real. For a noninteger tolerance, the split between small and large integer modes uses $\lfloor T\rfloor$; the width-only bucket span uses $\lfloor 2T\rfloor$, not necessarily $2\lfloor T\rfloor$. Formulas displayed below are for integer $T$.

**1. Sharp evidentiary report.** Without the pilot the decoder must state the *same tight hull an oracle with the intact old record would give*, of half-width at most $T$; after a pilot, report the exact signed value. A nonzero mode of magnitude exceeding $T$ mandates the pilot, even with unlimited old bits. A smaller mode need not use it. The minimum old message count is
$$
                N_{\mathrm{sharp}}=(2L+1-T)^2 .
$$
This lower bound **does not require banning optional extra pilots on small modes**.

To attain it, encode each mode by its magnitude for $|v|\le T$, or by its signed value otherwise. Once parity has selected a mode, report the tight hull in the first case and read the pilot for a signed answer in the second. There are $(T+1)+2(L-T)$ labels per mode. For the converse, compare old records whose codes are alleged to agree but whose selected labels differ. Fix whichever parity exposes the difference and, in both old records, choose $g=g_0$, $(r_1,r_2)=(1,p)$ and zero errors. The *entire* pre-pilot analog record is identical, so no adaptive decoder can make different pilot decisions. If it reads, the pilot response $Ag_0$ is identical and the required signed values differ. If it does not read, either a large mode violates width or two distinct small magnitudes require different tight hulls. Offsetting one old mode by changing the other does not help: either parity may be queried. Every Cartesian pair of labels is attainable.

At $T=L$ no anchor is needed for the sharp certificate and the count is $(L+1)^2$. At $T=0$ an exact scalar for every realized query needs $(2L+1)^2$ old messages and a pilot for nonzero selected modes. Conditional on both old magnitudes being positive, the four possible sign pairs give **one identical optimal uncertainty signature**, but both signs are needed if an exact signed answer may subsequently be demanded. Any appended refinement of that signature needs two worst-case old bits, attained by retaining the two signs. If the mode had been known before caching, only its one sign would need retaining in that fiber. The fresh pilot is one *read*, not one stored old bit. The difference in the globally rounded fixed-bit optima $\lceil\log_2 N\rceil$ need not equal two for every $L$.

**2. Accuracy only.** Permit *any* truthful interval of half-width at most $T$, even after anchoring, and do not require a sharp uncertainty certificate. First minimize pilot demand pointwise; then minimize the number of old messages at that demand. This is feasible: take a pilot exactly for $|v|>T$. No distribution over analog noise is needed for this pointwise obligation. With the pointwise obligation the exact old count is
$$
       N_{\mathrm{width}}=
       \left(1+2\left\lceil\frac{L-T}{2T+1}\right\rceil\right)^2 .
$$
Without a pilot all small values can share $[-T,T]$. For positive large values, use consecutive buckets of at most $2T+1$ integers; use mirrored buckets for negative large values. Given the calibrated $r_1$, the signed bucket fits the width bound. The lower bound does not assume these buckets: take one small representative, plus $T+1,T+1+(2T+1),\ldots\le L$ and their negatives. Two distinct large representatives differ by at least $2T+1$, so even after an identical pilot they cannot share an interval of width $2T$. A small and a large representative cannot share a cache word either: fixing the same raw pair forces the *same action* before the pilot, whereas the large world requires it and the small world must avoid it for minimum demand. Cartesian products of representatives are thus mutually incompatible. If unnecessary pilots are traded for further compression this final action argument no longer applies; no such Pareto claim is made.

For **either** contract, with $a,b$ independent uniform integers in the declared range and parity independent of them, the minimal expected fraction of cases needing the optional pilot is $2(L-T)/(2L+1)$; whenever $T<L$, some case still requires one pilot. There are always two payload reads in addition to that optional pilot. This fraction is distributional, not a worst-case or joule measure. Example: $L=3,T=1$ needs a pilot in $4/7$ of cases. Among protocols attaining that demand, exact evidence outputs take 36 messages (6 fixed bits), whereas bounded-width-only outputs take 9 (4 fixed bits). With the latter, “small” says no pilot was necessary; it does not say the receiver knows the original magnitude.

## Control without assuming independent modes

If instead the **raw** $x,y$ are independent integers in $[-H,H]$, the modulus/sign separation is not an artifact of the independent-mode box. The sharp minimum is the count of attainable label pairs, not their unconstrained product. For integer $0\le T\le 2H$,
$$
 N_{\mathrm{sharp,raw}}=(H+1)^2+
    2\left\lfloor\frac{(2H-T+1)^2}{4}\right\rfloor
    +\max(H-T,0)^2 .
$$
Indeed the absolute mode pair $(u,v)=(|x+y|,|x-y|)$ is attainable exactly when $u+v\le2H$ and $u,v$ have the same parity. Every nonzero sign choice consistent with it is attainable by inversion; the corresponding raw interval/swap symmetries include $(x,y)$, $(-x,-y)$, $(y,x)$ and $(-y,-x)$, with coincidences allowed. Group by $u+v=2j$: there are $2j+1$ nonnegative pairs, in total $(H+1)^2$. Each large coordinate doubles its label count. The number with $u>T$ is $\sum_{j=0}^H\max(0,2j-T)=\lfloor(2H-T+1)^2/4\rfloor$; the count with both large follows by subtracting $T+1$ from both coordinates, giving $\max(H-T,0)^2$. The same identical-transcript argument proves optimality on the feasible set. For uniform independent raw samples, each mode has the same triangular magnitude law, so the minimum optional anchor rate becomes $(2H-T)(2H-T+1)/(2H+1)^2$ for independent parity. At $T=2H$ versus $T=0$ one again obtains squared cardinalities $(H+1)^2$ versus $(2H+1)^2$.

## Distinctions and verification

This is not [M7's active analog direction vs fixed sensing exponent](https://github.com/20171806011/EM-FloatFormer/commit/6f95ca60e2b0e0da642bf5e0602c0d82ea56c2ef), [Q3 physical-fault attribution by mixed power](https://github.com/20171806011/EM-FloatFormer/commit/e95e337b59f87321b498aa3608ef7dbddf668685), [Q4's uncertain archival edge on a reference ring](https://github.com/20171806011/EM-FloatFormer/commit/282d70ad4eaa8db671a4fb2a3101b02151a52609), or the [clock/late-source revision benchmark](https://github.com/20171806011/EM-FloatFormer/commit/e339fe85dafc7dbf5f45b7553e1eeb8648df31f7). There is no topology search, target reread or adaptive direction. Two fresh signed reports expose a *relative* coordinate; one independent physical orientation can fix their common sign but cannot recreate unretained orientations of either old mode. A physically usable version would need evidence for common gain at the pilot and both payload times, the certified error bounds and genuinely independent reference value. No hardware, corpus, energy or learned model claim.

Use Python 3 (stdlib) and Lean 4.36.0 (611c117) with mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH:

    python3 -B replay.py | cmp - EXACT.json
    lean --trust=0 -DwarningAsError=true -o Anchor.olean Anchor.lean > actual-axioms.txt
    cmp actual-axioms.txt LEAN.txt
    LEAN_PATH=".:$LEAN_PATH" leanchecker Anchor
    sha256sum -c SHA256SUMS

17 declarations compiled and kernel-rechecked, including full analog sign alias, strict decoding and touching pilot bounds, the actuator-independent target factorization, interval lower bound, sharp label and two-mode product equivalence, four-way old orientation witness, raw-square symmetries and bucket-width inequalities. Full coding optimality, mode/triangular counts and anchor-demand proof are written, not end-to-end Lean. The direct CPU oracle enumerates 432 signed-gain/noise/anchor worlds (56 distinct raw pre-pilot analog pairs), verifies 666 entire cache cells and 15,054 conflicting packing pairs by checking actual actions and every compatible pilot, and solves unrestricted set partitions for 4,096 tiny candidate cells across both contracts. Separate raw-square count and rate checks cover 81 parameter choices; touching-boundary anchor failure is checked with exact rational arithmetic.
