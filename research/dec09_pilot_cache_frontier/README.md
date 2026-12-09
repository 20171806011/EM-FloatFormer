# Which old cache preserves an adaptive phase-reading advantage?

The [six-phase active-pilot result](https://github.com/20171806011/EM-FloatFormer/blob/bdb5f334e50f59eaaa7175688dc45971074a63ab/research/dec09_adaptive_pilot_exponent/README.md) doubled an error exponent with the same number of reads but gave the decoder the exact old phase. This note removes that assumption and closes the complete message-budget table. In this channel, more adaptive reads never replace an old phase distinction the cache already lost. A bit of feedback helps only if it carries a genuinely new distinction from the **raw old phase**. If that bit is available to the sensor but not retained by the decoder, the new bridge must compensate for that placement.

## 1. Contract and exact frontiers

Old phase x and new phase y range freely and independently in Z/6. After q reads the answer must be within one tick of x+y. The old encoder has at most C labels; the bridge sends only a final label with at most D values. The decoder does not see reports, pilot indices, or a separate bit unless explicitly stated. In the default protocol the bridge sees neither x nor its old label during observation. A nonadaptive schedule is preselected, but may freely mix the two pilots or randomize this choice.

The original two-pilot law is unchanged: every report contains independent binary G and H conditional on y and the chosen pilot. G reports parity b=y mod 2 through a BSC with crossover 1/16. The distinguished phases are y=0 in the even group and y=1 in the odd group. With the matched pilot, H reports whether y is distinguished through BSC crossover 1/4; with the other pilot H is fair. Thus only four hypothesis classes are observable, even with arbitrarily many reads:

    A={0}, B={2,4}, C'={1}, D'={3,5}.

(The primes distinguish class names from the message budgets.) Put κ=log(2/sqrt(3)) in nats/read. The **exact best exponents** are κ for adaptive and κ/2 for nonadaptive whenever the matching budget criterion below holds, and both are zero otherwise.

| Information available at the bridge and receiver | Criterion for preserving κ vs κ/2 |
|---|---|
| Bridge blind to the old phase and cache | C≥6 and D≥3 |
| Bridge gets one bit computed from the retained old label | C≥6 and D≥3 |
| Bridge gets one genuinely additional raw-old-phase bit; decoder gets only its C old labels | (C≥6 and D≥3) or (C≥3 and D≥4) |
| Same additional raw-old-phase bit is retained by both | C≥3 and D≥3 |

The extra raw-old-phase bit must be kept or transferred when x is available, not reconstructed from the C-label cache later. Giving the bit to the decoder is a separate storage/interface contract. It is not a free improvement in the original two-channel communication problem.

## 2. Why these are memory requirements, not sample-complexity claims

The minimum conditions are about whether one can serve each indistinguishability class **at all**.

For fixed old x, and a center in absolute target coordinates, each of the two nonrepresentative classes forces a single center:

- B has targets x+2, x+4, forcing center x+3.
- D' has targets x+3, x+5, forcing center x+4.

The radius-one balls around the two targets intersect at precisely that center. On the other hand, the two representative targets x and x+1 can both be served by center x (also by center x+1). Neither representative can be served by either of x+3,x+4. Thus a fixed old x requires **three** distinct bridge-result centers, and exactly three suffice. With x stored exactly, the blind bridge uses labels for the shared representative answer and the two nonrepresentative classes. All decoder rows can interpret them as centers x, x+3, and x+4 respectively. The bridge only needs the new class, not x.

**The old cache cannot collide in the blind or redundant-bit contract.** If x≠x' share an old label, the sensor sees the same old-side context for both (none, or a bit that is a function of that label). For y∈B the report law under every possible pilot is identical across both y values, independent of old phase. Consequently every one of the four combinations of these old and new states has the same controlled transcript law. The decoder would need a center valid for class B at x and at x', but these force different centers. Every output therefore fails at least one of the four combinations. The worst-state error is bounded away from zero, regardless of q, D, pilot adaptivity, or whether the whole retained old label is revealed to the sensor.

**A raw bit available only to the sensor must resolve every old-label collision.** At time of encoding send the sensor b(x)∈{0,1} and give the decoder only its old label a(x). If (a(x),b(x)) collides for two old phases, the same argument applies. Hence C≥3. If any old cache cell has two possible phases (necessarily with differing b), the decoder's row has one fixed menu of at most D centers for both. Each phase requires its two forced nonrepresentative centers. For a nonadjacent old pair their union has four elements. For an adjacent pair x,x+1, the union is {x+3,x+4,x+5}; it cannot serve the odd representative y=1 at old x, whose centers would be {x,x+1,x+2}. A fourth is still necessary. This argument covers all pairs by cyclic relabeling. Thus if C<6, the sensor-only bit requires D≥4. It also cannot waive the D≥3 requirement at a single known old phase.

These geometry obstructions establish a **uniform positive failure floor**, not just failure of one decoder design. For fixed encoders and decoder rows, an obstructed menu leaves some observationally identical item without any uniformly acceptable final label. Couple the same pilot/observation trajectory across the states of that item; every realized answer is wrong in at least one such state. The sum of the relevant state error probabilities is at least one. Averaging over all 36 state pairs therefore bounds risk below by 1/36 whenever the budget test fails. If the encoders or decoder use random coins independent of the states, first condition on their tapes, apply the same uniform-state bound for each deterministic table, and average. Adaptive pilot choices cannot break equality of two report laws that agree at every pilot.

## 3. Matching protocol with a sensor-only bit

Pair adjacent old values: the decoder's three old labels are a=0,2,4, with x∈{a,a+1}. Store the bit b=x−a=x mod 2 at the bridge only. For every decoder row a, the four final labels mean the absolute centers

    a+1, a+3, a+4, a+5   (mod 6).

The wiring is identical in every row; the bridge does not know a and does not send it. After estimating the new class:

- For either representative A or C', send the **same** first label, independent of b. The decoder always answers a+1. For either old x=a or a+1 and either y=0 or 1, the true sum is one of a,a+1,a+2, so the center works for all four cases.
- For class B, send the label for relative offset b+3 (3 or 4). The decoder then outputs a+b+3=x+3.
- For class D', send the label for b+4 (4 or 5), producing x+4.

Thus three old labels, one sensor-local bit, and four return labels suffice. The decoder never needs to reconstruct the bit as separate data. If the decoder retains the bit too, it reconstructs x=a+b and uses the original three return labels instead; fewer old labels cannot distinguish all six phases even with this bit.

## 4. Why the feasible budgets keep the two exact exponents

For all feasible budgets, above wiring turns a correct estimate of the four new classes into a correct approximate answer. The active majority-routing protocol from the previous result uses q total reads and estimates these four classes with worst-case error at most K exp(−κq), with K independent of q, by bounding the tail of the last wrong-pilot time. A balanced preselected schedule uses q total reads and estimates the same classes with error at most K' exp(−κ floor(q/2)). In the sensor-only variant the bit changes only the terminal label, not these sensing policies.

Conversely fix any one old x (and its bit, if any). Each parity triple is incompatible, even if there are unlimited labels. Under either pilot, all three true phases share the same cue law; replacing the matched pilot's H with a fair reference yields a per-read KL bound of κ, and the other pilot contributes zero. The controlled change-of-measure bound gives active exponent at most κ. For any preselected mixture, one parity's triple has a matched count at most q/2. As in the original proof, at each transcript the error mass across that triple is at least the smaller of its two report likelihoods, whose binary BSC overlap exponent is κ times its matched-read count. This gives best fixed exponent at most κ/2, including randomized preselected schedules by averaging the uniform-state bound over the selected schedule. Fixing x means that any old feedback is constant for these upper bounds. Accordingly the table includes exact rates, not just vanishing risk.

At ordinary fixed-length binary widths the blind protocol requires three old bits and two return bits. The sensor-only protocol can move one of those old bits to the sensor: two old bits retained at the decoder, one sensor bit, and still two return bits (now four labels rather than three). This is a relocation of old information, not a reduction in total raw old bits.

## 5. Reproducibility and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true PilotCache.lean | cmp - lean-axioms.txt

Lean 4.19 checked six declarations: both forced centers, the blind three-label protocol, both necessary decoder-menu sizes, the sensor-only four-label protocol, and the old two-way split. The rate proofs and randomization arguments are written, not end-to-end verified in Lean. The independent exact program enumerates all 203 old partitions and all 12,992 partition × context-bit assignments, including 2,430 redundant-feedback assignments. Without assuming the stated geometry it optimizes over all decoder-row menus by intersecting their state-coverage masks and computing the exact minimum bridge-label cover. At exactly three old labels, 120 raw-bit assignments avoid collisions: 36 admit D=4, 36 need D=5, and 48 need D=6. So one fresh bit does not make every three-label partition equally good. No real recordings or new compute expenditure were used.
