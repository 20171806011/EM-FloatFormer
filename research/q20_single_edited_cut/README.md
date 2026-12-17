# One unaligned, digitally edited cut needs 24 bits, not 16

On the same frozen Q20 34-byte record, retaining enough information to answer the **first raw signed sample** requires 16 bits. Retaining enough to answer the **first controlled edited signed sample** requires exactly **24 bits**. This comparison holds for one scalar prefix at c=1, revealed after encoding. It is not about recovering the entire waveform or supporting general families of edited cuts. The lower bound varies only one int16 aperture, holds the entire native wire fixed, and uses neither recorded data nor additional observations.

The [previous exact prefix count](https://github.com/20171806011/EM-FloatFormer/tree/988875bcc037a734e49cbc7741c43013660bb323/research/q20_late_prefix_cut_basis) gives the optimal cache for raw sums, and for edited prefixes at template-orthogonal cuts. That work shows a collision at c=1, but does not determine the bit count here.

## The exact native conditional count

Take the [pinned Q20 reference](https://github.com/20171806011/EM-FloatFormer/blob/e336208f654948b56ca02e9cf7bfebe821347542/research/dec10_q20_blind_mini/physical.py). Let X be the original 256-sample first aperture, independently varying through its full signed 16-bit box. All other apertures and the case are fixed when taking a lower-bound fiber. Use 0-based samples, let h4 and h8 be the fixed sign templates, S=dot(X,h8), P=dot(X,h4), and mode be the case's ±1. The shaped aperture is X′=X+(128·mode−P/256)h4. The complete old wire recovers S from its last float and mode from the previous float. The target is X′[0]=Q/256, where

    Q = 256·X[0] + 32768·mode − P.

This uses h4[0]=h8[0]=1, so no additional sign appears at this cut.

Write B=65535. The h8-weighted sample h8[i]·X[i] has lower bound −32768 or −32767 according to the sign h8[i]; subtract that bound to make a digit in 0…B. Each pair (h4[i],h8[i]) occurs 64 times, and within each group h4·h8=±1 the sum of the weighted lower bounds is −64B. Set x to the digit at index 0, y to the sum of the other 127 digits in the positive group, and z to the sum of all 128 digits in the negative group. After the shift,

    0 ≤ x ≤ B,       0 ≤ y ≤ C=127B,       0 ≤ z ≤ D=128B,
    S = x+y+z−D,     P = x+y−z.

All such integer triples are feasible: one can fill the relevant slots in order, at each step writing the smaller of the remaining sum and B, then add back each signed lower bound and multiply by h8. This is construction inside the true int16 box; not an independence assumption about recorded RF or amplitudes. With T=S+D, the answer is

    Q = T + 2e − 8388608 + 32768·mode,        e=127x−y.

Upper bound: store j=e+C, which always lies in 0…2C, at encoding time. On a late request derive Q from j and the original wire. This is a fixed 24-bit code, not a claim about working memory during the scan.

Lower bound: take T=D, i.e. S=0. Then **every** x∈[0,B] and y∈[0,C] fits because the residual z=D−x−y is in [0,D]. Every e∈[−C,C] occurs: if e≤0 take x=0,y=−e; otherwise take x=ceil(e/127) and y=127x−e. The pinned case and S=0 make all 34 bytes identical for all of these inputs. The Qs differ because e↦Q is injective. Thus the worst-case alphabet is exactly 2C+1=16,645,891, strictly above 2²³ and no greater than 2²⁴. Contrast the raw c=1 target X[0], which has exactly B+1=65,536 possibilities already on that same central fiber.

## Away from S=0: sparse sets, not just a numerical range

For each shifted known total 0≤T≤2D, reflection of every digit through its midpoint sends T to 2D−T and e to −e. Put t=min(T,2D−T), r=min(B,t), and a=127. At the folded total t≤D the support for each x∈[0,r] is exactly the integer interval

    [a·x−min(C,t−x), a·x].

The right and left endpoints strictly increase. The first interval begins at −min(C,t); the last ends at ar; the intervening positive gap immediately before x≥1 has size max(0,a−1−t+x). To see this, subtract the preceding right endpoint plus one from the next left endpoint; C≥a−1 ensures upper-cap truncation never makes a positive gap unless the claimed one is positive. In particular the outer range alone would incorrectly count impossible answers near extreme totals. Put h=max(0,r−max(1,t−a+2)+1) and G=max(0,a−1−t+r); the exact number of possible answers from that wire is

    ar + min(C,t) + 1 − h(2G−h+1)/2.

This follows by subtracting the arithmetic series of h positive gaps ending at G. The central maximum also follows from inclusion of feasible (x,y) pairs as t grows to D. Examples: one answer at t=0, three at t=1, 8,380,480 at t=65,535, exactly 2²³ at t=65,662, and 16,645,891 at t=D. This formula is not a license to regard a lower-cost near-boundary code as uniformly lossless over all wires.

## The frozen wire assumptions and arithmetic matter

The other apertures are held fixed, and so is the case (including mode). In the first aperture the h4 projection is set by the case and the h8 projection stays at S/256 since dot(h4,h8)=0. The other six projections and both status bytes are fixed, so no other field leaks information about the first aperture on the lower-bound slice. The codec only reads the two first-aperture coordinates, so the upper bound works across all cases. In the pinned program no clipping intervenes. All intermediate edited values are dyadic, with denominator at most 256; scaled sums stay within exact float64 integer arithmetic. Binary32 encodes S/256 exactly since |S|≤8,388,480. The edited sample also needs no rounding at binary32: Q=255·X[0]−Σ_{i≠0}h4[i]X[i]+32768·mode gives |Q|≤511·32768<2²⁴. Distinct inputs need not produce distinct **entire shaped vectors**; the only distinguishable object counted is the single scalar answer. New status or side channels, alternate templates, clipping, reused query families, restricted support, noisy or rounded answer tolerances, and other hardware interfaces may change the count. Neither a timing or hardware energy measurement nor a priority claim is made.

## Reproduction and coverage

Use Python 3 with NumPy (replay used 2.3.5), Lean 4.36.0 with the matching mathlib build (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and leanchecker. Place lean and leanchecker on PATH and include the mathlib and dependency build paths in LEAN_PATH. Obtain the pinned physical.py plus its adjacent SOURCE_MANIFEST.json from the reference linked above, and run:

    PHYSICAL_REF=/path/to/pinned/physical.py bash reproduce.sh

The script validates their exact Git blob IDs and does not open WAV data. The frozen CPU log checks 96,628 small (x,y,z) triples, 1,519 levels including 432 with holes; independent interval merging checks 1,377,034 intervals at 33 full-width totals, not the full set of raw inputs or the 16-million central answers. The actual shape/encode replay tests 348 deterministic synthetic source vectors, all 72 cases (25,056 complete native wires), including 110 chosen central sidecars realized as explicitly invertible int16 samples. All tested central wires are identical separately per fixed case; distinct tested sidecars produce distinct scalar answers.

Lean checks 18 declarations for the exact conditional alphabet in the formal integer model, translations and box sums, symmetry and interval membership/monotonic accumulation, the local gap expression, a concrete injection of the central answers plus an all-total codec injection, 24/16 bit comparisons, fixed sign pair counts and equal low offsets, signed sample bounds and the edited output's dyadic magnitude bound. The full NumPy wire semantics and the closed-form arithmetic-series count are written derivations with independent CPU checks, not an end-to-end Lean proof of the implementation.
