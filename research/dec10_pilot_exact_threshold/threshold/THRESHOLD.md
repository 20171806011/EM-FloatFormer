# Exact minimum dimension for an advantage from adaptive pilots at small shared bias

## Claim

The registered, *resetting*-bias model is exactly that of [the previous small-bias bound](https://github.com/20171806011/EM-FloatFormer/commit/a5c8f6cf4faf5654b988f2119d2e28a620aa07e0): in each shot the policy chooses signed amplitudes t_i and reads all coordinates y_i=s_i t_i+z+u_i, with one shared |z|≤B per shot and independent admissible |u_i|≤e. The unchanging word s ranges over all n independent signs. Every admissible history must terminate after finitely many shots with the right whole word. Charge the sum of absolute amplitudes over all shots on the worst path. Equal gains are set to one; divide by the common positive gain to undo this normalization. No stochastic assumptions or physical power measurements enter.

Assume e>0 and 0<B≤e, and put T=e+B. The fixed-design infimum is nT. If (n−2)B≤2e then **every correct adaptive strategy has an admissible finite path costing strictly more than nT**. Its optimal infimum is still nT, not strictly greater, since fixed designs approach nT. Conversely, if (n−2)B>2e, even a strategy with at most one follow-up achieves cost strictly below nT. Thus the first useful dimension is **floor(2e/B)+3**, with equality in the inequality on the no-saving side. For B/e=1/2, 1/3 and 1/10 this gives 7, 9 and 23. This does not determine the unrestricted adaptive infimum above the dimension threshold.

## Lower bound: a single common transcript

Relabel by the polarities of each shot for its local geometry; this permutes signs of the current candidate set and does not assert signs can change across shots. The adversary maintains a shared transcript containing either a full cube with m free axes or a **star**: one sign word and all m of its single-coordinate flips. Words outside the maintained subset do not matter. Initially the full cube has m=n. Charges below use only S, the sum of magnitudes on the currently free axes (total shot cost is at least S). Restricting any k axes to their center signs retains a star on all others; for a cube any fixed signs work.

If S>mT, finish the lower-bound accounting. Otherwise choose 0≤k≤m−1 with kT<S≤(k+1)T, setting k=0 when S=0. Provisionally fix the k largest free magnitudes. The next largest retained magnitude x satisfies (k+1)x≤S, hence x≤T. Let y be the next magnitude, or zero if none.

**Ordinary shot, x+y≤2e.** Return the signed ideals on fixed coordinates and zero on the others. For each remaining word choose the offset opposite the sign of the x contribution, of magnitude h(x)=max(x−e,0). It is ≤B≤e, x−h(x) lies in [0,e], and y+h(x)≤e. All signs on retained axes remain possible; the same word-specific offset is used at every coordinate. Cost ≥kT pays for the k restricted axes. This includes one-axis cases since T≤2e.

**Exceptional shot, x+y>2e.** Both retained axes exist; x>e. Write S≥(k+1)x+y≥(k+2)(x+y)/2>(k+2)e. Consequently (k+1)B>e and k≥1.

1. **First exception** (current set still a cube). Set X=h(x), Y=h(y), H=X+Y. First H≤B: if y≤e then H=x−e≤B. Otherwise x+y≤2(k+1)T/(k+2)≤2e+B, since kB≤(n−2)B≤2e. For any third retained magnitude w≤y, one also has w+H≤e. Indeed in that case k+1≤n−2, so S≤(k+1)T≤(k+3)e. If y>e and the claim failed then x+y+w>3e; adding kx gives a contradiction. If y≤e and the claim failed then x+w>2e, and S≥(k+1)x+y+w≥(k−1)x+2(x+w)>(k+3)e, again impossible.
   
   Retain (++), (−+), (−−) on x,y, with offsets −H, X−Y, H respectively. On each coordinate, the three centers (signed ideal plus offset) have spread at most 2e: within one sign the offset range is at most 2H≤2e; across a downward flip of magnitude t the offset difference is at least 2h(t) and at most 2H, giving a center difference in [−2e,2e]. Thus one common report per coordinate exists (e.g. largest center minus e). Report zero on smaller retained axes since w+H≤e, and signed ideals on fixed axes since H≤e. This report fits the three-sign path times the full smaller cube; the product contains a star centered at the middle word with a suitable fixed tail assignment. Only k axes were removed. The shot costs at least kT, and we save its stronger lower bound (k+2)e for joint accounting.

2. **Second exception** (current set is a star). Write l for this shot's provisional count, U for its free-axis cost. Fix the l+1 largest to their *actual center signs*. At least one axis remains; the largest retained magnitude is ≤T. If the new top two are x',y', their sum is ≥0 and ≤2U/(l+3)≤2e: l+1≤n−2 and (l+1)B≤2e. Use the ordinary report with the center signs as fixed; it preserves the smaller star. The two exceptional shots consume strictly more than (k+l+4)e. They jointly fund k+l+1 actual removals because (k+l+1)B≤(n−1)B≤2e+B≤3e. Ordinary shots in between pay separately and do not use that surplus.
   
   At most two free axes now remain. Indeed (k+1)B>e and (l+1)B>e, while (n−2)B≤2e. Hence n−2<k+l+2, so n−(k+l+1)≤2. A third exception with m≤2 would have to have k'=0 to retain a pair, which cannot satisfy (k'+1)B>e. This exhausts all cases even if there were intervening ordinary shots.

Every maintained prefix has spent at least (n−m)T; after a first exception but before any second, use its ordinary kT charge, replacing the two charges jointly when the second occurs. Every non-finishing step preserves at least two worlds, so correct termination cannot occur at that prefix. If no finishing step ever occurred, the nested nonempty candidate sets of a finite sign space would contain a fixed word consistent with the entire infinite transcript (offsets reset, so witnesses may be chosen independently across shots). This contradicts required termination on each admissible history; no uniform shot bound is needed. On the finishing step some retained word gives a legal continuation, and total cost is > (n−m)T + mT = nT.

## Fixed baseline and constructive converse

Two words differing only at coordinate i can share a full shot report whenever |t_i|≤T. Use opposite offsets of magnitude max(|t_i|−e,0)≤B≤e to bring the changed coordinate's two centers within 2e; unchanged coordinates can report their shared ideals. This works at each predetermined shot independently. A separating fixed design must therefore exceed T on every coordinate in some shot, with infimum nT approached by amplitude T+ε on all coordinates. At B=0 the same singleton argument along the actual common zero-on-undriven-axes transcript gives no gain at any n (separate pinned result).

For the converse use uniform first amplitude a=e+B/2+ε. For a given report any two feasible words, ordered by compatible offsets, can change only from + to −. A changed coordinate requires an offset increase of at least 2(a−e); hence three distinct words would need total span ≥4(a−e)>2B, which is impossible. One word terminates immediately. If there are two, choose one axis on which they differ and probe it with amplitude T+ε to resolve them. The cost approaches n(e+B/2)+T, strictly below nT exactly for (n−2)B>2e. Choosing ε sufficiently small gives an actual strict gain, not just an unattained equality.

## Verification boundary

`Threshold.lean` contains 17 kernel-checked statements at an arbitrary common **integer scale**, covering the simultaneous three-world report, absorption on remaining/fixed coordinates, ordinary report with arbitrary signs, exceptional pair/tail bounds, charging and the no-third-exception count. These formulas are not bounded finite sweeps. The common-scale inequalities and interval proof above also hold over reals by the displayed arithmetic; the file does **not** encode the real-valued policy theorem end to end. The retained state combinatorics, sorting, unrestricted policy construction, existential admissible infinite transcript and converse are derived in this write-up; see the separate [abstract termination lemmas](../Termination.lean) for their exact scope. No claim about a real receiver, energy consumed by electronics, a Gaussian offset or a persistent offset is implied.

To replay from this directory (Std only; Lean 4.19.0):
```sh
lean --trust=0 -DwarningAsError=true Threshold.lean > threshold-lean.actual
diff -u audit.log threshold-lean.actual
python3 verify_threshold.py > threshold-numeric.actual
diff -u threshold_replay.tsv threshold-numeric.actual
```
The deterministic script tests actual shared reports and cap/charging constraints on five common scales, including strict neighbors. Fixtures are regression checks, not the proof of the universal quantifiers. The full `#print axioms` output is in `audit.log`, with only standard axioms (subsets of `propext`, `Classical.choice`, `Quot.sound`).
