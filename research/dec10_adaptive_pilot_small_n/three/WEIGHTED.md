# Three-block adaptive energy: unequal-gain extension (written)

In the same three-registered-output model, channels may have arbitrary unequal fixed gains κ_i>0, with channel prices p_i=1/κ_i. At a shot with absolute half-gaps x_i, the charged energy is at least C=Σ_i p_i x_i. All three labeled outputs are retained on every shot. Bias b is an arbitrary common additive offset for one shot with |b|≤B, resetting independently of other shots, and each local error is separately bounded by η. Put m=min(B,η) (m=η for unrestricted b) and T=η+m. Then the exact continuous infimum of worst-case total energy is **T Σ_i p_i**, identical to the fixed-schedule value; equality is not sufficient. For integer η and B (or unrestricted bias), integer amplitude choices, the exact minimum is **(T+1)Σ_i p_i**. These extensions are **written**, not part of the equal-gain unrestricted-bias Lean kernel certificate.

## Three possible adversary moves

- A quiet action, Σ_i x_i≤T, admits report zero in all eight worlds by the common intersection of the bias intervals. If some signs are already known to be fixed among candidate states, subtract those coordinates' common ideal signals to obtain the same criterion with the sum over variable coordinates. This shift just chooses a raw report whose known-coordinate component is its ideal, not a different readout or free sensor.
- Two worlds differing in bit i can give a common full report whenever x_i≤T, using opposite biases of magnitude m. Therefore a remaining budget at most Tp_i cannot distinguish that edge. In a pool of three worlds along consecutive edges labeled i and j, the minimum budget must exceed T(p_i+p_j). To see this, assume p_i≤p_j and choose the quiet report after subtracting all known coordinates' ideal signals until a shot has x_i+x_j>T. That first strong shot already costs more than Tp_i. If x_j≤T, hold edge j with less than Tp_j remaining. Otherwise it has cost more than Tp_j, forcing x_i≤T and leaving less than Tp_i, so hold edge i.
- Call pair ij **path-feasible** if x_i,x_j≤T and x_i+x_j≤2η+m. Then one report keeps three worlds along a path flipping i and then j with all other signs fixed. Choose ideal sign patterns (−,−), (+,−), (+,+) on i,j and offsets m, m−d_i, m−d_i−d_j for d_k=2(x_k−η)_+. Their total drop is at most 2m, so all biases are legal and the three centers at each output have width at most 2η. Each output can be chosen in their common closed local-error interval. If k is the omitted coordinate, this defeats a strategy with total initial budget at most TΣ_i p_i whenever C≥Tp_k. Likewise, retaining a singleton edge i suffices whenever C≥T Σ_{j≠i} p_j.

The unchanged-coordinate shift in the second move is important for unequal gains. It makes the quiet criterion depend only on the two unknown bits, even if the policy spends a large amount of energy unnecessarily on the unchanged third coordinate.

## Exhaust the first strong shot

Order the prices p₁≤p₂≤p₃. Follow common zero reports until the first shot with Σ_i x_i>T. This shot has C>Tp₁. If there is no strong shot, the eight worlds do not separate. In the remaining cases assume the original budget is at most TΣ_i p_i.

1. **At least two x_i>T.** Their charge exceeds their two thresholds, and the third coordinate cannot also exceed T under the total budget. Retain the third singleton.
2. **Exactly one x_k>T.** The other pair ij is path-feasible if x_i+x_j≤2η+m, and C>Tp_k suffices. Otherwise x_i,x_j>η (each is at most η+m), and their combined cost exceeds η(p_i+p_j)≥T min(p_i,p_j). Then keep the more expensive bit of i,j as a singleton: the first shot already charged more than both other thresholds.
3. **All x_i≤T.**
   - If 23 is path-feasible it suffices, since C>Tp₁. Otherwise x₂,x₃>η and C>η(p₂+p₃)≥Tp₂. Use path 13 if feasible.
   - If both 23 and 13 fail, all x_i>η, and C>ηΣ_i p_i. If p₃≥p₁+p₂, then C>T(p₁+p₂), so keep singleton 3. Otherwise C>Tp₃, so use path 12 if feasible.
   - If all three pairs fail, S:=x₁+x₂+x₃>3η+(3/2)m, x₂+x₃>2η+m and x₃>η. Weighted summation gives
     `C = p₁ S + (p₂−p₁)(x₂+x₃) + (p₃−p₂)x₃ > (η+m/2)p₁ + (η+m)p₂ + ηp₃ ≥ T(p₁+p₂)`.
     The last inequality is ηp₃≥(m/2)p₁. Retain singleton 3.

If T=0, the zero-energy boundary has zero excitation and is trivially ambiguous. Any budget above TΣp_i is achieved by three fixed axial shots each at amplitude strictly above T, choosing either the driven report itself (B≤η) or the driven report minus a dark simultaneous reference (B>η).

## Integer strict margins with arbitrary prices

Now use h=T+1 as the strict activation threshold. The same quiet report works for S<h, so the first strong shot costs at least hp₁. A singleton survives x_i<h; to defeat a budget strictly below hΣp_i it suffices to charge at least h times the sum of the *other* prices. Likewise a retained two-edge path on i,j requires budget at least h(p_i+p_j), and retaining it suffices if the first strong shot costs at least hp_k. The midpoint construction needs only integer biases and allows choosing each report as max center minus η. The path-feasibility cutoff remains x_i+x_j≤2η+m with each x_i≤T.

In cases 1 and 2 replace the strict individual activation cost Tp_i by hp_i, and note a bad pair (satisfying each x≤T) has both x≥η+1. Thus its combined cost is at least (η+1)(p_i+p_j)≥h min(p_i,p_j). In case 3 carry out the same first two pair checks using η+1 instead of η in the price argument, using 2(η+1)≥h. If all three path checks fail, S≥3η+(3/2)(m+1), x₂+x₃≥2η+m+1 and x₃≥η+1. The weighted sum then satisfies
`C≥(η+(m+1)/2)p₁+(η+m)p₂+(η+1)p₃ ≥ h(p₁+p₂)`.
The second inequality follows since p₃≥p₂,p₁, m≤η, and η≥1 whenever all three checks fail: the difference is (η+1)p₃−p₂−((m+1)/2)p₁≥0. For η=0 all coordinates ≤T=0 in this case, so all-pair failure is impossible. Three fixed axial h-amplitude shots attain hΣ_i p_i (prices need not be integers). The assertion remains true for real-valued reports and errors with integer radii and amplitudes: the integer histories in the lower bound remain legal and the upper sign decoder applies to all real reports.
