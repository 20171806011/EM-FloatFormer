# Resolvable observation directions

Baseline: [70eac1cf](https://github.com/20171806011/EM-FloatFormer/commit/70eac1cf6e7fd0f55c09561b0a6e4a275080b6a8).
Independent branch: `research/phase2-resolvable-rank`.

**现在多知道了什么？** 固定有限维紧致动作域（边界有固定邻域扩展）、一致 C-infinity 传感器、
多项式噪声下界和有界损失下，任意多项式预算的主动实验可以由真实预选
采样以任意小幂开销重放。完整转录 TV 可控；同一缓存、原随机种子、
任意历史依赖动作和输出都包括在内。主动风险 eta/2 加重放误差 eta/2，
得到预选风险 eta。具体形式为 L <= A K eta^(-rho)，对每个固定 rho>0。

**排除了哪种解释？** 在这些量词下，“固定光滑的几何结构本身就保证
稳定的幂指数主动优势”不成立。先前光滑局部传感器的反例依靠超多项式小
噪声，因此没有矛盾。常数、对数和其他次幂优势仍然允许；没有宣称同预算
风险相同或最优率极限存在。

**哪个问题值得重想？** 传感器在当前噪声/风险尺度下，需要多少独立
观察方向来重放？光滑性通过控制这个数起作用。主定理并未给出最优秩开销，
也不保证有效率或有限位宽的公共系数计算。

The core estimates are

    uniform error e: TV_K <= sqrt(K) e/(2 nu),
    approximate rank r replay: L=r^2 K,
    TV_replay <= (1+r) sqrt(K) e/(2 nu),
    patched Taylor: e<=B_s n^(-s), r<=D_s n^p.

Choosing one sufficiently high fixed s before varying eta closes the error/rank
loop. Public derivative features are proof devices: all physical measurements
use the TRUE sensor at legal actions. Completion noise is private; only the
original policy seed is retained in the simulated transcript.

Read [PROOF.md](PROOF.md) for all quantifiers and boundary handling,
[FORMAL_COVERAGE.md](FORMAL_COVERAGE.md) for exactly what Lean checks,
[COMMANDS.md](COMMANDS.md) for the actual reproduction entry, and
[REGRESSIONS.md](REGRESSIONS.md) for finite checks and a counterexample to
forgetting the long physical transcript. Main operational/analytic assembly
is written and independently checked, not claimed fully formalized.

The main stage has 25 new checked declarations. The boundary extension adds
eight; the separate Chebyshev entry adds thirteen. Across both entries there are
46 new declarations and 20 inherited declarations;
accepted log and version/axiom evidence accompany this folder. Tests preserve
the whole Gaussian distribution. No paper or changes to main/older research
branches are part of this work.

A separate [boundary result](BOUNDARIES.md) replaces the localized amplitude by
h^(s+1). For every fixed s it gives a fixed C^s sensor and the SAME uniform source
with two adaptive calls versus Omega(1/eta) preselected calls, now at a polynomial
noise floor. Thus arbitrary fixed finite smoothness cannot replace all-order
smoothness in the every-rho statement. The proof and its Lean boundary are
explicit. An unbounded-loss example isolates why TV alone is insufficient.

The next bold conjecture is **not established here**: a fixed C-infinity sensor
and polynomial noise might still admit a superpolylogarithmic, subpolynomial
advantage. [NEXT_TASK.md](NEXT_TASK.md) specifies a fixed nonuniform width prior,
a concrete flat amplitude, and a stop condition; it does not claim the same
result for the previous uniform prior.

Publication receipts and stage links: [PUBLICATION.md](PUBLICATION.md).

The subsequent [Chebyshev appendix](CHEBYSHEV.md) strengthens the result on the
full interval/cube: actual root-node readings need only ONE conditional Gaussian
comparison, TV <= sqrt(K)e_d/(2nu), with 2dK physical calls in one dimension and
2^p d^p K on a p-dimensional cube. The actual DCT root identities, energy bound
and tensorization are kernel checked. Infinite Fourier/analytic connections
remain written. Uniform analytic strips give a written polylogarithmic upper.
The exact universal-pool proposal is explicitly deferred, not reported as proved.
