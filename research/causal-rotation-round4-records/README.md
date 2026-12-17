# Strict record separation for the rotation experiment

This supplements the [multi-frame and spacer proof, section 2](https://github.com/20171806011/EM-FloatFormer/blob/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower/README.md) under the [frozen model](https://github.com/20171806011/EM-FloatFormer/blob/54e2b53b37527dc525ca8c99aa3e7f2dfc479555/research/causal-rotation-round4/MODEL.md). It is independent of any finite controller enumeration.

Let $e_j=|j\beta-\operatorname{round}(j\beta)|$. For integers $0<d<q$ with $e_q<e_d$, set $T=2q$. Then

$$
 e_d>1/T,\qquad |\sin(d\beta\pi)|>2\sqrt{2}/T.
$$

Indeed, writing $p_j=\operatorname{round}(j\beta)$, the integer $d p_q-q p_d$ cannot vanish because $d e_q<q e_d$. Its absolute value is at least one and at most $q e_d+d e_q<2q e_d$. The sine bound uses the chord from $0$ to $\pi/4$, plus strict monotonicity up to $\pi/2$; one cannot simply apply that chord to $e_d$ when $e_d>1/4$. Evaluate it at $1/T$ instead.

For arbitrary angles $a,b$ with $a-b=\pm d\beta\pi$ and $\sigma^2=1/T$, the result in the units of the squared chord test is

$$
 8\sigma^4 < (\cos a-\cos b)^2+(\sin a-\sin b)^2.
$$

[Records.lean](Records.lean) checks all five declarations, including reduction to rounded residues and this last strict inequality. The statements require only a **single** record comparison for the gap being tested. They do not prove unboundedness of record denominators, select dates, or identify a plant transition with a rotation. That application remains a separate argument.

## Replay

Use Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies on an absolute `LEAN_PATH`. The main import is `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`; the tactic modules are listed in the source. From this directory run `bash replay.sh`. It verifies the checksums, compiles with trust level zero and warnings as errors, compares [AXIOMS.txt](AXIOMS.txt) byte for byte, and independently runs `leanchecker Records`. Both Lean checks exited zero, with only `propext`, `Classical.choice`, and `Quot.sound` in the printed dependencies.
