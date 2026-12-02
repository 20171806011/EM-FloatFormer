# How Much Memory Does a Continuum of Queries Require?

*Sparse menus, uniform grids, and a single noisy measurement*

EM-FloatFormer Project · Research preprint · 2 December 2026

[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

编码器先观察三个连续变量并留下有限位消息。查询稍后揭晓，解码器据此选择一次带高斯噪声的测量。每道允许的查询都须达到均方根误差 $r$。这篇论文求出仿射目标从两个端点过渡到整个区间时，等距题库如何增加所需的记忆。

On the affine target, take a uniform grid of $P+1$ queries and hold the ratio of measurement noise to target root mean squared error fixed at $\kappa>2.289981080$. The least possible number of messages is

$$
N_{Q_P}(r,\kappa r)=\Theta_\kappa\bigl(\min\{P/r,r^{-2}\}\bigr).
$$

The constants hold for every integer $P\ge1$. In bits, the price above the two-endpoint problem is $\log_2\min\{P,1/r\}+O_\kappa(1)$. Section 5 proves that perturbing the grid by order $r$ preserves the result and constructs equally large menus with different leading costs. Figure 1 shows the exact affine coefficient and the remaining gap for the curved target. The quoted noise ratio is sufficient. The optimal transition has not been identified.

## Origin of the results

The endpoint and interval arguments appear in earlier project notes. The paper derives a transfer inequality from any finite query set to the interval, proves a common-denominator upper bound on the fixed-noise-ratio ray, and combines them to obtain the matching grid law. It also gives a short calculation that establishes the interval separation with a weaker noise threshold using only elementary bounds. The prior grid study treated a different noise scale. [Endpoint estimate](https://github.com/20171806011/EM-FloatFormer/blob/a5de4085c5e3e9613225421c58bed5d60c198231/research/m2_m3_exact_frontier/NO_LOG_PROOF.md) · [Interval proof and sparse menus](https://github.com/20171806011/EM-FloatFormer/blob/a5de4085c5e3e9613225421c58bed5d60c198231/research/m2_stein_closure/THEORY.md) · [Earlier grid construction](https://github.com/20171806011/EM-FloatFormer/blob/a5de4085c5e3e9613225421c58bed5d60c198231/research/m2_m3_sharp_closure/M3_SHARP.md)

## Build and check

From this directory, use Python 3 with its standard library for both checks. Build the PDF with TeX Live and latexmk.

```sh
python -B verify_grid.py
python -B verify_converse.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

[verify_grid.py](verify_grid.py) checks 1,650 exact nearest-lattice cases including negative representatives and ties. For $\kappa=3$ it evaluates the uniform conditional risk upper bound $0.413766289630\,r^2$ for radix 602 and independently bounds it above by $0.53\,r^2$ using rational arithmetic. Both values bound the risk for every allowed query and source state.

[verify_converse.py](verify_converse.py) replays the rational quadrature and pooling computation in Appendix A. It uses 1,536 radial layers, pools the first 495 and checks a strictly positive margin below the printed threshold. The universal bounds on all measurable protocols follow from the paper's proofs. [Original certificate](https://github.com/20171806011/EM-FloatFormer/blob/a5de4085c5e3e9613225421c58bed5d60c198231/research/m2_stein_closure/verify.py)
