# Sparsely informative preseal tags can beat uniformly weak ones

Use the actual R270 scalar V(p) with recall-error weight μ=1 and entropy-erase weight λ, and R272 information-capped tag. f(z)=V(z/2), prior z0=1/2, g(z)=f(z0)+f'(z0)(z−z0)−f(z), k(z)=1−h2(z). The objective benefit is E g(Z) with cost E k(Z). For tags whose every posterior tends to prior, benefit per information is bounded asymptotically by J_weak=lim_{z→z0}g(z)/k(z). A two-label design gives fixed off-prior posterior z=3/4 with vanishing probability and compensates its mean with an almost-prior label. Its rate tends to J_sparse=g(3/4)/k(3/4). These use the same mutual-information currency; physical bearer/header/reception cost remains separate. We prove J_sparse>J_weak for all sufficiently large finite λ; no claimed optimal witness posterior or onset constant.

Set a=sqrt(ln(2)/2), d the low inverse h2, and t=sqrt(u) the square root of the first column's residual entropy. At p in a compact interior below 1/2,
  V(p)=λp+min_t [λ(1−2p)t²+p d(t²)+(1−p)d(1−t²)].
Entropy expansions give d(1−t²)=1/2−a t+O(t³), d(t²)=o(t²), and their t derivatives to corresponding orders, by differentiating the inverse binary entropy. The minimizer shrinks as O(1/λ): the λ quadratic must be paid against at most a constant times t improvement in the other term. It is interior for these p and obeys t*=a(1−p)/(2λ(1−2p))+o(1/λ). Hence
  V(p)=λp+(1−p)/2−a²(1−p)²/[4λ(1−2p)]+o(1/λ).
For a derivative-controlled expansion, use the envelope function C(t,p) inside the minimization. At t*, C_tt=2λ(1−2p)+o(1), C_tp=−4λt*+a+o(1)→−a/(1−2p), and V_pp=−C_tp²/C_tt since C_pp=0. V_p=λ+C_p similarly supplies the derivative of the displayed expansion to o(1/λ). All steps stay away from endpoint p=1/2.

After removal of the affine part the scaled curvature comes from A(z)=(1−z/2)^2/(1−z), with positive tangent surplus of A because V subtracts it. At z0, A''=4 and the tangent surplus is 2(z−z0)^2+o((z−z0)^2). At z=3/4 that surplus is exactly 1/4. Also k(z)~2(z−z0)^2/ln 2. Consequently as λ→∞, (4λ/a²)J_weak→ln 2, whereas (4λ/a²)J_sparse→1/[4(1−h2(3/4))]>1 because h2(3/4)>3/4. This is a strict asymptotic witness for every sufficiently large λ, not a numerical grid claim. Compare ratios only at genuinely small common information cost; nothing establishes a free sparse-label transmission. No actual spend or model/physical experiment.

Run python3 audit.py | cmp - audit.json.
