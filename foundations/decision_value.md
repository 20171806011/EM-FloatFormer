# Unified Decision-Value Functional & Three Variational Engines

Rather than asserting that a single inequality (such as Donsker-Varadhan tilting) derives all five laws, EM-FloatFormer organizes its quantitative bounds around the decision-theoretic pipeline:

$$\text{Statistical Experiment }\mathfrak{E} \;\longrightarrow\; \text{Admissible Information }(S, H^\pi) \;\longrightarrow\; \text{Feasible Decisions }A_{\theta,q}(D) \;\longrightarrow\; \text{Optimal Risk }\mathfrak{R}_{\mathcal{I}}.$$

Three complementary mathematical engines power the five laws:

1. **Engine A — Blackwell Information Order (Laws I, II, IV):** Any target-independent stochastic degradation of observations cannot improve optimal Bayes risk; quotients preserve decision sufficiency only when fibers respect target invariance.
2. **Engine B — Variational Uncertainty & Conditional-TC Conservation (Laws III, IV):** Exact conditional-TC peeling conservation ($\mathrm{TC}(Z\mid S) = \mathbb{E}[\sum_{t<L}\mathcal{J}(S,H_t)] + \mathbb{E}[\mathcal{C}(S,H_L)]$) and Donsker-Varadhan / Pinsker variational bounds in **nats** govern rare-event stability and information-to-geometry drift.
3. **Engine C — Simultaneous Decision Compatibility & Fixed-Point Closure (Laws II, V, Theorem XT-1):** Terminal robustness requires non-empty intersection $\bigcap_{x \in B_{m,h,q}} A_{x,q}(D) \neq \varnothing$ in finite problems and self-consistent projection-normal Brouwer fixed points $u_\varepsilon = \Psi_\varepsilon(u_\varepsilon)$ in continuous Taylor-envelope intervention problems.
