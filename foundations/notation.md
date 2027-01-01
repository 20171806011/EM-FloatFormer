# Canonical Notation & Units Table

| Symbol | Meaning | Units / Domain |
| :---: | :--- | :--- |
| $\mathfrak{E}$ | Core 6-tuple statistical experiment $(\Theta, \mathcal{X}, \{P_\theta\}, \mathcal{Q}, \mathcal{A}, L)$ | — |
| $\Pi_G,\; \Pi_{C_M}$ | Compact-group Haar projector ($U(1)$) and $M$-point cyclic subgroup average | Operator on $L^\infty$ |
| $\varepsilon_{\mathrm{Haar}}(M)$ | Sharp $U(1) \to C_M$ discretization error $\frac{\pi^2}{8M^2} L_\theta$ | Euclidean / $L^\infty$ |
| $b$ | Finite archive memory budget $\log_2 |\mathcal{S}|$ | **bits** (convert via $b \ln 2$ to **nats**) |
| $\mathrm{TC}(Z \mid S)$ | Conditional total correlation $\sum_i H(Z_i \mid S) - H(Z \mid S)$ | **nats** |
| $K^*(\varepsilon, \tau)$ | Minimum expected adaptive re-reads at compression slack $\varepsilon$ and target error $\tau$ | Expected queries |
| $T_{\mathcal{K}}$ | Translated polyhedral safety cone in whitened residual coordinates | $\mathbb{R}^{m_{\mathrm{obj}}+m_{\mathrm{prot}}}$ |
| $\mathcal{K}^1$ | Unit supporting-normal polar cone $\mathbb{R}^{m_{\mathrm{obj}}} \times \mathbb{R}_+^{m_{\mathrm{prot}}} \cap \mathbb{S}^{m-1}$ | Unit sphere |
| $\eta_{\mathrm{jac}},\, \eta_{\mathrm{eff}}$ | First-order Jacobian/model uncertainty modulus (coupled in Theorem XT-1) | Operator norm |
| $L_{\mathrm{lip}}$ | Second-order Jacobian Lipschitz constant ($\|DF(u)-DF(v)\|_{\mathrm{op}} \le L_{\mathrm{lip}}\|u-v\|_2$) | Curvature |
| $\Phi_R(s)$ | Radial trust-ball conjugate $\max_{0 \le r \le R} (s r - \frac{L_{\mathrm{lip}}}{2} r^2)$ | $\mathbb{R}_+$ |
| $\beta$ | Exact supporting-normal minimax value $v_{*,\mathrm{low}}^{\mathcal{K}} = v_{*,\mathrm{rand}}^{\mathcal{K}} = v_{*,\mathrm{det}}^{\mathcal{K}}$ | $\mathbb{R}_+$ |
| $\rho_{\mathrm{CRI}}$ | Off-support cone-restricted irrepresentable ratio ($\rho_{\mathrm{CRI}} < 1 \implies$ strict exclusion) | $\mathbb{R}_+$ |
