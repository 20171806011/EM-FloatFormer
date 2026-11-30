"""Universal Mathematical & Formal-Certified Toolkit for EM-FloatFormer.

Distills harmonic-analytic, operator-theoretic, incidence-geometric, and
topological/circuit separation methods into four reusable, machine-audited engines:

1. `quadratic_flux`: Transported quadratic-flux dissipation & exact zero-truncation
   counterfactual trajectory attribution for arbitrary non-commutative recursions.
2. `harmonic_sieve`: Diophantine coset blindness & cross-window harmonic bridge sieve
   for M-fold symmetric constellations + interval-certified Legendre rate-distortion.
3. `incidence_converse`: Maximal-measure Hölder culling, rational-certified two-point
   Bayes shift kernels, and curve-incidence converse bounds for adaptive sensing.
4. `architecture_gate`: Pre-GPU 4-axis representation & complexity gate (fiber collision,
   Borsuk-Ulam width, ReLU alternation depth-width, and calibration sample laws).
"""

from .quadratic_flux import (
    build_gated_householder,
    compute_transported_flux,
    certify_window_exponential_stability,
    exact_counterfactual_attribution,
    optimize_quantized_injection_site,
)
from .harmonic_sieve import (
    RationalIntervalCert,
    analyze_coset_blindness,
    certify_u1_routing_constants,
    solve_legendre_rate_distortion,
)
from .incidence_converse import (
    certify_gaussian_bayes_kernel,
    optimal_holder_culling_budget,
    compute_adaptive_sensing_phase_diagram,
    count_band_curve_incidences,
)
from .architecture_gate import (
    audit_task_architecture,
    build_noncommutative_parity_operators,
)

__all__ = [
    "RationalIntervalCert",
    "build_gated_householder",
    "compute_transported_flux",
    "certify_window_exponential_stability",
    "exact_counterfactual_attribution",
    "optimize_quantized_injection_site",
    "analyze_coset_blindness",
    "certify_u1_routing_constants",
    "solve_legendre_rate_distortion",
    "certify_gaussian_bayes_kernel",
    "optimal_holder_culling_budget",
    "compute_adaptive_sensing_phase_diagram",
    "count_band_curve_incidences",
    "audit_task_architecture",
    "build_noncommutative_parity_operators",
]
