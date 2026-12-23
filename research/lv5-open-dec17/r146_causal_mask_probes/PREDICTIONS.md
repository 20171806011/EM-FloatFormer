Pre-replay: binary depth h, mask one nonroot root-to-leaf path. Adaptive
K probes exact payload width K+2^(h−K+1)−2 (K≤h); static laminar K probes
yield ≤K+1 leaves/classes, exact dyadic budget K=2^d−1 gives the adaptive
width evaluated at d. h=4,K=4 adaptive 4 vs static 8; h=3,K=2 adaptive 4,
static at least 6, cutting calculation predicts 7. Full min width h needs
h adaptive or 2^h−1 static probes. Exhaust small static schedules, independently
run cut DP and adaptive transcript DP; no physical or externally sourced data.

Derived after the preregistered fixtures: the full static frontier (not just
dyadic points) is A(h,floor(log₂(K+1))) capped at h. The independent
absolute-union cut DP is now checked at every K for h≤6, not used as the
proof. The originally predicted h=3 and h=4 branch values are unchanged.
