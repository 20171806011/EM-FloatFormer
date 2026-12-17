# Change-forecast pilot

Locked after F member/header screening and before F outcome scoring. Use the D
and E archives from the prior pilot for training (development only). Test once
on F, with the same activities 12–16 (10 trials each on F). Match the prior
panel, anchor, thresholds, reference stride and three frame-index lags. Require
four preceding indices, hence use 32,64,... as references rather than including
0. Keep all targets in a trial in the same split. Ignore only old zero anchors.
Do not read any new values for the forecast.

Compare three predictors: a constant-by-lag training change rate, the empirical
gain distribution by lag using both grade boundaries, and the same distribution
stratified by quartiles of the past-four maximum absolute relative anchor
variation measured against the present anchor. Quartile edges come only from
D/E. Use constant-by-lag Brier as the predeclared reference, and report scores
separately by lag. Include a no-history comparison for the history predictor.
A stable declaration has p(change) <= 0.10 or <= 0.25; also report descriptive
10/25/50% risk-coverage points using fixed row order to break ties. Count actual
help and harm within declared stable groups; do not call this a rollback or
measurement-skipping utility experiment. Calibration by probability decile is
descriptive. Test labels use the original floating-point quantizer; compare
analytic floating boundaries against it and use monotonic binary searches on
training gains with the same quantizer for the primary prediction.
