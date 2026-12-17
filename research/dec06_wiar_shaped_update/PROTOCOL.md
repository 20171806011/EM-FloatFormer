# Lock: frequency-shaped correction with one anchor

Use prior development groups B/D/E/F to estimate all coefficients. New
evaluation archives A and C are grouped and reported separately. Header
screening only before design lock. Use common activity IDs 12–16, complete
decodable one-TX trials, frame references 32,64,... and lags 1/4/16. Report
format exclusions; do not infer performance on those discarded trials. Use
same frequency groups, anchor and panels as prior work. Use sealed
non-anchor magnitudes as evaluation target only. Normalize amplitudes by
old non-anchor RMS; exclude zero scale or zero old anchor for all arms.
Score rounded normalized amplitude MSE, individual grades, and sorted grade
multisets. Primary contrast: shaped real-anchor vs its equally trained
no-read forecast. Secondary controls: same scalar as the earlier replay,
raw retention, shaped with within-activity different-trial anchor innovation,
and one learned common-gain correction direction. Use fixed ridge 0.01 for
all fits, no holdout tuning. All arms use the same samples and targets.
Separate an improved predictor from evidence adoption; do not claim
practical energy savings, new radio capture, or hardware independence.
