# Frozen scope: average window

Exploratory algebra and the k=4 mass histogram were examined before this
freeze. This is NOT a blind experiment or independent timestamp.
Use the existing fixed-eight operators f and g with n=3k, k=5m+4.
One report per tick, no advance notice of which tick is scored, a common
deterministic causal controller with public time, free combinational logic
and at most one persistent-bit flip per letter. Conditional on a fixed
past, emit 4k actual letters. Average the errors in all 4k forecasts just
before those letters. The lower bound will count only the last 3k of
those forecasts. Absolute errors refer to conditional probabilities;
Brier refers to expected excess over that same full-history oracle.

Keep two sources separate.
1. Original p=1/8 or 3/8: at k=4 from zero, predict a strict finite gap
   via the actual probabilities of 4096 old words, a one-write ball of
   794 or fewer, and pairwise common mass through first disagreement.
   Check heaviest-794 tail 361/1024 and 3/4 overlap certificate.
   No infinite-family claim for this tilt.
2. Same two operators, new common probabilities 1/8 +/- 1/32:
   predict that 10b<=31k forces over 1/640 mean threshold mistakes,
   thus over 1/20480 mean absolute probability error and over
   1/655360 mean excess binary Brier. Y has an exact 3k-wire solution.
   Check 96-based one-step weights, second moment 1176, weighted packing
   with 256 per correct bit, Cauchy and integer mean inequality. A
   continuation is side information for the lower bound only, not an
   oracle for the real controller. No independence of old letters or
   forced rare suffix. Work through a core proof in Lean and give
   independent finite Python checks; separate coverage explicitly.

Check boundary warnings: an average oracle risk is not worst-history
loss; abstract equal-cost under uniform loss does not imply equal-cost
under an average criterion; changing tilt is not solving the large-k
question for the old source. Do not run an RF model.
