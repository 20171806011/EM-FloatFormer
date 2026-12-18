# R303 frozen fixture predictions
- A: two target bits and one independent pilot. With one sealed bit the silent-flip minimax without a usable pilot is 1/4, and with a perfect matched pilot is 0; with no seal it is 1/2 even with a pilot. For an independently wrong-root pilot the one-bit value returns to 1/4. With a matched pilot flip rate 1/8, storing its truth gives 1/8; independently enumerate all Boolean codecs to measure (not assume) the exact optimum. A fixed destructive certification that burns both target coordinates leaves 1/4.
- B: one bit per bank, one sealed bit, task is the randomly destroyed bank; hard three-call schedule (unlock, diagnostic, one-shot helper). Joint XOR and routed diagnosis gives error 0; fixed diagnostic plus optimal routing cannot attain 0; target-only has error 1/4. Determine exact fixed-diagnostic versus XOR scores by exhaustive enumeration, not by assuming the converse bound is tight.
- C: in the m=3 support game, worst risk at W=0,1,2 with an arbitrary biased seed is 1/2,1/2,1/3; with at most two independent fair coin bits and W=2 the exact worst risk is 3/8. At m=2 a single retained fair coin suffices.
- B2: for m=3,5,7, fixed diagnostic exponent m/(m+1), adaptive
  exponent 1; the unique common adaptive trace has probabilities
  1/2 versus 2^(-m). Replay all fixed masks, as well as the full
  adaptive leaf intersection, independently of the entropy argument.
