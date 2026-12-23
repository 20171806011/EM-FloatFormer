Frozen before replay. An independent evaluator will generate explicit weighted
hazard tapes and optimize the action tree by partitions, rather than evaluate
the scalar recurrence alone. Test all T≤5 and B,S=0..T at p=1/4 and 2/3 against
the recurrence and both endpoint formulas; every case must satisfy coverage
bound. T=2,B=S=1,p=1/4: 15/16 adaptive vs 3/4 fixed-category. T=5,B=1,p=1/4:
79/128 at full monitoring, 81/256 blind. A last-tick restore alone succeeds on
every tape when previous deadlines are not scored. No random draws or device.

Replay correction: the handwritten 79/128 above is an arithmetic slip, retained
here as such. The stated binomial prediction is (3/4)^5+5(1/4)(3/4)^4=81/128,
which both machine evaluators returned. The exact two-tick prediction passed.
Additional latched control expectation: at horizon five with B=1, success
3/4 (not the fresh 81/128), but no budget B<5 reaches the stricter target .9.
