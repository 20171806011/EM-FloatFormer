# R43 finite replay
- Sweep L=1..5, every positive shift through no-overlap, and all independent r1,r2 including zero; recover every valid early and late erasure mask for two test payloads.
- The later stage must only have the earlier retained overlap rows and actual fresh inputs, not an arbitrary reread of old S or E. The known generating payload may be used for independent expected verification and visible-side values.
- L=4, shift=2, mutually exclusive branch profiles (2,0) and (0,2) each cost 2 if known, but both before disclosure require exact width 4; other counterexamples identify the inadequacy of naive per-deadline sum and unnecessary separate parity archives.
- Small matrix instances validate algebra; the general finite-field existence bound is proved independently, not inferred from matrix sampling.
