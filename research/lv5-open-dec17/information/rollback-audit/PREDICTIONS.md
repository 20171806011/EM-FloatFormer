# R35 fixture checks
- Fix every outside bit, enumerate all affected vectors and all late missing-vector guesses for B=0,…,7 and each pair of alarm/change ticks 1,…,5, h=2.
- The actual ring state sees exactly 2^min(B,hD) different labels on each interval; the true joint guess probability is 2^(-max(0,hD−B)).
- Only certified affected positions migrate. Future bad records are added to the permanent store; an old missing position remains unknown.
- Independent variable alarm with τ=2 and A=2/4/5 weights 1/4,1/4,1/2 gives exact total success 19/64 with B=3.
- A shared phase among 5 slots and 2 retained positions achieves marginal error 3/10 but whole-vector success 1/8. This is an accounting and semantics replay, not a physical experiment.
