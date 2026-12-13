# Frozen test contract: a side pilot, not a third time slot

Status: analytical predictions fixed after exploratory algebra, **before** the Lean and exact CPU checks. Not a claim of preregistration before discovery.

* One experiment. Nature picks the *pair* $(h,c)\in\{-1,1\}^2$ adversarially before fresh draws. No prior in the objective. The old history is the single sign $h$. The unobserved hardware setting $c$ is fixed for the episode. No past or future episodes, feedback or free state.
* Old writer mode **H** sees only $h$. Mode **HC** sees $h$ and an authenticated perfect calibration symbol $c$ at encoding time only. The writer may ignore it. Both write exactly one of $M$ physical labels. No calibrated program table per parameter. A separate literal calibration register is not free.
* After erasure, nature draws independent fair signs $T,V$. First compulsory scout returns $z$ with $P(z\mid T)=(1+zT/2)/2$. The optional single side pilot is sampled **in the first packet**, not a new interactive stage. It gives $b$ with $P(b\mid c)=(1+\gamma bc)/2$, $0\le\gamma<1$, independently conditional on the state. Mode and pilot availability are independent resources. With pilot omitted drop $b$; all claimed values then use $\gamma=0$ and witnesses not requiring any random bit.
* A fixed deterministic table writes $j=J(m,z,b)$ among $K$ labels and erases everything else. This is the only input to select action $a_j\in\{-1,1\}$. Second receipt $y$ has $P(y\mid V,T,c,a_j)=[1+yV(1/2+c a_j T/4)]/2$. Its noise is independent given the latent variables and action. Then write $l=D(j,y)$ among $L$ labels; erase $j,y$ and action. No fresh private coins, shared coins, clock, address or analog state across the cuts. Labels and tables are fixed, not bit lengths or storage prices of the table.
* Only then an independent question asks $hT$ with probability $1/5$ or $V$ with probability $4/5$. Output the corresponding entry of $(u_l,v_l)\in[-1,1]^2$; loss $|\text{answer}-\text{sign}|/2$. The action chosen and measurements do not depend on which question will arrive.
* Maximize the worst of the four conditional gains $W=6-20R$ where $R$ is expected loss. Known reference **I** sees $(h,c)$ and all legal receipts at no memory cost. Blind reference **B** sees complete old history $h$ and all legal receipts, never $c$ except through pilot/receipts; its policy must be common across $c$ and optimized for worst-case loss. Same timing, pilot and physical actions. Neither knows $T,V$ or the question early. Predicted equal-state gains $2$ and $1+\gamma$ respectively. The latter is equally ignorant in H mode, not information-matched in HC mode. Report enhanced-minus-blind risk as a signed benchmark difference, not a nonnegative regret.

## Predicted optimal gain, all finite positive M,K and L≥4

Set $A=\max(1,1/2+\gamma)$ and $B=\max(1,3\gamma/(1+\gamma))$; letters here denote values, not oracle names.

| mode | M | K=1 | K=2 | K=3, L=4 | K=3, L≥5 | K≥4 |
|---|---:|---:|---:|---:|---:|---:|
| H or HC | 1 | 0 | γ | γ | γ | γ |
| H | ≥2 | 0 | 1 | A | A | 1+γ |
| HC | 2 | 0 | 1 | A | A | 1+γ |
| HC | 3 | 0 | 1 | A | B | 1+γ |
| HC | ≥4 | 0 | 1 | 3/2 | 3/2 | 2 |

Check $0\le\gamma<1$ including $0,1/2,3/4$; the noiseless endpoint $1$ is not part of the model. Strict interior premium $B-A=(1-\gamma)(\gamma-1/2)/(1+\gamma)$ for $1/2<\gamma<1$. Check all nesting relations (writer mode, pilot, label budgets), raw probabilities, no-pilot deterministic realization, two reference policies, static second action control, small restricted channel witnesses. Disclose failed simplifications and boundaries. No real hardware, continuous-source theorem, or novelty claim.
