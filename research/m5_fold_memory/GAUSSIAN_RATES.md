# Gaussian risk for the two M5 experiments

Take independent standard normals for the two noise samples and multiply each by \(\sigma>0\). Use a fixed, finite, full-support law for the sheets/centers and questions, independent of the continuous coordinate and noises. The estimates below also apply to the maximum conditional risk over questions. For clarity the crease calculation uses a uniform coordinate. The same orders hold if the coordinate density is bounded above on its support and bounded below in a two-sided neighborhood of every required crease. All constants may depend on the fixed instance and prior. A zero-probability sheet or question must be removed before computing a Bayes threshold.

## Integer table

The first reading identifies the sheet, or gives a known sheet tag corrupted by independent Gaussian noise. In the latter case suppose distinct tag values are at least \(b>0\) apart. Nearest-tag decoding then has error at most \(2\Phi(-b/(2\sigma))\). Given the sheet, \(T\) is uniform on \([0,1]\). The second reading is \(j(e)+T+\sigma Z\), with the table selected by the message and question. Loss is the sheet error indicator plus squared error in \(T\). All coordinate estimates can be projected to \([0,1]\).

Write \(Q(x)=\Phi(-x)\) and let \(\phi\) be the standard normal density. In a two-sheet equal-prior experiment with nearest endpoints distance \(2b'\ge0\), reflect around the gap midpoint and pair latent points at the same distance \(t\) from their near endpoints. Even conditional on \(t\), the optimal boundary is the same midpoint. The conditional error is \(Q((t+b')/\sigma)\). In particular the touching-sheet error is exactly

\[
 I(\sigma)=\int_0^1 Q(t/\sigma)\,dt
 =Q(1/\sigma)+\sigma[\phi(0)-\phi(1/\sigma)].
\]

This follows by differentiating \(xQ(x)-\phi(x)\). Since \(xQ(x)\le\phi(x)\), the error lies between \(\sigma[\phi(0)-\phi(1/\sigma)]\) and \(\sigma\phi(0)\). For a positive guard put \(a=b'/\sigma,\ b=(1+b')/\sigma\). The error is exactly \(\sigma[\phi(a)-aQ(a)-\phi(b)+bQ(b)]\), and is at most \(Q(a)\). For fixed \(b'>0\) it is asymptotic to \(\sigma\phi(a)/a^2\). Indeed \(\phi(a)-aQ(a)=\int_a^\infty (z-a)\phi(z)\,dz=\phi(a)a^{-2}\int_0^\infty v e^{-v-v^2/(2a^2)}\,dv\); the integral tends to one by domination, and the corresponding \(b\)-term is exponentially smaller. For equal starts the conditional observation laws coincide, giving error \(1/2\) even if \(T\) is revealed.

Let \(R_1(\sigma)\) be the Bayes coordinate risk when the sheet is known. Changing variables from the uniform source coordinate to the received coordinate \(y\) has unit Jacobian for each standardized noise \(z\). On \(A\sigma\le y\le1-A\sigma,\ 0\le z\le A\), the two source points \(y\pm\sigma z\) lie in the sheet. At each \(y,z\), their squared errors sum to at least \(2\sigma^2 z^2\). Thus, for \(A>0\),

\[
 (1-2A\sigma)_+\,\sigma^2\int_{-A}^A z^2\phi(z)\,dz
 \le R_1(\sigma)\le \sigma^2.
\]

Let \(\sigma\downarrow0\) and then \(A\uparrow\infty\) to obtain \(R_1/\sigma^2\to1\). In fact \(R_1\le\sigma^2-c\sigma^3\) for all \(0<\sigma\le1\). Clipping the raw reading improves squared error everywhere. On \(T\le\sigma/2,\ -2\le Z\le-1\), the improvement is at least \(3\sigma^2/4\); hence one may use \(c=3\Pr(-2\le Z\le-1)/8>0\).

Let \(p>0\) be the least probability of a sheet-question pair. With exact first tags, the following bounds hold for all \(\sigma>0\).

| Budget | Lower bound | Upper bound |
|---|---|---|
| \(K<K_1\) | \(p\) | \(2\) |
| \(K_1\le K<K_2\) | \(\max(R_1,2p I(\sigma))\) | \(\sigma^2+4 I(\sigma)\) |
| \(K\ge K_2\) | \(R_1\) | \(R_1+4Q(1/(2\sigma))\) |

For the lower bounds, every deterministic subthreshold protocol has a cell with two equal starts or, below \(K_2\), starts at distance at most one. Dropping the other events and replacing both remaining masses by \(p\) gives the displayed pair bounds. Revealing the true sheet gives the coordinate floor in every cell. With a noisy first tag, condition on the first noise realization, which makes the encoder a deterministic map on the true sheets. Giving the noise to the decoder can only improve its risk. The same bounds therefore apply after averaging, even when the offending cell depends on the noise.

For the middle upper bound use a gap-one protocol, choose the nearest interval, and project the observation minus the decoded start to \([0,1]\). A sheet error requires leaving its true interval, whose two exit probabilities sum to \(2I(\sigma)\) after averaging over \(T\). On a correctly classified sample the coordinate error is at most \((\sigma Z)^2\); on a mistake the combined loss is at most 2. With a unit guard a sheet error requires \(|\sigma Z|\ge1/2\); follow the chosen sheet's posterior-mean estimator. Relative to running that estimator with the correct sheet, the increase on an error is at most 2. For noisy first tags add at most \(4Q(b/(2\sigma))\) to these upper bounds. Conditioning first on the true sheet and \(T\) justifies bounding the loss on tag errors separately.

Thus the three orders are \(1,\sigma,\sigma^2\). The exponentially small correction for guarded sheets is relative to the **known-sheet Bayes risk**. The proposed identity \(R^*=\sigma^2+O(e^{-c'/\sigma^2})\) fails already for a single uniform sheet by the clipping inequality.

## Tagged quadratic fold

Use the first read in the original M5 source, \(Y_0=c_i+u^2+\sigma Z_0\), with \(c_i=4i\), \(u\) uniform on \([-1,1]\), and target \(c_i+u\). The follow-up mean is \(c_i+u\) or \(c_i+u^3\), as prescribed by the message, menu and center. For \(0<\sigma\le1/4\), the optimal average risk is \(\Theta(\sigma)\) below the cover number \(\tau\) and \(\Theta(\sigma^2)\) at or above it. Thus the Bayes exponent below cover is 1. The bounded-noise worst-case exponent in the original experiment is \(2/3\).

**Uncovered lower bound.** Fix the action tables of an arbitrary encoder. At some center every message has a bad question. Reveal \(u\)'s radius \(r\) and the first noise. Both signs give the same message, including when the encoder uses the complete noisy amplitude. Sum the risks over the questions and keep one cubic question. For \(d=\sigma^{1/3}\) and \(0\le r\le d\), the two standardized follow-up means are \(\pm r^3/\sigma\). Their density overlap is \(2Q(r^3/\sigma)\ge2Q(1)\). For each observation their paired squared errors have average at least \(r^2\). Integrating gives at least \(2Q(1)d^3/3\) for the sum, integrated over the unit-uniform radius. Multiplication by the least center-question mass gives the joint Bayes lower bound. The same argument works with a common positive lower bound on the two prior densities.

**A decoder attaining the slow order.** The follow-up identifies the nearest center except with probability at most \(2Q(1/\sigma)\). Conditional on the correct center the chosen action and question specify the inverse. Use a projected identity on a linear read and the projected signed cube root on a cubic read. To give a direct uniform bound for the latter, write \(v=\sqrt[3]{u^3+e}\), \(D=|e|^{1/3}\). The inequality \(|v-u|^3\le4|e|\) holds everywhere. For \(|u|>D\), factor \(v^3-u^3\) and use \(v^2+uv+u^2\ge3u^2/4\), giving \(|v-u|\le4|e|/(3u^2)\). Integrating the first squared bound over \(|u|\le D\) and the second over \(|u|>D\) gives \(C|e|\) under the uniform prior, also for \(D\ge1\). Choosing one fixed follow-up action per question suffices, so action selection cannot bias this upper bound. Now average over \(e=\sigma Z_1\). All estimates lie in the bounded union of center intervals, so the contribution of a center error is exponentially small.

**Covered upper bound.** Choose the nearest first-read interval \([c_i,c_i+1]\) and send its covering action table. First-center errors have probability at most \(2Q(3/(2\sigma))\). When this choice is correct the follow-up is linear and the estimator \(Y_1\), projected to the convex hull of the state space, has squared error at most \(\sigma^2Z_1^2\). A wrong first choice costs at most the squared diameter. This yields \(\sigma^2+O(e^{-c/\sigma^2})\) as an upper bound.

**Universal lower bound.** At any center pair positive states \(u\) and \(v=u+\sigma\), with \(1/4\le u\le1/2\). Their first mean separation is at most \(2\sigma\), and at a fixed first observation their chosen action is the same. The second means differ by at most \(3\sigma\) for either action. In standardized coordinates, the two first densities have overlap at least \(2Q(1)\). At each first observation the two second densities have overlap at least \(2Q(3/2)\). For nonnegative densities, \(\min(ab,cd)\ge\min(a,c)\min(b,d)\). The joint overlap is consequently at least \(4Q(1)Q(3/2)\), even with adaptive action selection and a decoder given the raw first observation. The sum of the two squared errors at each common observation is at least \(\sigma^2/2\). Integrate in \(u\). Each original state is counted at most twice, and the integration interval has fixed length \(1/4\). This gives a fixed positive multiple of \(\sigma^2\) under the uniform prior. With a lower bound on the density only near zero, choose a fixed positive subinterval inside that neighborhood and take \(\sigma\) small enough.

**Effect of removing the first center tag.** For the first read \(u^2+\sigma Z_0\) written in the mission, the claimed upper phase can fail. Take two equally likely centers, one question and two actions. At center \(i\) only action \(i\) is linear, so the combinatorial cover is 2. Even after revealing \(r=|u|\) and \(Z_0\), the first message and selected action are independent of the center. The bad-action probability is exactly \(1/2\) at every \(r\), for every message budget. Grant the center to the decoder, apply the preceding sign test and integrate over \(r\le d\). The risk is at least \(Q(1)\sigma/3\), even above \(\tau\). Likewise, a continuous prior can vanish on a whole neighborhood of the crease. If its support stays away from zero, the cubic inverse has bounded slope there, and a slow-order lower bound no longer follows. These are model distinctions that affect the threshold itself.
