### G9. The raw-ADC threshold survives the fractional-delay transition

We now quantize **before** undoing the carrier, gain or fractional mixing of G8. There are still no calibrated pilots. The length limit is still first. Two complications are that a finite ADC cannot exploit diverging amplitudes and that the matched samples within a large physical packet are no longer independent. Counting each whole large packet as one independent sample in a concentration estimate would change the claimed power.

Use the deterministic G8 layout with payload packets in order of nondecreasing length (including the filler pairs). Use the G2s cutoff on the registered source and all raw side ticks. The side alphabet returned by one probe is a single complex cell label. The source-only encoder sees only its own labels. Keep the absolute analog target and minimax quantifiers of G8.

**Theorem G9.** The minimax full endpoint has expansion (9). In the regime of G8, for every fixed $\eta\in(0,1)$:

* If $C_Q\Delta^2\le(1-\eta)h_*$, the two-sided order **(13s)** holds for sufficiently small $h_*$. This includes G8's single-size comparison and is uniform in that size after the length limit.
* If $C_Q\Delta^2\ge(1+\eta)h_*$ as $\Delta,h_*\to0$, even unlimited reading cannot meet the two caps.
* These statements hold as well for the fixed delay $1/4$, and with the aperture term removed at fixed zero delay or with the flat payload control. The leading ADC coefficient does not detect the power change.

No exact formula at a fixed mesh or uniformity as $\eta\downarrow0$ is claimed. For the converses, every cell probe can be simulated from one analog probe. Use G7–G8 and restrict to unit gain, giving the offsets to the decoder; even at the fixed mixed shift Q5 applies. The minimum of the two excess tolerances is necessary at full read since that reader can simulate the local tree. We prove the matching assertions for $\Delta>0$.

#### Two visible eigenmodes from ordinary reserved data

Fix integers $m,L,H$ with $2\le L\le H$, to be chosen below. They are the inner code size and the two packet cutoffs. Divide the $q$ groups of four into $Q=\lfloor q/D\rfloor$ consecutive blocks of
$$
D=\max(4,m+2L)
$$
groups. Omit the incomplete terminal block, including any payload packet crossing its edge (at most $H$ additional rows among the packets we retain). With all parameters fixed this has vanishing cost. Apply (13e) on the $Q$ whole blocks, reserving **only the short lane** of each reserved block. The $o(q)$ short-lane reference positions are deterministic, independent of the source, and zero decisions are used on those positions. Store **all their source-cell labels** in the archive. This costs $o(q)$ nats because the alphabet is fixed in the length limit. Nothing inside a cell is reported. No search for extreme inputs is needed.

In a reserved pair at group $i$ write $X_0,X_1$ for its ordinary independent hidden symbols and $A_0',A_1'$ for their individual complex cell centroids. Let $\Pi$ denote unit-disk projection. For $h=\pm1$ use
$$
X_h^{\mathrm{mode}}=(X_0+hX_1)/2,\qquad
B_h=(\Pi(A_0')+h\Pi(A_1'))/2,\qquad
\zeta=\tfrac12 E[\overline{\Pi(A_0')}A_0'] .
$$
Then $|B_h|\le1$ and $E[\bar B_h X_k^{\mathrm{mode}}]=\zeta 1_{\{h=k\}}$ for $h,k\in\{1,-1\}$ by conditioning on the labels and independence and symmetry of the two entries. The scalar $\zeta$ is known from the source distribution and grid. It is bounded below for small meshes by $L^2$ convergence of the centroids, the 1-Lipschitz projection and positivity of its analog limit.

At each of the two physical ticks $a=0,1$ form the observable
$$
V_{i,a,h}=h^a\bar B_h M_\Delta(C_{4i+a})/\zeta,\qquad
E V_{i,a,h}=g e^{i(\phi+(4i+a)\omega)}\lambda_h+O(r_\Delta),
\quad \lambda_+=1,\quad\lambda_-=e^{-i\pi u}.
\tag{13y}
$$
Indeed the delayed signal on tick $a$ is $\sum_{k=\pm1}k^a\lambda_k X_k^{\mathrm{mode}}$, so the cross moment holds exactly before rounding. Since the multiplier is bounded, the conditional midpoint bias argument of Q5 step 2 gives the uniform remainder with $r_\Delta=o(d_\Delta)$ enlarged if necessary. The four statistics have uniform exponential moments of squared modulus and are independent **across groups**, not necessarily within a pair. These facts are marginal over the reserve symbols and noises. We do not condition on their labels in the pilot concentration calculation.

**Local fit.** For each target block use one of its fixed triples in (13e). In each of the three reference blocks estimate the ramp $\Omega=4\omega$ from the $D$ tick-zero plus-mode values by the lag-product and dyadic lift of G2s. Products at positive lags use independent pairs at their two ends. For the starting phase at each tick and mode, demodulate that sequence by the same fitted ramp and average. The true-ramp averages concentrate by W4 step 1, and the change to the fitted ramp is bounded by $D\operatorname{dist}_{2\pi}(\widehat\Omega,\Omega)$ times the average modulus, bounded by a constant outside an event of probability $C e^{-cD}$. This works even with the within-pair dependence. Use a demodulated modulus for gain clipped to $[1,g_{\max}]$. As in G2s, for any small $\xi>0$ the gain errors, starting phase errors and full span error $D\operatorname{dist}_{2\pi}(\widehat\Omega,\Omega)$ are at most $C(\xi+r_\Delta)$ except with probability $C e^{-cD\xi^2}$.

At either tick and every relative group, multiply the two normalized fitted phasors from the first and second reference blocks by the conjugate of the third. The offsets cancel because $j+2j-3j=0$. The result estimates the target carrier phasor times $\lambda_h$. Take the plus result for the carrier and compare minus to plus for the delay using G8's closed arc. A finite union over the three block fits suffices for **all** $D$ relative groups. This costs at most $6D$ reference reads per target block. It never selects a particular fourth root of the ramp.

**Full fit.** Instead average over the $\lfloor\sqrt Q\rfloor$ disjoint triples, separately at each relative group, mode and tick, multiplying the first two statistics in (13y) by the conjugate of the third. Their means as products equal $g^3$ times the corresponding target phasor times $\lambda_h$ up to $O(r_\Delta)$ by independence and (13y). Their second moments are bounded. The averages differ from these ideal values by at most $C(\xi+r_\Delta)$ except with probability $O_D(1/(\xi^2\sqrt Q))$ per target block, using Chebyshev and a union bound. Recover gain by a clipped cube root of the modulus, carrier by normalization of the plus average, and delay by comparing the phases on the same arc. All estimates use allowed defaults at singularities. At fixed $m,L,H,D,\xi,\Delta$, this full fit fails with probability $o_Q(1)$ for each block, uniformly in its location and in the nuisance. Both fits work even if the target is itself a reserved block, since the payload is independent of its short pairs.

**Payload ticks for either fit.** If $p_0,p_1$ are the normalized plus-mode fits at the two short-lane ticks of a group, use $p_1^a\bar p_0^{a-1}$ for the payload phasor at $a=2,3$. This is exact at the true phases by the linear carrier ramp. Telescoping the unit-modulus factors bounds the error by $(2a-1)$ times the larger of the two input errors. This uses no further observations and no fourth-root choice.

#### Coding despite dependent matched observations

Set aside reserved and omitted rows. Use the ordinary short pairs and the two payload lists $P\le L$ and $L<P\le H$ separately. Concatenate payload rows in the given physical packet order within their lists; for the short pairs use each maximal run of nonreserved blocks. Take consecutive inner codewords of $m$ rows in these lists and runs. Discard final incomplete words with zero predictions. There are $o(q)$ such discarded rows for fixed parameters because the number of runs is at most one plus the number of reserved blocks. A packet may straddle codewords; read the whole packet when converting any of its rows, even when some of its rows were discarded. Every locally decoded word in the first list or short lane thus requires at most $m+2L$ ordinary ticks located in at most two adjacent $D$-group blocks. This uses the sorted order and the separate treatment of gaps on the short lane. The hard read cap including calibration is at most
$$
m+2L+12D=O(m+L).
$$
The other list is decoded only at full read. Unused local targets receive zero.

Condition on all reserved short-lane sources and raw observations. This fixes the reference statistics and fits. Do **not** condition on the ordinary archive. For each ordinary packet derotate and divide by the estimated gain at each physical tick, add independent proper Gaussian noise of variance $(s+d_\Delta)(1-\widehat g^{-2})$, and invert the packet with one fitted delay as in G8. The full reader makes one consistent conversion per packet. The local reader can simulate the requisite converted rows using just their complete packets and its local fits. Use identical values for repeats in a decoding operation.

Take the union of the complete packets touching one inner word. Its true unitary $V$ in Q5 includes the carrier phases. For the $m$ selected rows the map $T$ on midpoints is row selection after estimated packet inversion, derotation and inverse gain scaling. Thus $\|T\|\le1$. On good fits, $\|gTV-P_{\mathrm{sel}}\|\le C(\xi+r_\Delta)$ by G8's operator bound on the **direct sum** (the maximum, not the sum, of the block errors). The noise added before estimated packet inversion has exactly the covariance in (13w) after inversion and row selection. On this word apply the projected-moment lemma, averaging over ordinary sources, ordinary raw noise and private synthesis as required. Even on failed fits the norm moment bounds in Q5 apply.

Use one W4 spherical code and independent first labels per inner word, with the nominal tuple (13x), and one tuple repair across all ordinary inner words. With $R'=R-2z$ and $C(\xi+r_\Delta)$ small enough compared to $z$, a word with good fits has:

* expected recovered normalized risk at most (6) plus $C(m^{-1/2}+\xi+r_\Delta)$;
* local wrong-index probability at most $C e^{-c m z^2}$;
* expected within-label log rank at most $C\sqrt m$ for full reading.

Indeed use the Q5 tail in W4 steps 2–4 exactly at and above the excess rate $z/2$ as in G2s; integrate the rank tail only above $R'+z$. The selected codeword has fixed norm even if the data are dependent. Failed fits cost $O(1)$ in conditional average risk and $O(m)$ in log rank. Constants in the good-word bounds and failure costs are independent of packet sizes and $L,H,D$. The probability of a failed local fit per locally decoded word is at most $C e^{-c D\xi^2}+o_Q(1)$, since at most two target blocks are involved. Full fit failures have expected word fraction $o_Q(1)$ by a union bound for each fixed $m,H,D$. This does not require simultaneous successful fits.

For the tuple repair, conditional on the reserved data, log ranks of words sharing no packet are independent: they use disjoint ordinary sources and receiver noises, independent private synthesis draws and independent first-stage tables. The further tuple hash is not used in these ranks. Each inner word shares packets with at most $m H$ other words. Thus for $N_w$ such words the conditional variance of their average log rank is at most
$$
C m^2(1+mH)/N_w
$$
by bounding each possible covariance by the product of the $O(m)$ bounds. Here $N_w\to\infty$ with fixed parameters, since even the short pairs have positive limiting fraction. Markov on the fraction of failed full fits and Chebyshev about the conditional mean give W4's log-rank budget with probability tending to one after enlarging the fixed constant. The same tuple repair rate and loss argument follows. This is why packet independence **between entire inner words** is unnecessary, while treating consecutive inverse outputs as iid without proof would not be valid.

Finally take the strict-margin regime and choose dyadic cutoffs as in G8 but with limiting ignored fractions below $\eta\tau/16$ and $\eta h_*/16$ respectively. This keeps $L=O_\eta(\tau^{-1/\alpha})$ for the fixed tail exponent. For a single size use $L=H=P$. Set $z$ a small multiple of $\eta h_*$ and $\xi$ a smaller multiple of $z$. Take $m$ as in G8 with a sufficiently large constant depending also on $\eta$. Then $r_\Delta=o(h_*)$, (6) at (13x) equals $b+C_Q\Delta^2+O(z)+o(d_\Delta)$, and $m^{-1/2}$, the rates $O(m^{-1/2})$ for repair, and the two local exponentials have the respective margins of W4 and G2s. Explicitly the rate remainder can be made below $z/2$, the nonexponential distortion remainders below $\eta h_*/4$, and both exponential loss remainders together below $\eta\tau/4$ by first shrinking the multipliers in $z,\xi$, then increasing the multiplier in $m$. The single archive therefore meets both caps including the lost fractions. At zero delay or with flat payloads treat those payload rows as singletons, with $L=H=2$, and keep the short-pair construction. With known zero delay its fitting step may simply return zero.

For the full expansion alone at each small $\Delta$ take $z=o(d_\Delta)$ dominating $r_\Delta$, $\xi$ a sufficiently small multiple of $z$, and choose $m$ so large that $m^{-1/2}=o(z)$. Increase $H$ so the limiting ignored fraction is $o(d_\Delta)$; one may take $L=H$. All these choices precede the length limit, and are finite at fixed mesh. This yields (9) from above and completes the proof. $\square$

**Why use cross moments rather than flagging whole runs?** As a comparison, one could flag blocks in which every short pair has cell centroids $(z_\Delta,h z_\Delta)$ for one prescribed sign and nonzero $z_\Delta$ near $1+i$. Dividing by those centroids gives (13y)'s means conditionally up to the same rounding bias because each conditional pair mean is an eigenvector. But the probability is the label-pair probability to the power $D$. For $\Delta=0.22$, the positive real and imaginary cell $[0.88,1.10)$ on both symbols and $D=32768$, its base-ten logarithm is approximately $-174344$ by the scalar Gaussian CDF. The comparison in `check_rotation.py` draws directly **conditional** on such labels; it does not claim to have found a typical occurrence. The actual G9 proof uses ordinary data and both modes of the **same** reserved pairs, not those rare flags. The geometric reservation and exponential archive search can still be impractical. This remains a length-first statement.
