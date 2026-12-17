# How often can two queries use almost the same action?

Let the source have Lebesgue density bounded by \(\rho\), with \(S\in[0,L]\) and \(V\in[v_-,v_+]\). Assume \(F'\ge m>0\) on this interval. These hypotheses hold for both M2 priors. Write \(\sigma=\kappa r>0\), \(W=v_+-v_-+L+2\sigma\), and \(p_0=\Pr(|G|\le1)\) for a standard Gaussian. Let \(T,U\) have any joint law on the query square independent of the source and protocol randomness. Deterministic query pairs are allowed. Freeze the encoder and reader seeds, using their prescribed marginals, and write \(a_T,a_U\) for the resulting actions at the realized message. The joint law here includes the source and seeds.

For \(0<d\le1\), \(w\ge0\), define

\[
 q=\Pr\{|T-U|\ge d,\ |a_T-a_U|\le w\},\qquad
 C_w=\frac{4\rho W}{m\sqrt{2\pi}}(4+Lw/\sigma).
\]

**Two-query dispersion theorem.** Every admissible measurable protocol with \(N\) messages satisfies

\[
     N\ \ge\ \frac{p_0^4 d\, q^2}{8 C_w r^2}.                    \tag{D1}
\]

This applies throughout the transition window, including its lower endpoint. It uses the risk budget at each query and requires no regularity of the action curve or of either reader.

### Proof

For the probability calculation, draw independent standard noises for the two potential observations at a common encoded state. Each marginal has its original single-read distribution. For any \(h>0\), the event defining \(q\) together with both standardized noises in \([-1,1]\) has probability \(p_0^2 q\). The probability that either of the two estimates differs by more than \(h\) from its target is at most \(2r^2/h^2\), by the risk assumptions and a union bound.

For the remainder fix seeds, queries \(t,u\), and one message. Write \(y_0,y_1\) for the two reads and \(b=a_u-a_t\). The first read ranges over an interval of length at most \(W\). Conditional on any first read, the support restriction from the two noise cutoffs puts \(y_1-y_0\) in the sum of \(-b[0,L]\) and \([-2\sigma,2\sigma]\), of length \(L|b|+4\sigma\). For fixed \(s,y_0,y_1\), integration over \(v\) of the product of the two read densities costs at most \(1/(\sqrt{2\pi}\sigma)\): bound the second density by its supremum and integrate the first over the entire line. Dropping the message-cell indicator and using the prior density cap is valid also for disconnected cells.

At fixed reads the two estimates are fixed numbers. The points \((s,z)\) that fit them to accuracy \(h\) map into a rectangle of area \(4h^2\) under \((s,z)\mapsto(z-tF(s),z-uF(s))\). This map is injective on the support for distinct queries and its absolute Jacobian is \(|t-u|F'(s)\ge dm\). Thus the probability from this message, on a pair meeting both action and query conditions, is at most \(C_w h^2/d\). Summing and unfreezing gives

\[
  p_0^2 q\ \le\ 2r^2/h^2 + C_w N h^2/d.
\]

For \(q>0\) take \(h^2=4r^2/(p_0^2 q)\). Rearrangement gives (D1). The zero case is immediate.

### Consequences for action concentration

Take independent uniform queries on \([0,1]\). Given the source and a frozen seed, their actions are the pushforwards of independent uniforms by the same message-specific action map. Suppose that with probability at least \(\theta\) an action interval of width \(w\) carries at least mass \(p>0\) of this query law. Inside the corresponding set of queries of mass \(p'\ge p\), the pair mass with time separation at least \(d=p/4\) is at least \(p'(p'-2d)\ge p^2/2\), since a time interval of radius \(d\) has length at most \(2d\). This pointwise estimate requires no measurable choice of an interval. For closed intervals the event is measurable, for example by intersecting the countably testable open-interval conditions at widths \(w+1/k\) and masses \(p-1/k\), then using compactness. Hence

\[
       N \ge \frac{p_0^4\theta^2 p^5}{128 C_w r^2}.                 \tag{D2}
\]

With fixed positive \(\theta,p,\kappa\) and \(w=O(r^a)\), \(0\le a\le1\), the lower normalized exponent is at least \((1+a)/2\). In particular an atom of fixed positive query mass on a fixed positive fraction of states forces \(N=\Omega(r^{-2})\) even at critical equality. More quantitatively any critical family attaining the known upper counts \(O(r^{-12/7})\) (curved) or \(O(r^{-4/3})\) (affine) needs \(w=\Omega(r^{5/7})\) or \(w=\Omega(r^{1/3})\), respectively, to accommodate any fixed such \(\theta,p\). A family achieving a smaller count faces a stronger constraint. A uniformly spread action law, such as \(a=t\), can have mass tending to zero in every shrinking action interval. Thus (D2) gives a rigidity alternative and leaves the unrestricted equality exponents open.
