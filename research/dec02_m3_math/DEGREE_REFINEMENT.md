# A degree-sensitive rectangle count gives the lower exponent 25/28

Use $T_r=\{0,\sigma,1\}$, $r=\sigma^2$ and the bins of the [moving-triple converse](MOVING_TRIPLE_LOWER.md). Keep $n=1/\sigma$ in the scale estimates. Integer count inequalities may use $\lceil n\rceil$, which changes the constants by bounded factors.

**Select a subgraph in each height band.** Fix a nonempty height band with $E$ edges, $A$ incident vertices (both sides together), and $E\le Cn$ by the far-query bin bound. Sort rows and columns into buckets independently according to their positive degrees in the original band, using intervals $[2^j,2^{j+1})$. At most $b=O(\log(2n))$ buckets per side occur. Some pair of buckets induces $e\ge E/b^2$ edges. Discard isolated vertices of that subgraph and call its row and column counts $I,J$. Each original row in the selected bucket has degree at least its bucket's lower endpoint; the maximum induced degree on the row side is at most twice that endpoint. The sum of the original degrees on this side is at most $E$. Thus every induced row degree is at most $2E/I$. The column-side bound is $2E/J$. For the maximum induced degree $D$, this gives
$$
 D\min(I,J)\le 2E\le 2b^2 e.
$$

**Count the opposite corners.** Suppose the near action difference $d$ exceeds $\sigma$. All geometric window and rectangle area bounds survive the deletion of edges. The number $R$ of ordered four-walks, including repeated vertices, satisfies $e^4\le (IJ)^2R$ by two Cauchy–Schwarz applications. Fix an initial edge $(i,j)$ and an integer $U\ge1$. If the opposite edge $(i',j')$ has $|i-i'|\le U$, there are at most $2U+1$ choices for the **original bin label** $i'$; $j'$ must be adjacent to $i$, giving at most $D$ choices. The other short direction gives the same bound. If both displacements exceed $U$, the mixed difference inequality $|i-i'|\,|j-j'|\le Cnd$ puts the opposite edge within $Cnd/U$ of that corner on both axes. If there is such an edge the window has radius at least one, so the far-query estimate bounds the number of choices by $C'n/U$. With $U=\max(1,\lceil\sqrt{n/D}\rceil)$ and $1\le D\le Cn$,
$$
 R\le Ce\big((2U+1)D+n/U\big)\le C'e\sqrt{nD}.
$$

**Sum over bands and messages.** Squaring the combined walk bounds and canceling $e^2$ gives $e^6\le CnD(IJ)^4$. Use $D\min(I,J)\le2b^2e$ and $(IJ)^4/\min(I,J)\le A^7$ to get $e^5\le Cb^2nA^7$. Hence $E^5\le Cb^{12}nA^7$. Multiplying by $E^2\le C^2n^2$ gives
$$
 E\le C b^{12/7}n^{3/7}A .
$$
Across height bands $\sum A\le Cn$, so at most $C b^{12/7}n^{10/7}$ near-bin pairs are counted, including any repetitions across bands. Each carries good-state mass at most $C\sigma r^2$. For $d\le\sigma$ the primary-row comparison already bounds good mass per message by $Cr^2$. The retained joint source/seed mass is at least $7/8$. Summing over the messages and integrating the seeds yields
$$
 N_*(T_r;r)\ge c\,r^{-2}\sigma^{3/7}/[\log(2/\sigma)]^{12/7}.
$$
Since $\sigma=\varepsilon^{1/4}$, the lower exponent is $1-3/28=25/28$. The polylogarithmic loss vanishes under this normalization.

The finite walk count, bounded-degree corner count, finite bucket selection and power arithmetic were executed in Lean. Instantiating the bin hypotheses from a continuous Gaussian source and taking the limit are written steps. [Coverage](COVERAGE.md) · [Exact finite-graph check](verify_degrees.py)
