# R50: Minimum memory need not minimize register writes

## Fixed accumulator proxy

A known aligned block contains L symbols x_i∈F_q, exactly one arriving at a time, with 1≤r≤L. At the known endpoint recover every erased set of up to r given all other symbols and their trusted values/positions. The encoder chooses a fixed B×L coefficient matrix H before input (r≤B≤L charged persistent field registers). Update register j by H[j,i] x_i upon arrival i; a coefficient zero does not touch that register, and a zero symbol may be skipped. Count **one register write per nonzero coefficient on each currently nonzero symbol**, or equivalently use the input-independent obligation count on all inputs. Since all-nonzero words are allowed, the static objective is the number of nonzeros of H. No raw symbol can be reread after its commit; extra retained payload memory is not free. This is a fixed matrix and fixed layout: arbitrary nonlinear encoders, changing basis, batching and multi-register instructions, hardware storage packing, reset/initialization, reads, arithmetic, decoding and physical energy are outside this proxy. Decoder may be nonlinear; for this fixed encoder, exact recovery still requires every ≤r set of erased columns to be independent, since subtracting the known coordinates leaves exactly their linear map.

## Exact minima

### Minimum-width r registers versus raw L registers

With B=r, every r columns must be independent. A row cannot be identically zero on r columns (that square submatrix would be singular). Hence each of the r rows has at most r−1 zeros:

    writes_min(L,r,r)=r(L−r+1).

For q≥L, choose a Vandermonde MDS matrix and premultiply by the inverse of its first r columns. These first r columns are then identity. Any later column must have every entry nonzero, since replacing the corresponding identity column by it otherwise yields a singular r-column set. This is exactly r+(L−r)r nonzeros, attaining the lower. At B=L, raw identity writes only L times, optimal because each column needs any nonzero entry. When 1<r<L, the minimum-width code costs strictly more writes, by (r−1)(L−r), under this objective. For r=1 (any B) writing each incoming symbol once to a parity achieves L; for r=L the two endpoints coincide. The argument is about this charged update design, not a fundamental memory-energy law.

### Two erasures: exact full budget sweep

Any two columns are independent, so each register row can host at most one singleton-support column. At most B columns can cost 1; all others cost ≥2. For 2≤B≤L,

    writes_min(L,2,B)=2L−B.

Install B singleton basis columns. All L−B additional columns use the same two rows with coefficients (1,a) and distinct nonzero a. These are pairwise nonparallel and not parallel to a singleton. It suffices that q−1≥L−B. When there are no additional columns use identity.

### Three erasures: exact finite combinatorial formula

For 3≤B≤L, fix s rows hosting one singleton each, 0≤s≤B. An unordered row pair can contain the entire support of at most two columns: otherwise those three columns are dependent. A pair's remaining capacity for degree-two columns equals two minus its number of occupied singleton endpoints, so total available degree-two slots is (B−s)(B−1). Therefore at most t_s=min(L−s,(B−s)(B−1)) columns cost 2 at fixed s, and the rest cost at least 3. Exact minimum for a sufficiently large field is

    writes_min(L,3,B)= min_(0≤s≤B) [3L−2s−min(L−s,(B−s)(B−1))].

To attain, select s singleton rows; fill t_s slots by degree-two supports at any allowed pairs, and place remaining columns on any degree-three support. Hall's criterion for independence of every ≤3 columns is exactly the two tested capacity properties plus nonempty support: if up to three columns lack a system of distinct rows, some subset of 2 or 3 fits into only one or two rows. No degree-three extra consumes a pair capacity. For each allowed column set choose its pattern matching minor, in a matrix with independent variables at nonzeros. Each determinant is a nonzero polynomial, witnessed by assigning matched entries 1 and competing entries zero for that factor. Multiply the minors and also all variables to enforce actually nonzero coefficients. Large enough q yields one simultaneously nonzero assignment from the finite-field polynomial root bound. For example q>BL+3Σ_{j=1}^3 binom(L,j) suffices; smaller domains often work and are not categorically excluded.

For B=4,L=7, the exact value is 12, whereas using all four singleton rows forces all three extras to degree 3 and costs 13. Using only three singleton rows can improve the answer: three degree-two columns can connect occupied and unoccupied rows, and one degree-three column finishes the block. The formula is simple to optimize: maximize min(L+s, B(B−1)−(B−3)s) over the integer s range; for B>3 the two linear lines cross at (B(B−1)−L)/(B−2), so at most the two adjacent clipped integers need testing. At B=3 the second line is constant, and the minimum-width formula already applies. General r≥4 and intermediate B can be formulated via Hall support patterns but no closed frontier is claimed here.

## Register writes and changed bits are different proxies

Under independently uniform field symbols, each nonzero coefficient's update is nonzero with probability 1−1/q, so expected write events are (1−1/q)·nonzeros(H) if zero additions are skipped. No independence across registers of the same arrival is claimed (they depend on the same symbol); linearity of expectation suffices and uniform marginal arrivals already suffice for the mean. For q=2^κ with a fixed binary-linear coordinate encoding and XOR field addition, a nonzero multiplier carries a uniform input to a uniform κ-bit delta. Δ contains κ/2 expected changed bit positions at each nonzero entry (including Δ=0), not κ times the probability of a write. These are not real energy measurements. For nonuniform payloads, the delta's Hamming weight can depend on coefficients and representation even when every update is a single charged write. Memory bus implementation, retention, simultaneous writes and arithmetic can alter real cost. Do not use this proxy to infer physical lifetime, watts or measured system speed.

## Reproduce

Run python3 audit.py and compare with audit.json. It enumerates optimum small r=3 support multiset fixtures without assuming a numeric assignment, constructs actual systematic MDS / two-row slope / three-row-pattern matrices over a finite field, checks exact reconstruction and literal update writes on all admitted masks for small nonzero pulse words, and compares field-four changed-bit averages independently. This is finite integer/field arithmetic, not a physical run.
