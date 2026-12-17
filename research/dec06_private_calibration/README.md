# Randomness does not turn weak evidence into reliable evidence

This extends the [deterministic polarity experiment](https://github.com/20171806011/EM-FloatFormer/blob/038cdba572760da95b86ad08f38b33cc22ac45e1/research/dec06_observation_coupling/README.md).
The encoder sees an old calibration mask before learning which answer
will be requested. The reader sees the new binary reading masked by
that calibration and corrupted by independent flip noise p < 1/2.

Here **private** coins are fresh, independent across encoder and reader,
and independent of old state, query, and sensor. The risk is for each fixed
mask and query, averaged over all coins including sensor noise. Messages
are drawn from a fixed alphabet; timing, seed sharing, and other side
channels carry no information. A binary cache with b bits can send at most
2^b messages; the n+1-message statements refer to exactly that alphabet
size, not to all unused codewords in a rounded-up binary cache.

| Model | Worst-case result |
|---|---|
| Deterministic encoder | Fewer than n bits cannot beat guessing (previous result). |
| Independent private coins | Minimum alphabet for any strict advantage is n+1. At exactly n+1 messages the advantage is at most (1-2p)/(2n). This is attained if there is a Hadamard matrix of order n+1, including every n=2^k-1. |
| Shared independent seed, not counted in cache | Optimal worst-case risk equals the earlier uniform-average risk: p+(1-2p)D_n(2^b). This assumes the old state and query cannot adapt to the seed. |

In particular for n=3, p=0.1 and a two-bit cache, worst-case errors are
0.5 with deterministic encoding, 11/30 with private coins, and 7/30
with a shared seed. Below, the geometry is a known simplex/cube result;
the scope here is its exact translation to interpreting noisy evidence
and a checkable benchmark across the three randomness models.

## From readings to classical random access

Use signs s_i=(-1)^c_i. For decoder message m set
d_(m,i)=E[(-1)^(answer xor Y_i)] over the uniform sensor tape and reader
coins. Y is uniform independently of the mask, the message, and
the noise tape. Hence if the encoder samples m with law lambda(s),
the error on (s,i) is exactly
[1-(1-2p)s_i sum_m lambda_m(s)d_(m,i)]/2.
Conversely, any d_m in [-1,1]^n is realized by decoding a polarity
sign with that mean and undoing it on the requested Y_i (one read).
Thus optimizing the bias beta before multiplication by (1-2p)
is precisely classical random access. More future readings of the
same masked tape cannot improve this reduction.

## Private coins: exact minimum alphabet, sharp bias bound

With M<=n decoder vectors, their affine span is contained in a
hyperplane g*x=t with g nonzero. If t>=0, the open orthant opposed to
the signs of the nonzero g coordinates has g*x<0. If t<0, choose the
aligned orthant, where g*x>0. Thus there is a mask with no positive
bias. For n+1 messages, use d_0=(-1,...,-1) and d_i=e_i.
With r=1/(2n-1), choose lambda_0=(1-r sum_i s_i)/(n+1),
lambda_i=lambda_0+r s_i. These weights are nonnegative: when s_i=-1,
the count of plus signs is at most n-1, precisely the needed stronger
bound. They sum to one and yield the point r*s. Thus any n has strict
advantage with an alphabet of n+1.

For the sharp upper bound at that alphabet size, a positive bias forces
full affine dimension by the preceding separation argument. For each
vertex v_j of the resulting simplex let L_j(x)=a_j+g_j*x be its
barycentric coordinate. For the sign vector opposed to g_j the chosen
mixture x obeys g_j*x <= -beta ||g_j||_1, while L_j(x)>=0. So
a_j >= beta ||g_j||_1. Since L_j(v_j)=1 and v_j lies in the sign cube,
also ||g_j||_1 >=1-a_j. Summing a_j >= beta(1-a_j) proves
1 >= n*beta. This is the centered form of the simplex/cube bound
described by [Nevskii and Ukhalov (2018)](https://doi.org/10.18255/1818-1015-2018-1-140-150).

To attain equality when a Hadamard matrix of order n+1 exists, normalize
its first column to all ones and remove that column. Its rows v_j
have zero column sums and sum_j v_j v_j^T=(n+1)I. Use decoder signs
v_j (no decoder coin) and choose
lambda_j=(1+v_j*s/n)/(n+1).
These weights are nonnegative, sum to one and yield s/n.
The Python audit uses the Walsh sign matrices of order 2,4,8,16.
The geometry is known; this is not a novelty claim about Hadamard matrices.

## Shared coins and fixed reliability

Randomly XOR the mask with a fair n-bit shared mask and cyclically rotate
the coordinates by a fair shared shift independent of that mask. A fixed
(mask,query) becomes a uniform transformed pair. Apply the deterministic
protocol with minimum average risk from the parent report and invert the
transform after reading the original desired coordinate. Conditioning on
all shared and private coins fixes deterministic policies, hence no scheme
beats the optimal uniform average under the same message budget. A fixed
public seed is not this guarantee.

A fixed strictly positive advantage delta in final answer probability
still requires a linear number of bits, even with shared coins. Reduce
to polarity recovery with average bit error e=1/2-delta/(1-2p) as above.
For a uniform polarity string, conditional subadditivity of entropy and
the single-bit error-entropy bound give
H(C | message, seed) <= n h2(e), with h2 the binary entropy in bits.
The independent seed conveys no information by itself, so
b >= n[1-h2(e)]. This is the standard classical random-access entropy
argument, not a new entropy inequality. It assumes 0<=e<1/2.
For example p=0.1 and a fixed final error of 0.3 require at least
n[1-h2(1/4)] > 0.188 n bits, with either type of randomness.
This is a lower bound, not a claim that the private-coin rate is attained.

## Verification

```sh
lean --trust=0 -DwarningAsError=true Simplex.lean > lean.log  # Lean 4.19.0
python3 check.py > check.log
```

Six Lean statements check integer simplex-weight inequalities and the
coordinate subtraction, the denominator-scaled barycentric summation
and bound, and the complete tetrahedron construction at n=3. The real
affine-span separation, real barycentric setup, general Hadamard algebra,
probability reduction, symmetrization and entropy argument are written,
not Lean-formalized. The exact Python audits are not RF or energy tests.
