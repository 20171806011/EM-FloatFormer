# Late nonlinearity can replace a fourth bit, but not free computation

The [frozen 3m/4m operator separation](https://github.com/20171806011/EM-FloatFormer/commit/9f44259d5d145434c7a5f00ed6a013353ecbdadb)
charges real separable product channels under an additive late
decoder. Its interaction-rank lower bound does not transfer to
an unrestricted nonlinear decoder. We give an exact replacement
boundary on a finite, auditable interface. With both complete I/Q
records always available **before** its cut, the two previously
studied covariance families have a joint lossless width of
**\(3m\) signed bits**; even a single family requires \(3m\)
under this gate interface, and any optimal-width single-family
representation also encodes the other family. At that width,
the smallest possible
number of **early phase-carrying slots** is m. If only those m
phase slots are available, some late scalar answer requires
**two** nonscalar multiplications (or a different nonlinear
operation). Two suffice. With \(2m\) phase slots, one late
multiplication per scalar suffices at the same total width.

## 1. Why unrestricted real channels are not a unit-cost comparison

For two finite input sets, enumerate their elements by
\(i(X)\in\{0,\ldots,N-1\}\) and \(j(Y)\), respectively.
A single exact-real separable gate
\[
       f(X)g(Y)=2^{i(X)}\,2^{N j(Y)}
\]
is injective on the entire pair. An unrestricted nonlinear
decoder can take the exponent, undo quotient/remainder, and
calculate the desired product (or use a full lookup).
That proposal provides neither fixed representation width
nor bounded late calculation. With ordinary exact positive
integer representations its largest word is enormous;
any encoding injective on all raw pairs must at a minimum
distinguish all their raw states. Counting it as one
one-bit channel would hide those resources. If both raw
records directly reach an unrestricted joint late decoder,
zero locked early interaction gates suffice, but the
interaction has simply moved to that late decoder.
The present interface avoids **both** substitutions.

## 2. Locked finite interface and exact representation width

Consider the same m independently addressable coherent modes
in each of two known-scale, paired I/Q records. In mode i,
\(z_i=a_i+\mathrm i b_i,\ z'_i=c_i+\mathrm i d_i\), with
real signs \(a_i,b_i,c_i,d_i\in\{-1,+1\}\). The later
request selects a scalar real or imaginary coordinate of
either \(z_i z'_i\) (complementary-covariance contribution)
or \(z_i\overline{z'_i}\) (ordinary cross-covariance contribution).
These are per-record products, not population averages.
Both exact original records are supplied to the encoder.

**Only the declared signed slots go across the joint late
interface.** Each slot is exactly a bit in \(\{-1,+1\}\),
computed before reveal as \(f(X)g(Y)\) with arbitrary
separate sign functions \(f,g\); one factor may be constant
and a purely local slot still consumes one bit. This is
a sign-separable slot, not an unrestricted quantizer applied
to a real product. After the cut the joint decoder does
not have additional raw coordinates, per-record parameters,
or hidden records. No extra additive local terms or
auxiliary tags from the original records may bypass the
counted bits. One use of the frozen bank must be ready for
every legitimate late question. Equivalently all target
coordinates would be determined by the same word if
one evaluated all the question-specific readouts on clones.

Define three physical signs per mode
\[
        u_i=a_ic_i,\qquad v_i=a_ib_i,\qquad w_i=c_id_i .
\]
All joint outputs
are equivalent to knowing \((u_i,v_i,w_i)\) for every mode:
the two real/imaginary families jointly invert to the
four monomials \(ac,ad,bc,bd\), and
\(ac=u,\ ad=uw,\ bc=uv,\ bd=uvw\). Conversely the nonzero
sign \(ac\) and the two other products recover v and w.
All \(8^m\) triples occur (take \(a=1,b=v,c=u,d=uw\)
mode by mode). Thus the total bit width must be at
least \(3m\), even with unrestricted nonlinear readout.
The three sign words \((u,v,w)\) themselves are allowed
separable slots and attain the width. This is a
**cardinality theorem**, not arithmetic rank with exact
real gate values.

At exactly \(3m\) bits, each of the \(8^m\) distinguishable
joint targets must use precisely one word. No two targets
can use the same word, and each target must have a nonempty
set of words. Therefore every stored slot is invariant
under simultaneously changing both records' signs in any
mode, which leaves the triple unchanged. This invariance
is **forced** at the minimum width; we do not assume it
for a bigger bank unless explicitly stated.

### A single family already needs the same width, and its optimal code represents both

This stronger claim depends on the **separable sign slot**,
not solely on counting distinct target outputs. Label
each QPSK operand as \((1+\mathrm i)\mathrm i^x\),
\(x\in\mathbb Z_4\), independently in each mode.
The nonconjugated family alone reports the phase-sum vector
\(S=x+y\in\mathbb Z_4^m\) up to a fixed known shift.
For conjugation it is the phase-difference vector;
negating the second input phase label reduces that case
to the same argument. The exact data domain here includes
crossing either old operand with any other operand.

In bit notation the sign bank is a word \(F(x)\oplus G(y)\).
For a fixed S, suppose pairs \((x,y)\), \((x',y')\) had
the same word. In an XOR word, this equality also gives
\[
       F(x)\oplus G(y')=F(x')\oplus G(y).
\]
The latter two pairs target \(S-d\) and \(S+d\),
where \(d=x'-x\) is taken modulo four coordinatewise.
Exactness implies \(2d=0\), so \(x\bmod2=x'\bmod2\).
Every S admits all \(2^m\) left-parity vectors; different
parities therefore consume distinct bank codewords in
that same output fiber. Different S cannot share codewords
either. This gives at least \(4^m\,2^m=8^m\) words even
though the single actual target vector has only \(4^m\)
possible values. The \(3m\)-bit construction above attains
it. This is an aggregation constraint: an arbitrary
joint encoder of S would need only \(2m\) bits, but that
encoder itself computes across the two raw records.

At equality in \(3m\) bits, every possible pair
\((S,x\bmod2)\) has **exactly one** word.
Within that class, changing x changes each phase only
by an even turn, and y changes by the same even turn
since \(-d=d\) for even d. This is precisely a possible
simultaneous sign flip in each mode, preserving **both**
covariance families. Conversely the joint target recovers
S and \(x\bmod2\) via the triple above; the sign \(v_i=a_i b_i\)
identifies the parity of the left phase. Thus every optimal
single-family sign-separable word already encodes the joint
target information. This does not imply the same arithmetic
decoder can compute the other family without additional
operations or that a wider word must be invariant.
In particular the phase arguments below are about decoding
the **full two-family request class**.

## 3. Early phase cost and the late arithmetic interface

Let a joint mode-flip sign vector be \(\varepsilon\).
For any invariant sign-separable slot \(G=f(X)g(Y)\),
\[
       f(\varepsilon X)f(X)=g(\varepsilon Y)g(Y)
\]
for all X and Y. Thus each side is the same constant
\(\chi(\varepsilon)\) independent of the records.
Composing flips shows \(\chi\) is a binary group character,
specified by a mask \(\alpha\in\mathbb F_2^m\).
Using one representative \((a_i=1,b_i=v_i)\) on the left
and \((c_i=1,d_i=w_i)\) on the right, the word takes form
\[
         G(u,v,w)=u^\alpha\,F(v)H(w),
       \qquad u^\alpha=\prod_{i:\alpha_i=1}u_i .
\]
Call a slot **phase-carrying** if \(\alpha\ne0\);
it changes under the appropriate one-sided mode flip.
Such a slot genuinely depends on both records.
An \(\alpha=0\) slot is independent of u even though it may
be an interaction of the two local contrast vectors. The
proof below grants the passive slots arbitrary sign
functions of both contrasts; requiring separability there
cannot weaken the lower bound. These phase slots are
a ledger of the early operations surviving the invariant
interface, not total hardware gates.

For fixed v,w, the released word must distinguish all
\(2^m\) values of u. Thus the active masks span
\(\mathbb F_2^m\), so there must be at least m
phase-carrying slots. The obvious \((u,v,w)\) bank has
exactly m (and \(2m\) purely local contrast bits). This
also gives exactly m as the minimum number of genuinely
mixed early slots when late decoding is unrestricted.

For the arithmetic comparison the late scalar readout is a
straight-line real arithmetic program on the signed words:
additions, constants and scalar multiplications are
uncharged, and nonscalar multiplications are charged.
It may depend on the public query, but there is no
input-dependent branch, comparison, lookup table, arbitrary
univariate operation, or product outside that program.
With at most **one** such multiplication its output
is a polynomial of degree at most two (a product of
two affine forms plus affine terms). We will rule out
even an unrestricted quadratic polynomial in the hard
case; allowing many affine features before the one
product does not help. Bit multiplication itself may
be cheap on a particular machine; this is a logical
operator restriction, not measured latency or power.

## 4. Why the m phase-slot bank needs a cubic late calculation

Assume the total width is \(3m\) and there are exactly
m phase slots. Their masks \(\alpha_1,\ldots,\alpha_m\)
form a basis. All target monomials for a given mode i
have character \(u_i\), with four linearly independent
contrast coefficients \(1,v_i,w_i,v_iw_i\). These
monomials must be readable to support both covariance
families: recover them by linear combinations of the
four scalar targets, which preserves degree.

On sign inputs every quadratic polynomial in the word
slots is in the span of constants, single slots and
products of two distinct slots (a repeated square is 1).
Group this span into its u-characters; distinct characters
are orthogonal under the complete sign tests on u.
For a target character \(u_i\), writing \(e_i\) for
its mask:

- If \(e_i\) is **not** one of the active basis vectors,
  its unique representation in that basis either has
  at least three entries (no degree-two term) or exactly
  two entries (just one product of those two phase slots,
  with no place for extra contrast modulation in degree
  two). The latter gives only one contrast direction.
  Neither possibility spans the four requested
  coefficients. Consequently each physical \(e_i\)
  must be an individual active slot, after reordering.
- With \(e_i=\alpha_i\), the only terms of that character
  have its unique phase slot \(u_i \phi_i(v,w)\) times
  the constant or one passive slot. Two other active
  basis vectors cannot XOR to \(e_i\).
  Therefore, after dividing by its nonvanishing sign
  modulation, the four-dimensional space
  \[
       L_i=\phi_i(v,w)\operatorname{span}\{1,v_i,w_i,v_iw_i\}
  \]
  must be contained in the **common** span of 1 and
  the \(2m\) passive slots. Dividing is only a proof of
  coefficient necessity, not an extra runtime operation.

That common span would require dimension at least
\(1+3m\). To see it without a general tensor-rank
assumption, use the four possible contrast categories
\((v_i,w_i)\) at each mode. Fix an all-base configuration.
In each \(L_i\) take the three modulated indicators
of its nonbase categories. In addition take one modulated
base indicator from any mode. Evaluate on the all-base
configuration and the \(3m\) configurations varying just
one mode to one of its nonbase categories. Each nonbase
column has a unique nonzero value on its own changed
row and zero on all other selected rows, including the
base row. The extra column is nonzero on the base row.
Thus these \(1+3m\) columns are independent even with
arbitrary nonvanishing modulation. This contradicts
the available dimension at most \(1+2m\).
No quadratic late bank can serve all the outputs.

**Matching computation.** Store \((u,v,w)\).
Real parts are \(u(1\pm v w)\), two late
multiplications; imaginary parts \(u(v\pm w)\), with
the sign/order chosen for the product family, use one.
So two multiplications is the exact **worst-scalar**
optimum at the minimum width and minimum phase slots.
The result compares individually requested scalar
outputs, not one combined complex-vector operation
count.

If the early budget permits \(2m\) phase slots at that
same width, store \(s=ac,\ t=bc,\ w=cd\) per mode.
Now the four requested scalars are \(s\mp tw,\ t\pm sw\).
Each uses one late multiplication and affine terms.
Zero late multiplications cannot suffice for both families
at width \(3m\), irrespective of the phase slot count:
their \(4m\) centered, linearly independent mixed
functions cannot lie in the span of the \(3m\) centered
slot functions. This is the previous affine bank
obstruction at the finite word interface.

For one mode the nonmonotonic allocation edge case is also
exact. With three phase slots and only three total bits,
all active masks are the sole nonzero character. Any quadratic
pair of them is passive, so the phase part still has at
most three directions and cannot express the four target
coefficients; degree three is necessary. This agrees with
the exhaustive banks below. For general m we do **not**
claim the exact threshold between m and \(2m\)
phase slots for a one-product decoder.

An additional exact trade is available **if** all slots
are required to be simultaneously flip-invariant even above
the minimum width. With exactly m phase slots, the same
independence argument says a quadratic late decoder needs at
least \(3m\) passive slots, hence at least \(4m\) total bits;
this is attained by storing \(u,v,w,vw\) per mode.
The passive contrast product \(vw\) is a real additional
early slot, not free processing of two hidden words, and
then each scalar needs only one late product. This is a
conditional width trade under the explicitly invariant
interface; without that requirement a wider word may
carry individual raw phase bits and need not have the
same decomposition.

## 5. What this does and does not preserve from the earlier result

- The naive real-valued **3m/4m frozen-bank gap disappears
  under unrestricted late nonlinear word decoding**:
  the two families have only \(3m\) bits of joint information,
  and a legal three-slot sign code per mode realizes it.
  One family on its own still requires \(3m\) bits at this
  same separable interface by the crossed-pair argument;
  every optimal single-family bank has both families' information.
- A provable cost remains when the initial phase interactions
  and late arithmetic are separately metered. At the minimum
  information width, choosing the minimum number of early
  phase-carrying slots forces degree three, not degree two,
  even though the same raw physical coordinates were present
  initially. More early interaction can make one late product
  sufficient, and leaving the cut open to raw-data access
  is a different protocol.
- This is not an information-theoretic lower bound on all
  nonlinear decoders, on arbitrary finite quantizers, or on
  time/energy. It assumes exact answers on the sign ensemble,
  calibrated matched modes, the stated sealed bit cut, and
  branch-free late arithmetic with no per-record side channel.
  It can motivate a controlled benchmark where these interface
  resources are held visible, rather than calling a hidden
  universal decoder a fixed gate bank.

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true LateReadout.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Sixteen Lean 4.19 declarations pass: exact bounded late
constructions on sign inputs, recovery of the quotient
triple, flip invariance and factor-toggle identity,
XOR's crossing identity, modular parity and joint-tuple saturation,
and a coefficient-isolation proof for any signed
one-hot witness rows. The latter is verified over
integers; the one-hot proof also applies over reals
because it uses nonzero diagonal entries. The general
character decomposition, width argument, real linear
dimension proof and arithmetic model are written, not
end-to-end Lean formalizations. Independent exact replay
enumerates all 41,664 distinct normalized three-slot
separable gate banks on one mode, finds the 28 lossless
ones, and tests their exact degrees (phase counts 1/2/3:
12/12/4 lossless banks and degrees 3/2/3).
It also tests every two-slot bank for each single family, the
3m-bit single-family saturation, 4,680 quotient triples, 100 signed
one-hot rank matrices, and 36 active phase-basis/sign
modulation controls. No RF data, model inference, or
payment.

