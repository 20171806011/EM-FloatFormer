# Bounded-word interface: distinct from the raw polynomial theorem

REPRESENTATION.md concerns exact real evaluation of a dyadic polynomial
on the WHOLE real line. This file specifies a finite-word engineering
reader with an explicit out-of-range branch. It is not called a raw
polynomial on all real observations. No hardware or actual ADC was run;
check_precision.py executes range-checked integer arithmetic and the
stated simulated one-sample front end.

## Contract fixed before the single read

Public K=8. The complete old cache M and query t generate c_j=q_j/2^b
and the action a=t BEFORE Y. Coefficients are signed dyadic numerators,
|c_j|<=65. They include every message-dependent constant in the fixed
physical-Y basis T_j(Y/8). Zero tail coefficients may be omitted exactly.
There is no additional state-dependent affine parameter after Y.

Choose n at least the number of coefficients, u=2^(-F), with

    128*66*n^3*u <= r.

The single physical read returns Y. A specified front end supplies:

- if |Y|>8: an OUT_OF_RANGE flag, no second read;
- otherwise: X=round(2^F Y/8), with |X|<=2^F and |X/2^F-Y/8|<=u.

The integer implementation uses round-to-nearest with ties toward +infinity;
other tie choices with the same error bound would also work. The exact
analog-to-digital map is an explicit assumption of this engineering
interface. Its F-bit input precision, and its range flag, are counted as
observation/evaluation workspace; they are not extra independent samples.

CENTRAL branch: set b_(d+1)=b_(d+2)=0 and, descending j=d,...,1, compute

    b_j = c_j + rounded(2 x b_(j+1)) - b_(j+2),
    answer = c_0 + rounded(x b_1) - b_2,
    x=X/2^F.

All values are signed fixed point with F fractional bits. Products use
a double-width signed accumulator and are rounded back after each
multiplication; integer additions/subtractions are exact within range.
No floating-point arithmetic is used inside this recurrence. The
OUT_OF_RANGE branch returns zero and records its flag.

Choose a signed word with enough integer capacity for 128n^2, plus two
guard bits and the sign; W is rounded up to a multiple of 32. Products
use 2W bits. The executable checks each intermediate against its declared
range instead of silently using Python's unbounded integers as a machine.
Its Python integers only emulate the specified finite registers.

## Error and overflow accounting

1. Exact Clenshaw evaluation equals sum c_j T_j(x). A recurrence rounding
   error is precisely a perturbation to that step's coefficient; the final
   multiplication contributes one additional scalar error. Since |T_j|<=1
   on [-1,1], all arithmetic rounding changes the output by at most n u.
   This remains true near both endpoints; no condition away from +/-1
   is imposed. The exact recurrence identity is a new Lean theorem.
2. T_j'=j U_(j-1), and |U_(j-1)|<=j on [-1,1]. One proof writes U as a
   sum of j unit complex exponentials, with endpoint limits included.
   Hence the whole polynomial's derivative in x is <=65 sum j^2<=65n^3.
   Input quantization changes its output by at most 65n^3 u.
3. Each backward state is a sum c_k U_(k-j). With |U_l|<=l+1 and the
   small rounding coefficient errors included, |b_j|<=66n(n+1)/2<=66n^2.
   Before subtraction, an addition can reach 132n^2+65, still below
   the 512n^2 capacity supplied by the 128n^2 envelope and two guard
   bits for n>=2. The emulator checks shifts, each add/subtract and both
   operand/product widths separately. A
   product of two W-bit operands fits the explicitly declared 2W-bit
   register; the input factor 2X also fits the selected W-bit range.
4. On |Y|<=8 total evaluation error relative to the RAW dyadic polynomial
   is <=65n^3 u+n u<=r/128. On |Y|>8 the engineering answer is zero,
   while every original target has |T|<3. Its loss there is at most 9.

Using the full raw risk <=21r^2/64, the engineering risk is bounded by

    2*(21r^2/64) + 2*(r/128)^2 + 9 Pr(|Y|>8).

Impose 9 Pr(|Y|>8)<=r^2/64, which holds uniformly for all sufficiently
small r and is checked by an integer exponential certificate in the test.
The resulting bound is strictly less than r^2. The tail is paid for;
neither the raw polynomial nor its unbounded-domain risk is replaced by
this engineering fallback in the representation proof.

## Executed finite interface

At r=2^-14 the public certificate uses degree cap 32767, b=36 fractional
bits and at most 44 signed bits per coefficient. F=73, W=128 and product
width 256. The actual rounded polynomial degrees are smaller because all
later coefficients are EXACTLY zero on the chosen grid; no approximate
tail truncation is made. Full coefficient generation, active degree,
maximal register use, true message indices, one-read counts, endpoint
and out-of-range tests are in the executable JSON evidence.

These are precision-dependent widths. A universal 128-bit implementation
for arbitrarily small epsilon is NOT claimed: W and coefficient precision
grow as O(log(1/epsilon)). Temporary generated storage has size
O(n log(1/epsilon)); it is physically much larger than the persistent
sample cache. Pre-read transcendental coefficient generation has its own
cost and numerical audit, and is not executed by the integer recurrence.
