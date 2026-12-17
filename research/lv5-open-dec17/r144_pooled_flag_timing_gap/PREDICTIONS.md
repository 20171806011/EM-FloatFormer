Before replay: do not require any good/erased distortion strata. With uniform
half-mask, pooled D=7/40, early optimum .4542240787... at (x,y)=(1/10,1/4);
certified late lower r(1/8)=.4564355568..., and sharper scalar-bound minimum
.4587206575... at x=.124187584.... A finite existence witness at total
m=400000, k=200000 uses good-index rate .5315 and each bad-index rate .18895,
so total .4547 < certified late lower. Hamming bounds certify no large codebook
needs to be sampled. Strict-bound crossover for uniform half-mask is D≈.08396;
below it this specific bound does NOT prove equality. D=0 vanishing-error
endpoint asymptotic equality 2−γ. No real source/hardware data.

Replay note: the first numerical root pass used 48 bisections and intentionally
failed the output formatter's 10^−18 interval width guard. Increasing to 64
kept the analytic/rational split certificate unchanged and passed the precision
guard. No asserted rate or fixture was changed.
