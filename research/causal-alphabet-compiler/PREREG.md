# Local lock: alphabet, clock, one write per actual arrival

No third-party timestamp. Questions and algebraic predictions fixed
before the dedicated Lean/CPU checks.

1. Deterministic online q-state transducer, public time, free
   combinational recomputation, no retained memory besides the tagged
   word. A fresh D-letter symbol permits stay or one physical toggle.
   With L=ceil(log2 q), A=2^ceil(log2 D), target sufficient width
   2(2A-1)L. A double-buffered snapshot and replay compiler should
   preserve all reports on every tick, with arbitrary time-dependent
   transition/output. Treat L=0, initial partial block, swap instant,
   fresh data, old snapshot and physical address explicitly.
2. Audit binary serialization of the prior fixed-scalar source.
   State why literal r-bit cylinders, next binary events and a
   packetized readout are different benchmarks. In the packetized
   hold model check the rotating X writer and Y prefix costs with one
   write per binary symbol. Do not inherit a per-packet write cap.
3. A separate small-alphabet witness with *no packets*. Fix D=8,
   k=5m+4, L=3k. Both dynamics are rotate right by one then XOR a
   letter column; current probabilities for next 0 and 1 are 1/8 and
   3/8 according to corresponding low bit. Other masses equal and
   each at least 1/24. X columns use bits 0,k,2k. Y columns are zero
   and selected rotations of the length-five ones run, four odd and
   four even. Expect identical common-input forecast distances and
   L-bit unrestricted minima. Y should use L physical bits and
   X at most 7k, while weighted volume requires 12b_X>41k.
   Check finite cases by integers, preserving failures and separating
   written, kernel and numerical coverage. No optimal X claim,
   clock-free result, randomized bound or practical power claim.
