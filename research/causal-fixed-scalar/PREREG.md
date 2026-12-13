# Local preregistration: fixed scalar, not a query menu

Lock before CPU and kernel checks. Relative to the rolling-width family
at d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c, retain one deterministic
register, one arrival per tick, free time, one toggle maximum, decoder
after the write seeing only register and time, every word/every tick
including tick zero. Test the tasks separately on a common passive
strictly positive law. No uncontrolled history-dependent writer.

* Odd prime r>=5, d=2^r, k=(2^(r-1)-1)/r, L=kr, Q=2^L=d^k.
  Predict next letter 0 for X or 1 for Y. Each is given mass 1/8 if
  the corresponding state has low bit 0, 3/8 otherwise. Share the
  residual equally among the other d-2 letters. Both states start zero.
* X: rotate the oldest r-bit block right by one, XOR fresh letter a,
  append that block as newest in the k-block shift. Y: rotate the L-bit
  word right by one, XOR g(a). Let g(0)=0, g(1)=Q-1. For each j<L use
  2j+2 and 2j+3 for unit j and its complement, assigned so g(a)%2=a%2.
* Predictions: instantaneous response partitions by a%2 and future
  response partitions into singletons for every parent. The fixed
  all-zero continuation at offsets 0,...,L-1 should determine each
  entire state. At absolute probability error epsilon <1/8 including 0,
  the minimum abstract costs should be Q labels each, Y width d-1, and
  X should have exactly the physical feasibility profile of the old
  rolling X, including dk<3b, hence unbounded ratio. At 1/8 a common
  constant needs zero bits. Not a fixed positive lower bound on the
  probability of the test suffix or an average-risk assertion.
* First finite checks: r=5,d=32,k=3, all 32768 indices, single-step
  invertibility/partition and full zero suffix; CPU examples at r=7,
  11,13,17. Check the endpoint, inadequate suffix length and the loss
  of the argument if an omniscient history writer is allowed. Keep
  failures and distinguish finite checks, analytic and kernel scopes.

This is a local ordering record, not a third-party timestamp.
