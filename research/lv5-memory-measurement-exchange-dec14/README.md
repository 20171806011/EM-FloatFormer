# Two exact memory–measurement tradeoffs

Both problems optimize a single reliable encoding of the past before a later
query or sensing context is known. A controller then chooses which lawful
measurements to make. Their noise models and accounting are different; the
numbers are not comparable outside their respective models.

- [Noisy thresholds and clockless encoding](threshold/README.md): with 174
  possible stopping indices, a later 87-position window, bounded comparator
  drift, and at most one additional flipped answer, two old bits and eight
  reads require 87 encoder states. With three old bits, three working bits
  suffice and are optimal; with two old bits and nine reads, two working
  bits suffice and are optimal. The static result covers menus of cyclic
  windows and the clockless work budget excludes the decoder.
- [Late parity sensing](parity/README.md): for a six-bit history and seven
  overlapping sensing menus under independent bit flips, three old bits and
  two feedback reads beat two parallel reads. At crossover 1/8 and tolerated
  worst-case error 1/5, the minimum label counts for one read, two parallel
  reads, and two feedback reads are 16, 13, and 8 respectively. The same
  encoder must serve every late mode and target, not a separately optimized
  encoding per mode.

The directories include exact CPU oracles, Lean 4.36.0 trust-zero and fresh
kernel replays (86 and 78 named theorems respectively), manifests, and
instructions. Written probability reductions, recurrence/asymptotic steps,
and CPU-only certificate checks are marked separately. These are finite
models, not real I/Q measurements or a universal realization theorem.
