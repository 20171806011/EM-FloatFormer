# Local scope lock: remove the external clock

The parent compiler, commit 1867f363ccab2d807cb2addc784cf82fc581f0b0,
used a public tick. Restrict both comparands to deterministic
time-homogeneous devices (no external time in writer or reader);
test preservation of every tick's output with no fresh-history access.

Target width: for L ordinary bits and D>=1 input symbols let
A be the least power of two at least D. Use 2L cyclic cells of 2A
wires including a zero-syndrome wire. A single required toggle both
stores a letter-plus-snapshot-bit value and increments the phase.
The pattern of cell parities is uniform or consists of two opposite
constant runs. It recovers phase without external time or a separate
counter, even when the data do not change. L need not be a power
of two. One reachable label needs no writes.

Aim for 4AL bits without an extra identity symbol. Distinguish the
initial empty block by a fixed offline coding choice: if the entire
finite device has a length-L path to the start, let an untouched row
decode to that prelude; otherwise the real second row can never have
the start snapshot, so that case is reserved for startup. Also document
an easier identity-sentinel option. Do not rely on data symbol zero
being idle; do not infer a variable-time simulation, optimal constant,
gate complexity, random-controller or energy claim.

Run Lean 4 -t0 and exact independent finite CPU checks. No additions
to the frozen siblings. Local precommit only, no third-party timestamp.
