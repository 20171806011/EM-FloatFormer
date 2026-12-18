# R281 — Adaptivity helps a frozen archive, not necessarily a redesigned archive

The source is three independent fair bits (A,X,Y). Physical cold cells store (A,X,Y) when A=0 and (A,Y,X) otherwise. The fixed encoding is a bijection and the late task is either X or Y. There is no free index; at most two cells may be read. A nonadaptive read plan may use the task and independent coins but cannot inspect any cell before selecting all read addresses.

Adaptive read first pays for cell 0, then reads the slot that contains the target. For either task its score is exactly 1. Reading cell 0 and one payload cell nonadaptively lands on the named bit half the time; otherwise the target is conditionally fair. Reading both payload cells gives certainty when they are equal and a fair target otherwise. All three fixed pairs have score 3/4 on each task, hence random mixtures and single reads cannot improve it. An independent reference for the target XOR transforms the advantages over 1/2 amounts by κ exactly once.

If redesign before encoding is permitted, the identity format (A,X,Y) is equally wide and equally lossless, and one addressed read is exact. This is an exact separation for a frozen representation, not for the optimized all-parity archive or unknown-world model.

Lean 4.37.0 verifies the finite MAP counts and explicit routing for this fixture, not a general characterization of the advantage of adaptivity. There are no devices, measurements, or model runs.
