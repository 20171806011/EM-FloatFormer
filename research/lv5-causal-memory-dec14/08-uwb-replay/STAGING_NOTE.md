# Before producing a prediction or reading a survey value

The first data adapter asserted 1e-9 m on three quantities:
(1) geometric survey vs Euclidean distance, (2) reported error vs survey
minus firmware estimate, and (3) the two stored input terms summed vs
firmware estimate. Check (3) stopped the first attempt on static response
6 of session 1, residual −5e−9 m, with no predictions and no score.
Checking all input terms before forming the study sample, 66,581/175,019
differ by >1 nm, maximum 4.45 µm; a single sum disagrees with the stored
firmware output after nearest-mm rounding. These are not bitwise identities.
The paper's §3 checks (1)–(2); the data dictionary explicitly allows
serialization precision on (3). A raw timestamp reconstruction also need
not reproduce all represented decimals. Do not substitute estimatedRange
for either input, train a repair, exclude any such row or claim to measure
firmware fidelity. No survey outcome was evaluated in these input checks.

Retain (3) as a reproducible fail-stop by default and flag this separate
--fixed-fields replay as diagnostic, not an unqualified confirmatory pass.
Its inputs and all decisions remain exactly as written in PREREG.md.
Also verify the integer receiver on the original unswapped pair reproduces
the firmware total to within the existing 1 mm budget on every valid row.
Preserve the 1 nm survey and signed-error checks (1) and (2) exactly. An
actual integrity failure in those checks stops before scoring. The program
must use the two input components on the wire, never the firmware total.
