Use the already published, fixed ARENA2036 15/88 changed-wall panels and
the other published cohorts; no new triplet decisions and no training.
Compress only the old anchor, before knowing either candidate. At all
64 tones rotate each independently to its maximal-magnitude antenna's
phase (lowest index on ties) then snap the signed real and imaginary
coordinates to a block-scaled grid. Test b=2,3,4,6,8 bits/component.
Record actual packed bytes with one little-endian float32 scale and
optionally one float32 outward error tag per array-tone. Compare grid
radius and encoded residual radius, both defined before either candidate.
Both candidate vectors use the full published scoring representation;
charge them separately. No same-record rereads.

Report measured match to the original full per-tone ranking separately
from original ranking certification and physical closeness. Reproduce
all full score counts, check exact decode equivalence and every returned
certificate against the full margin. No claim of directed-rounding
certification from the floating-point replay. Do not pool strict and
broad panels, select quantizer parameters post hoc, or treat repeated
anchors as independent trials.
