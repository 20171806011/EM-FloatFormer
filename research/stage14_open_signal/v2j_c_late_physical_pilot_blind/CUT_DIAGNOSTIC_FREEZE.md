# Post-seal diagnostic cuts (not a decoder, not a full encode)

The selected cut probe is **the first heldout twin according to the single
committed generator invocation**, chosen before opening heldout outcomes.
Use the same hidden salt and locked generator to reconstruct that exact pair;
verify both raw SHA commitments against the prior input manifest. This is no
redraw, no additional case selection and no repeated full116 encode.

Render only authenticated G2 `power_only` and `metadata_only` cut paths.
Record direct whole final BF16 byte equality or difference, public learned
encoder and W call counts (must all be zero for the cuts), same dense mask
and default metadata, and pointwise raw-power equality. The side references
and raw controls provide distinct target identities where independently
resolved. A true cut collision is scoped to the particular cut. A byte
difference does not by itself prove a usable readout; it prevents claiming
point-power-matched twins are matched at the actual power-cut interface.
Do not send cut data, raw waveforms, seed, or test outputs to the heldout
decoder or development. Publish only an aggregate case-free diagnostic.
