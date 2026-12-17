# Pre-run definition: masked-reference wire canary

Reuse the 56 hard cross-path DCxx trials from the earlier published
hallway result without changing their selection. This is a replay
interface test, not a fresh propagation holdout. Construct eight signed
readout coordinates (two arrays, four contiguous 16-tone bands):
sum of per-tone magnitudes of anchor inner products to the first
candidate minus the corresponding sum for the second. No fitted
parameters or margins chosen using outcomes.

For each trial cross both candidate orders and both reference
polarities, giving a complete 2×2 counterfactual. A recording-dependent
margin is representable as the eight float32 coordinates of a 34-byte
record. Old reference is one sign bit (encoded in a status byte),
while a second byte flags whether each modality is present. Only the
late packet gets the coordinates; only the old packet gets polarity.
The final scoring adapter can see both; never give source IDs, true
labels, filenames or grouping identifiers to a model.

Measure agreement with the original unmasked readout and separately
with actual nearer-candidate ordering. Test complete, reference-only,
coordinates-only, all-erased, candidate-swapped coordinates without a
changed label, and wrong-reference conditions. Audit exact matched
wire collisions for missing modalities. For null controls score a fixed
first choice; separately report strict parser abstentions. If a float32
sum ties, count as abstention and give it no classification credit.
Expected: both information sources are required for the readout target;
the underlying physical score may still fail. No host model is part
of this run.
