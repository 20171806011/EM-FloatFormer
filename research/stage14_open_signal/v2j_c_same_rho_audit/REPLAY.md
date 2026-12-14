# Reuse the public reader without private data

Use stock Python 3.12; no third-party package, model, network or GPU. The full interface accepts the **literal unchanged main packet** then **one derived reference bank at a time**. It does not itself generate the bank or load G2.

```sh
sha256sum -c SHA256SUMS
python3.12 -I -B -S test_reader.py
python3.12 -I -B -S old_collision.py "$FROZEN_OLD_READER" | cmp - ANALYTIC_OLD.json
```

The archived old script can be retrieved from [e3061538's exact public_decoder.py](https://github.com/20171806011/EM-FloatFormer/blob/e30615383ce90bc692af099716d6982b964b34f2/research/stage14_open_signal/v2j_c_late_physical_pilot_blind/public_decoder.py), SHA256 6b9b7e4c262aa7b8d5f91e2a4d16df14c29fae256c23ac9ad3056da8b4758252. The arithmetic fixture and six old byte-equivalent replies only prove the scalar collapse. The new public synthetic test constructs artificial feature rows and an artificial bank; it is not the real Linux G2 or a blind replication.

## New binary protocol

1. Spawn a new `python3.12 -I -B -S content_decoder.py`; connect separate stdin/stdout pipes.
2. Write exactly 593,920 bytes, 116 contiguous rows × 2,560 little-endian BF16 words, no header or filename. Flush and wait for `READY` followed by LF.
3. Later, for each request, write exactly 1,310,720 bytes (256 rows × 2,560 little-endian BF16), no JSON wrapper, no capture metadata, no pilot name or position. Each row corresponds only to public relative phase/sign order: rows 0…127 are plus and rows 128…255 are minus, with ascending cyclic shift within each block. Do not send a future request before the prior single JSON response. EOF ends the session.
4. Interpret `ANSWERED` as half-open `grid` and `sample` intervals with distance/decision/shift margins, or `UNKNOWN` with a reason; protocol errors yield `REJECTED` and nonzero. A syntactically valid nonconforming bank still has no scientific authority. Actual experiment used two fresh Linux syscall-restricted children for both orders; the public script’s Python audit hook alone is not an equivalent OS guarantee.

## What the reference-only process did

Input was just one late external 769-sample complex64 LE reference (6,152 B). Canonicalize a nonzero periodic unit BPSK reference up to scalar phase, project all 128 shifts of both signs with the frozen approved G2 raw lane, one scale. Four length-8,192 reference-only pseudo-pages supply 256 contiguous raw rows; byte-represented BF16 banks are transferred to the readout. A calibration reference-only page before requests verified the direct raw projection and first 64 rows of the pinned full path matched byte-for-byte. The synthetic calibration is not another encoding of any original capture. Cached bank reuse is explicit and an additional separate compiler pass checks gauge-equivalent A′ with a genuinely cold render. The physical raw-reference bytes, cache, trusted compiler assets and resulting bank transport are real **additional** resources, not zero-cost side information.

A working real bank requires the authorized fixed Linux G2 projection and its exact environment, not arbitrary row embeddings. [Source digests](SOURCE_SIGNATURES.json) identify the trusted local generator, raw scorer, true G2 producer and reference compiler, with public reader shipped unchanged. The hidden salt, original captures, literal prefixes, derived banks, model parameters, private source-root paths, and individual coordinates have not been published. This archive is sufficient for a public synthetic ABI replay and verification of reviewed results, not for recovering or reproducing the exact hidden inputs.
