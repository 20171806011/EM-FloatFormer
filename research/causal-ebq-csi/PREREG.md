# Freeze before any CSI/coordinate range retrieval

Inspected only DICHASUS-015x metadata, tutorials, setup, calibration table,
and the first 12-byte TFRecord header. This is a design timestamp by sequence,
not an externally witnessed registration. No development on the payloads.
One natural over-the-air indoor robot session (not 32 acquisitions):
DaRUS 10.18419/DARUS-2202/7, file 68409, dichasus-0158, 13131 records,
3448949067 bytes, 262657 bytes per record expected. No cross-file pairing.
Freeze 8 early registration-only records at 64+128*j, 0<=j<8, and
32 later records at 1024+floor((2*j+1)*(13131-1024)/64), 0<=j<32.
HTTP range only, at most these 40 distinct complete records (10,506,280 B).
If offsets, checksums or input shapes fail, do not replace records.
Calibration: authors' published 015x static CPO/STO JSON, positive sign, k/1024.
Reference data and calibration files must not be confused: the latter is a
best-effort published estimate, not certified independent of the campaign.

Classical pilot, no threshold or branch changes to any prior project gate:
- Blind operator input: just randomly reordered complex 32x1024 CSI snapshots,
  fixed local array geometry and documented calibration. No time, indices,
  cross-record metadata, label, SNR, LiDAR or tachymeter. One frozen array
  of local direction/range estimates, no refits and no prompt-conditioned encoding.
- Full-array spherical matched beam on x<0 floor, azimuth atan2(-y,-x)
  in whole degrees from -89 to +89 and radius 0.30 to 9.00 m at 0.05 m
  steps. Array center (0,0,1.2), columns to -y, rows downward,
  spacing 0.118 m. Average power over all tones via 8 equal frequency
  subbands, steering at midpoint per band. Frequency 1.272 GHz, 50 MHz.
  Also report separate no-CPO/STO run. No frame-wise angle fitting to truth.
- Freeze primary reference as LiDAR XY in the Leica frame. If first six
  valid early paired coordinates already agree to <=0.25 m each, use native
  coordinates. Else fit an orthogonal isometry plus translation (no scale)
  using only these six, not the evaluation points. Require two remaining
  early pairs with max error <=0.35 m; record other finite discrepancies.
  References from the *same serialized example*. No absolute-position
  claims if frame validation fails. Nonfinite Leica entries are missing,
  zeros or repeated positions without support are not evidence of motion.
  Absence of a row label is never a reason to make the predictor abstain.
- Three tasks using separate views of the same LiDAR position oracle:
  1 signed bearing on 32 snapshots, MAE <=15 degrees;
  2 nearer to array center on 16 fixed consecutive pairs (horizontal radius),
    all reported; at least 6 pairs with >=1m separation, >=75% correct on
    those; ties in prediction get no credit;
  3 point to the snapshot of greatest absolute lateral excursion |y| in
    each of 8 successive quartets. At least 3/8 exact and >=6/8 within
    0.75m of the maximum (lowest index for predicted tie). Report regret.
  These are exploratory bench viability rules, not inferential guarantees.
- Report 31 wrong cyclic alignments; time-only monotone rank baselines,
  and a constant bearing baseline. No claim of independent trials/splits.
  Report instrument availability separately. Reference-removal twin:
  signed laboratory lateral registration +/- supplied or withheld, all local
  CSI identical. Balanced twin, sign flips while distance and |y| unchanged.
  This is a designed information control, NOT a second field measurement
  nor a consequence of losing the Leica. Never elevate to a model gate.
If any reference cannot be verified or a pilot condition fails, report
the scoped failure; do not repair using the exposed cases.
