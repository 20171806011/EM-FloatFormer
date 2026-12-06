# Lock: spectral detail beyond broadband change

Use runs 0d51/52/53 (previously viewed) exclusively to fit. Hold out new
runs 0d54 and 0d56, same published DICHASUS room/setup. Fixed 16 MiB
byte quartile slices, first 60 CRC-valid complete sequential records,
sort by official timestamp and segment into nonoverlapping four-frame
blocks, per prior cross-view test. Aggregate the raw 1024 CSI coefficient
indices into four contiguous 256-index groups. Use per-array average
power, log dB. Center the four band dB values by their mean per frame:
the primary target is the centered window-side shape difference between
last two and first two timestamps. This removes a uniform dB change
from the target, not every effect of power/noise. Group indices are raw
ordering, not assertions of physical subcarrier frequency.

Compare (1) predict no shape change, (2) fitted old-context forecast from
both arrays' initial two centered band vectors (two-frame means), (3) add
only the wall-side broadband change, (4) add the wall-side four centered
band differences, and (5) same full arm with the wall-side future-change
features offset one block within slice. Old context remains fixed in the
offset control. Fixed ridge 0.10 on training-standardized features, no
test tuning, mean square error of centered dB differences by run and
slice. Whole-band target and its baseline are a separate diagnostic,
not substituted for the primary shape target. The test is sparse replay,
with sealed test target bands, not whole-device generalization.
