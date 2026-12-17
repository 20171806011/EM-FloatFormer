# Civilian source and exposure screen

This is an **admission log**, not a negative result on recorded samples. No archive
listed below was downloaded or opened for measurements. The public landing
pages were inspected; all three label the record CC BY 4.0. The decisions are
engineering inferences from those records, not claims that the data cannot be
repurposed or that no suitable dataset exists.

| Source | Useful published information | Missing here before admission |
|---|---|---|
| [Badger & Kim, Zenodo 4603987](https://zenodo.org/records/4603987) | SDR SigMF; explicit noise and receiver-DC classes; one 183.5 GB archive | No independently verified small continuous idle recording with source/session split and prior-exposure record. A noise label alone does not identify an unused independent recording unit. |
| [Zenodo 10811147, multi-RAT](https://zenodo.org/records/10811147) | Measured I/Q classes, including noise, 7,500 examples per class in each cluster; 1.2 GB archive | Neither 8,192 uninterrupted idle samples per independent unit nor clean development/confirmation separation established. Do not concatenate example crops. |
| [LoRaIQ, Zenodo 17708397](https://zenodo.org/records/17708397) | SigMF observations per LoRa frame across four radio heads, timestamps and transmission metadata; 49.7 GB I/Q archive | A frame crop is not an unwindowed continuous stream with independently certified absent-template controls. No matched 769-chip pilot law here; reception views can share the same emission. |

A fully recorded test would need permission, I/Q datatype and clock, independent
source/split and prior-exposure audit, unwindowed page boundaries, immutable
reference and scoring provenance, and timing truth independent of the detector.
A mixed test needs a similarly vetted continuous receiver background and a
separately declared injection and noise protocol. Neither a reference created
from a selected event nor an unknown quiet segment earns an absence label.
The original Linux G2 path and approved encoder assets are not present in this
execution workspace. Availability of any one of these ingredients alone does not
clear the others. See the public external packet contract for a future run;
no private data, previous blind material, reserved set or fitted model was used.
