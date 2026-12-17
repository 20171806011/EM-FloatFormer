# Public provenance fixed before DICHASUS-0157 payload access

Florian Euchner and Marc Gauger, University of Stuttgart,
[CSI Dataset dichasus-015x: Indoor Line of Sight, Lab Room](https://doi.org/10.18419/DARUS-2202),
DaRUS v1.0 (2021), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The [DaRUS record](https://darus.uni-stuttgart.de/api/datasets/:persistentId/?persistentId=doi:10.18419/darus-2202)
and [instrument table](https://dichasus.github.io/datasets/data/dichasus-015x/)
identify separate complete over-the-air robot traversals. Only aggregates,
code and hashes are provided here, not data frames or sensor tracks.

| Role | Official run | File ID / DOI | Records | Nominal s | Bytes | Registered whole MD5, not reverified |
|---|---|---|---:|---:|---:|---|
| Earlier convention debugging only | sixth, 0158 | [68409](https://doi.org/10.18419/DARUS-2202/7) | 13131 | 866.2 | 3448949067 | 8cb7461e3d62da46f02de3f9756ab3ca |
| Sole new session | fifth, 0157 | [68408](https://doi.org/10.18419/DARUS-2202/6) | 14511 | 887.4 | 3811415727 | 23784e763380f3386ab45fef3dde12a4 |

Public metadata list 0152,0153,0154,0155,0157,0158 in run order, each a
different physical pass per the provider. Do not infer run independence
from byte offsets, MD5, time alone, different row numbers or file size.
All share the lab and equipment, and may follow a similar path. Run 5 is
the one new blind target run **for this audit**, conditional on its public
calibration and the use of 0158 for development, not a fresh site/label
firewall against all possible earlier users or calibration leakage.
The initial 8 within-run positions are registration-only, not test.

- Source: https://darus.uni-stuttgart.de/api/access/datafile/68408
- 4x8 array, [geometry 68403](https://doi.org/10.18419/DARUS-2202/1),
  centered at (0,0,1.2)m, broadside -x, spacing 0.118m, carrier
  1.272GHz, width 50MHz. [Offsets](https://dichasus.github.io/datasets/data/dichasus-015x/reftx-offsets-dichasus-015x.json)
  are campaign-level estimates credited to Phillip Stephan, not a
  per-frame independent complex reference or certified run-exclusive fit.
- [Official calibration tutorial](https://dichasus.github.io/tutorials/tutorial/calibration/):
  shift the 1024 subcarriers before applying the carrier and sampling offsets.
- The previous 0158 package manifest digest was
  464246867b20a499636b319a5723058805d562b07518c3c1cf224b7b8f7f9318.
  The unmodified geometry, estimator and isolated worker are frozen by their
  individual hashes along with this preregistration. Time handling, FFT
  order and the dual reference checks are fixed here, not retrofitted.

