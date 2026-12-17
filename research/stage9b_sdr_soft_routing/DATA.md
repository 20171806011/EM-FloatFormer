# Stage 9B SDR Data Provenance

All 30 raw SDR corpus files are verified locally before running `routing_engine.py` via `--data-cache` or `EMFF_DATA_CACHE` against the pinned byte sizes and SHA-256 digests in `../stage9a/inputs.json` (read-only). No raw binary IQ datasets or local machine paths are committed to Git.

| Corpus | Role in Stage 9B | Public Source | Relative Layout under `DATA_CACHE` |
| --- | --- | --- | --- |
| `CTTC_X310` (9 QPSK captures + `source_QPSK.dat`) | Arm 1 Natural Main Panel + Arm 2 high-SNR IQ & `file_1.dat` silent-prefix noise pools | [Zenodo 4895133](https://doi.org/10.5281/zenodo.4895133) | `cttc/work/data/<capture_id>/{file_1.dat,file_2.dat,config.txt}`, `cttc/work/sources/source_QPSK.dat` |
| `PLUTO_850` (`QPSKlink.mat`) | Arm 1 Upper-Bound Sanity Control | [Mendeley Data v1](https://doi.org/10.17632/k72b4pnc5g.1) | `pluto/QPSKlink.mat` |
| `OFDM_435` (`ofdm_valset_4_8_sdr.pth`) | Arm 1 Frequency-Domain Control Only | [sdr_ofdm_dataset_v1](https://github.com/rikluost/sdr_ofdm_dataset_v1/tree/6f9821d6390d212884fea3d6621267ebe70c7246) | `ofdm/ofdm_valset_4_8_sdr.pth` |

All relative Markdown links inside `research/stage9b_sdr_soft_routing/` resolve within the repository, and `../stage9a/` remains strictly unmodified (`audit.py` passes unchanged).
