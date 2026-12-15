# Package status

- [Codex bundle](codex-source-replays): 188 files, nine groups, original public-version proof sources, checkers, inputs and reference outputs, including restricted failure cases. The root entry point is `python3 -I -B replay.py --integrity`; `--certificates` additionally runs the deterministic checkers, and `--full` adds the first round's CPU tests.
- [Downloadable ZIP](EMF_IQ_public_source_replays_20261215.zip), SHA-256 `03eb28fc1100ed6ef70dea44ad4bfdc1c2d039e0ed38258303bce1676c1e26a1`. Contents match the extracted source directory.
- [Independent replay](independent) and [11-bit receiver controls](receiver-controls) were prepared separately and remain in this archive. General (11,5) is unresolved; restricted LP and adjacency witnesses are not an actual code or global impossibility proof.
- Private native V42 input/output banks, checkpoints, weights and account metadata are not part of the public archive. The public V42/V43 aggregate results and available replays are in sibling directories.
