# Diagnostic, not a rescue

The frozen implementation assumed native subcarriers were ordered from the
lowest to highest frequency. This was wrong. After the primary clock abort
and after viewing the unshifted LiDAR-only diagnostics, the official tutorial
was rechecked. Its parser FFT-shifts the 1024 bins *before* calibration.
See https://dichasus.github.io/tutorials/tutorial/calibration/ ,
record_parse_function and apply_calibration. The supplementary diagnostic
will do precisely this deterministic 512-bin permutation at ingress, once.
Preserve all 8+32 roles, original order within the evaluator, queries,
calibration sign, steerers, readouts, labels, timing and raw power controls.
Report both arms, no model selection, no registration, no gate, no retuning.
Keep the published eligibility and sampling failure even if diagnostics improve.
This addendum is a sequence record, not an external timestamp.
