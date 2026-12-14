# What must calibration certify before a second read is useful?

Two finite-model results address different parts of this question. Neither
uses physical recordings, and neither is a general multi-round theorem.

- [Independent-reset design](calibration-reset/README.md): when session
  prevalence varies, a full two-read table without an independent reset
  may agree with mechanisms on opposite sides of the feedback switch.
  The proposed randomized reset test controls wrong declarations even
  when it abstains. Its sample cap and power require the documented
  reset law, stable reuse parameter, and minimum diversity condition.
  Replay uses exact binomial arithmetic; the model and proof scope
  are documented separately from the 40 named Lean results.
- [Robust switch](robust-switch/README.md): two law families with the
  same single-read marginals and the same separate persistence ranges
  can require zero old bits versus all m bits at a pointwise error cap
  of 18%. In the first family the critical mean acquisition allowance
  is 8243/6300, with a hard cap of two. A worst-case law can lie strictly
  inside the admissible path; checking only endpoints is not sufficient.
  The exact planner addresses rational finite inputs and its stated path
  families, not arbitrary physical interpolation. The package includes
  104 named Lean statements/helpers and separate exact CPU checks.

The scalar reset rule applies to its radial reuse model. It is not an
independent certification of the more general joint uncertainty set used
by the robust controller. Count separately the calibration sessions,
acquisitions during inference, and retained memory.
