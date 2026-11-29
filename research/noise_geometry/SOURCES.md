# Provenance and source checks

- Task baseline, fetched and verified before any edits:
  `98c632edf5acfbc3aa2d26cfd4f6333ff34bbe9b`, tree
  `dbb19036537ec17df8733d7acec6b16fba6cde70`.
  Read `docs/LONG_TERM_RESEARCH_PLAN.md` and
  `research/probe_backtracking/NEXT_TASK.md`, THEOREM.md, LOWER.md, the Lean
  components and actual physical feedback controller. Earlier A2/7/8 and
  the exact 54-call fixture were inherited, not redone or optimized.
- The user supplied the localized plateau model, finite two-read comparison,
  width-slice KL/covering route and flat-amplitude suggestion. They were
  independently checked. The single fixed product source over (x,b,h),
  continuous full-volume b, and explicit two-call risk/noise extension in
  LOCALITY.md are this stage's additional construction.
- The finite-rank replacement is an independent derivation using elementary
  maximal-volume coordinates and Gaussian experiment comparison. The Gaussian
  prior covariance no-gain argument is classical; no general novelty claim.
- Primary background, checked online 2026-11-29: MIT 6.441 (2016),
  [Chapter 17, constrained Gaussian channels](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/24fb44b6a101e847c32ffe38bbeeea6e_MIT6_441S16_chapter_17.pdf),
  [Chapter 21, feedback](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/a5ff16d929efde1d8313e12e372aa94b_MIT6_441S16_chapter_21.pdf).
  The application to history-conditioned bounded ternary means is explicitly
  derived, not assumed to be iid channel inputs. No third-party search snippet
  or new unpinned information-theory library was imported into the Lean build.
- Actual pinned Mathlib sources: Gaussian/Real.lean for Gaussian maps,
  convolution, MGF and variance; Determinant/Basic.lean for replacing a row by
  a linear combination; SmoothTransition.lean for the actual plateau and
  expNegInvGlue smoothness; GiryMonad.lean for measure-valued recursion.
  Pin and dependency versions are in the complete build logs.
