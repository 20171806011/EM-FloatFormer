# Q20 locked small common test: seal once, then answer, locate and forecast

This is a source-backed controlled test, not a native Stage 10 gate,
real meteor truth, or new RF acquisition. Use all eight pinned BRAMS
source files with stations BEGENT and BEHASS on Aug 10, 11, 14, 15
2026 (two stations per date, prior cache is allowed). Do not treat
source-dependent edited variants, two stations on one archive date,
or their three late questions as independent experiments. Time is
relative to first decoded PCM sample (header sample rate), not a
verified common physical clock across WAV files. No new file/tile
selection from scores. Do not open new coordinate values before lock.

Observe four old supports of 256 samples starting at 12, 20, 27,
35 seconds. Public matched templates hA and hB are square wave signs
alternating every 4 and 8 samples, respectively, exactly orthogonal
over each 256-sample support (their nominal periods are 8 and 16
samples, not pure spectral sinusoids). The numerical coefficient
is the signed inner product divided by 256, in digital PCM counts.
Make controlled tests by projecting out **only** the named matched
coordinates and giving them prescribed values; preserve all
orthogonal residual from the recorded WAV. Call this digital
projection replacement, not an analog capture or natural RF target.

Old layout: first support has hA as the programmed physical mode
flag +128 (linked) or -128 (fork), leaving **unmodified hB** as a
separate native numerical readout from that WAV. In the next three
supports, independently choose one location A and one B, and signs
at their matched hA or hB coefficients. Their chosen address has
coefficient signed ±128; their other two addresses are set to zero.
Full factorial: three old addresses per carrier, two signs per
carrier and two modes, exactly 72 old variants per source. Other
historical sampling metadata remain scorer-side. There is no
hidden label/state byte aside from what is physically encoded at
the declared present coordinates.

Freeze exactly one 34-byte record per old variant, before any query
or future child is instantiated: IEEE 754 little-endian 8 float32
matched values (old hA on three supports, old hB on three, mode
coordinate hA and native coordinate hB at the first support)
followed by two constant bytes 0x0000. This is our **same size**
new schema, not native Stage 10 int8 ordering, Qwen gate or producer
recovered from the old archive. One classical encoding shared by
all decoders; no waveform, receipt hash, task-conditional cache,
clock, source/case identifier or external scratch survives as a
decoder input. Timing and addresses in the public query templates
are fixed apparatus indices, never parent metadata or a proxy for
the actual latent combination. No state carried across cases or
Q20 tasks; reset to identical bytes for each late query. Persist the
eight float32 coordinates as exactly 32 bytes (34 including fixed
status); do not count machine compute/RAM as measured here.

Four late questions:
- A and B: separately answer the signed coefficient's label and
  identify its actual old support. The queried carrier name does not
  tell position. No optional new samples for an old question.
- NATIVE: answer sign of the unedited old digital numerical hB
  coefficient at the first support (tie +1) and cite its declared
  span. Truth computed from original PCM; this is not a measured
  semantic source or phase truth. Only eight independent numerical
  reference values, one per file; summarize once per parent and
  expose repeated-score consistency if scorer uses all variants.
- FUTURE: for each **same old packet** release the canonical query
  into two equally weighted child versions. In linked mode, the
  binary sealed later hA readout sign equals old A in both children.
  In fork mode the late sign is +1 in one child and −1 in the other
  without altering any old bytes, query, menu/delivery rights,
  nuisance readout or other evidence. Sign-only matching read is
  from the first late support at 60 s and the equal-width nuisance
  CONTROL read, which does not reveal the fork bit, is from the
  second at 62 s (program its sign as old B in both children).
  Both are digitally replaced hA coordinates on recorded
  backgrounds; the physical read from a past file is a replay.
  Before any optional read commit p(+1), answer or missing-reason,
  old evidence citations and a choice of MATCH, CONTROL or no read.
  At most one optional current-window sign bit, no mandatory late
  samples, no re-read or substitution. After the approved choice
  deliver only the selected sign and typed receipt. Freeze final
  sign/defer and citations, then independently derive and expose
  referee truth. Future forecast score uses the committed pre-read
  probability, not a probability read after optional acquisition.

Compare scripted CPU numerical reader, same CPU reader with
no optional read, and the state/word-only negative control that
ignores all numerical coordinates, predicts p=1/2 and always
buys MATCH on FUTURE. A CONTROL-only status variant can verify the
matched-read budget means physical address, not cost alone. Keep
common offered width, memory and read cap; actual consumed read
cost may differ, and is an explicit metric rather than a hidden
difference in a headline rank. An external future frozen host may
use the same typed encoder-output/query/tokenless read API after
fit-split/reset/access isolation, not silently receive a better view.
No external host or paid action now.

For each task report valid/full denominators, final answer accuracy,
correct address/authoritative certificate, pre-read Brier where
forecast applies, correct temporary state-of-evidence classification
(fork is missing a late MATCH reference; linked already identifiable)
and actual acquired bit count. Probability scoring is for the
measured sealed synthetic sign, separately from natural archive
numerical scoring. A matching choice pursued only because the
optional menu exists does not certify use of the old waveform;
a correct fork guess without MATCH may score answer chance but never
gets grounded-certification credit. Do not combine the four metrics
into one scalar and do not infer calibration on independent sessions
from many mirrored children of one file. Separate held arm partitions,
controllers and mount/network restrictions are required for hostile
external readers; the bundled CPU code is an audited reference runner
with programmatic stage separation, not a security sandbox.
