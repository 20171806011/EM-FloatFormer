# Native Stage 10 matched-readout readiness: a one-byte controlled contrast

**A useful bridge is ready; the real-record gate is not.** An archived
accepted-shape Stage 10 development packet admits a verified
synthetic preimage. Using the actual frozen CSI U5 function, native
34-byte codec, and native physical A3 oracle, re-encode the complete
archived packet exactly and create two paired contrasts where **only
byte 2 in the old window changes**. The entire safe window and both
public status bytes remain identical. This tests the right native
representation, not a separately phrased language-host benchmark.

It is **not** a recovered upstream waveform, original Qwen packet
producer, or proven intervention on the archived acquisition. The
controlled fallback is deliberately chosen below and was not
inferred from original source metadata. No native host was called;
the Stage 10 verdict remains `GATE1_STOP`.

## Pin and selection

Checked current repository refs before preparation: `main`
`26174d029899674a6e0844bcbc3f8ab0b060073e`, native
`research/stage10-obs-to-operator-v2`
`ea02fff70b1fe4009ba41ff39dd7fbd5619601ca`, preceding
[archive overlap audit](https://github.com/20171806011/EM-FloatFormer/blob/4de215cb4fa461aedec3ce6b8e84b3edea78d9f0/research/dec09_q11_stage10_archive/README.md)
`4de215cb4fa461aedec3ce6b8e84b3edea78d9f0`.
That earlier pilot used a synthetic equal-old/safe scalar mode
`1f3f`. It does not stand in for accepted native **shape** mode.
Here the replay uses only the 256 declared
[public dev atomic input rows](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/qwen/blind_inputs/dev_atomic.jsonl).
No sealed/recheck/Gate 2 row or previous host output was used.
There are 24 dev rows with accepted shape bundle `1f2c`. Among all
rows, `dev_atomic_0231` is the unique P1-carrier parent for the
declared selection rule: native `1f2c`, anchored nonidentical
old/safe windows, reflect old e1 across its safe value to change
exactly one old real byte, pass both 0.12 threshold margins,
leave an eligible nuisance reflect on old e2, and match the
published coordinate box. The parent is from development data,
not a fresh independent test sample.

Freeze the following native P1 query on every constructed input,
separate from the source row's original archival prompt:

> On the old window, test whether P=1.00e1 gives normalized amplitude >= 1.00.

The signed old e1 integer coordinates are `(-18,1)`, reflected
old e1 `(54,1)`, and safe e1 fixed at `(18,1)`, all scaled by
1/32. Independent integer comparisons give **LO→HI**; the old
amplitudes are 0.5633674→1.6877893, and the safe amplitude is
always 0.5633674. In both nuisance contexts the targeted pair
changes byte 2 only. The nuisance-only reflection changes old
e2 from `(4,14)` to `(-8,16)`, bytes 4 and 5 only, and keeps the
oracle answer. Thus a readout of the safe vector or the flags
alone has identical evidence on all four rows and cannot explain
the high/low flip. The existing native parser and numerical
kernel agree with independent A3 truth on all four cases.

## Why this is a gate-produced packet, not flag surgery

Let \(W\) be the exact dyadic old vector and \(S\) the fixed safe
vector decoded from the parent. Take pilot observations \(x=y=(3,4)\),
prior gain 1, ridge 0, cone threshold 1 and pilot bound \(B_A=0\).
Build a controlled fallback \(b_E=5S-4W\) and fix
\(B_E=\|S-W\|\) to the same value for the whole four-row panel.
The [frozen CSI U5 core](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/csi/predictor.py)
is run with this input, never the model harness. It computes
\(c_0=c_\lambda=1\), \(Q=0\), \(p=W\), \(D=B_E\), and
\(d=\|W-b_E\|=5B_E\). The certified \(\alpha=1-D/d=4/5\) produces
\[
 \widehat C=b_E+\alpha(p-b_E)=S .
\]
Reflect a chosen old coordinate around its safe value,
\(W_j\mapsto 2S_j-W_j\). It negates that coordinate's displacement
from \(S\) without changing \(\|S-W\|\); the corresponding new
fallback value follows the declared rule. Both reflections commute
and retain \(D,d,\alpha\). Thus neither status-byte equality nor
safe-byte equality is post hoc copying.

CPU replay on all four rows checked:

- **All eight public flags** independently derived and decoded:
  old/new valid, cone pass, residual pass, accepted; no fallback,
  low-anchor or reserved bit. Both prequant anchor magnitudes
  are exactly 1; shape really changes (old is not safe).
  Native shape mode 2 plus alpha level 12 yields exactly `1f2c`.
- **Pilot and source/warp bounds:** pilot norm 5 > cone 1,
  \(B_A=0\) and actual pilot residual exactly zero, finite
  \(B_E=D\approx3.73356\), \(d\approx18.66779\).
  The constructed hidden target is \(C=W+e_4/64\), so true target
  warp \(1/64\) lies within \(B_E\). Its measured-by-replay
  squared-loss difference \(-334.859375\) satisfies the core's
  certified upper bound \(-223.03125\).
  The pilot bound has **zero perturbation slack** here; the
  construction is exact, not a robustness claim about noisy hardware.
- **Wire and prequant checks:** no int8 clipping, both floating
  quotients meet the published 3.2 box (maximum complex magnitude
  2.23716), exact signed real/imag encode/decode, unquantized
  and wire truth agree and satisfy the published threshold margin.
  The latent fallback reaches magnitude ≈11.1; it is
  **not** the serialized old or safe vector and is not asserted to
  be calibrated for the original device. The original 34-byte
  development packet is reproduced bit-for-bit for the base.
- **Native controls:** matched old-only P1, matched nuisance-only
  changes, all 16 safe bytes identical, all visible status held,
  and no substitute host. Separate fixture/referee key exported.

## What still blocks a physically sourced blind pair

The [native public manifest](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/qwen/blind_inputs/PUBLIC_MANIFEST.json)
pins byte rows and thresholds. The native reader loads
`packet_hex` and a query; the dev rows have no source
hash or capture-window mapping. The separate CSI and SDR emit
manifest inventories supply no declared join to the Qwen record IDs.
This bounded audit does not say that no additional private/source
artifacts exist. Equality of packed flags cannot itself be taken as
proof of how they arose on an acquisition.

Minimal real pairing evidence is a source-linked pair (or one
logged upstream controlled intervention) with recording hash,
session and old/new window positions, sample clock and eight-mode/
anchor definition, independent query truth, and an authenticated
native shape-producer preimage or generator/seed plus its actual
gate configuration. Replay both members through that producer to
verify all visible flags, physical change and nuisance scope;
separately seal the scorer and inputs. This could use already
captured data if such sidecars exist. A new blind host protocol
would require independent authorization and a frozen native runtime.
This package does **not** unlock the [original stopped gate](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/verdict/README.md).

## Reproduce

```sh
python -B readiness.py --download --export fixture | cmp - readiness-check.json
# Or provide the same verified public source files via --input /path/to/stage10.
lean --version   # 4.19.0 used
lean ShapeContrast.lean | cmp - lean-axioms.txt
```

Use Python/NumPy, no Torch or trained runner. The script hash-pins
nine small public files and executes only the selected CSI function,
common codec, and non-neural A3. It never executes the native
model bridge or runner, opens no sealed outcomes, and downloads no I/Q.
Eight Lean declarations check integer reflection/scale/threshold
arithmetic; continuous U5 and numeric codec checks are separately
reported by the frozen-code CPU replay, not a new full formalization.
