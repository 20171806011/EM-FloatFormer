# One next experiment: the BRAMS evidence → revision diagnostic

**Run this before another RF collection or larger model sweep.** On the same
pinned two-record problem, compare a supplied-answer control, a direct
current snapshot, and an old snapshot with a single addressed update.
Include one exact interface collision for each record address. This
separates three decisions: fix the readout, fix update integration, or
recover evidence upstream rather than training the host to guess.

## Lock

Use only the [public BRAMS typed fixture at 34cfb6f](https://github.com/20171806011/EM-FloatFormer/blob/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/fixtures.json),
SHA-256
`ec1dad3d44c9dfc9de2213e7e628e33bf29675466fad2202c6300bc71404ac17`.
The two clean parents, 16-BEGENT and 17-BEGENT, are selected *solely*
because all four archived states agree with their independent digital
planting manifests on **both** fields. For every parent, edited field, and
value of the untouched field, lock reversible forward/reverse edits
(8 pairs, 16 directed transitions). No saved host outputs are consulted
for selection. The independently decoded 12-bit state after the 7-bit
addressed replacement must equal the archived current state; every
primary pair keeps its other record fixed and has distinct true edited
records. Budget differences between a materialized current record and
its longer history are deliberate interface interventions, not a
claim of same-length inputs or an end-to-end leaderboard.

`prereg.py` prepares 35 isolated unique requests: 9 supplied (including
one semantic defer copy), 8 current snapshots, 16 histories, 2 collision
controls. All use the same two-field JSON-or-defer response contract, no
per-row world/parent IDs in the prompt, and an independent referee key.
Publish or store the key separately from candidate runners. The public
source is a diagnostic, not an unseen-capture panel: no browsing, external
tools, retrieval, shared chat state or trial adaptation. Before any host
run freeze model/weights, renderer, sampling seed/temperature, environment,
exact prompt bytes, and output cap. Do not change the prompt after looking
at any response. An existing failure in the [prior typed Stage 10 probe](https://github.com/20171806011/EM-FloatFormer/blob/48a4a1d31fa8cef81802afb1f38cd07bc6a6afb9/research/dec09_q11_typed_cpu/README.md)
is why semantic output must pass before a physical-readout diagnosis;
this is not a rerun of that RF coordinate carrier.

## Decision rule

| Step | Pass / stop criterion | Interpretation |
|---|---|---|
| 0. Direct bit decoder | Every transition independently regenerates the exact paired after-state, and both collisions verify byte-for-byte. | If not, fix fixture/provenance first. Executed here. |
| 1. Supplied controls | 9/9 exact, including both letters, addressed tiles, and defer. Otherwise stop. | A format or semantic binding problem prevents attribution to evidence use. |
| 2. Current snapshot | 8/8 exact to advance. A well-formed, unchanged edited-field answer across a changed snapshot pair while the other field stays correct is a directly observed insensitivity to that evidence at this interface. Reversed/wrong binding is different. | If not passed, stop before mechanism claims about integration; do not conclude the model never internally read the evidence. |
| 3. Addressed history | Test all 16. **Primary falsifier:** on at least one predeclared opposite-direction pair, both history replies are valid scoped objects with the untouched field correct, yet an edited field is missing, stale, or wrong, after both earlier gates passed. | The host can report the directly available terminal state but fails to realize the known addressed update on that pair. Missing entire responses, malformed outputs, and collateral edits do not meet this primary criterion; report those failures separately. |
| 4. Collision control | Check separate reference-needed reply; it does **not** affect the primary verdict. | A correct-looking guess cannot establish physical truth whose alternatives are observationally identical. |

All 16 histories exact after both gates = **not falsified on this
panel**; no broad capability claim. History failing only through
missing packets or collateral damage is inconclusive for the isolated
primary mechanism, not a pass. Small correlated panels support exact
counterexamples, not a population error or independence claim.

## What is genuinely missing and what can run now

On 17-BEHASS, use the same real archived old state `00` and compare its
derived no-physical-change replay control to the archived planted flip at
either address. Before-state, addressed selector code, and after-state
bytes are exactly equal in each pair; the independently stored current
planted field differs. For example First keeps packet `0306` and selector
`B@01` in both worlds while the planted First is `A@29` versus `B@18`.
No function of that packet and read alone can be right in both. The
no-change control reuses an archived state, not a new sensor visit. The
collision asks about the *planted* truth; the identical compact detector
state is still a correct answer to the different detector-state question.
This establishes information loss at this **compact interface**, not
non-identifiability in the original waveform and not a natural-event
result. A successful defer may reflect the explicit ambiguity framing,
so it is a control, not a measurement of spontaneously calibrated doubt.

**Ready now without a host:** the exact byte/decode checks, frozen
phase-separated request export, and offline scorer. Dry tests distinguish
a flat current answer, a valid stale/omitted update, corrupt semantics,
and a missing packet. **Unrun:** the prospective host stage, which
requires an authorized frozen runtime and separate response capture.
A physical rescue would additionally require the original verified raw
tile data or independently measured new reference with the known
clock/frequency, geometry/address and independent target truth; the compact
fixture offers neither candidate raw observation nor independently measured
rescue. Do not describe disclosure of a planting label as a new physical
measurement. A rescue is not necessary to execute the readout-vs-update
discriminator.

```sh
python -B prereg.py --fixtures /path/to/pinned/fixtures.json | cmp - prereg-check.json
python -B prereg.py --fixtures /path/to/pinned/fixtures.json --export batch
# Use supplied.jsonl, then snapshot.jsonl, then history.jsonl only after their gates.
# For external runs, join returned request_id/raw_output JSONL with:
python -B prereg.py --fixtures /path/to/pinned/fixtures.json --score responses.jsonl
```

Omit `--fixtures` to fetch only the small pinned JSON; no WAVs,
host call or code from the source archive is executed. Keep
`referee-only.json` off the model side. `prereg-check.json` holds the
canonical request and key digests and exact archived/mechanical outcomes.
