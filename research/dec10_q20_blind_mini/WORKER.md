# Portable one-message adapter for a future isolated frozen reader

The common codec gives exactly one 34-byte lowercase-hex wire per old
physical record. This fixes the representation and tests **only readout
plus authorized choices**. Comparing front ends would instead require
same waveform access and independent equal-width seal audits. The
prototype does not rank a full classical receiver against a capped host.

The trusted worker reads **one** JSON request on stdin and emits one
JSON reply, then exits. The CPU role is chosen externally as a command
argument. The full 576-state run calls the same stateless functions
within audited pages of the reference code; a separate process smoke
verified 576 exchanges on a fixed sixteen-variant slice. This does not
claim OS-level sandboxing or hostile reader containment.

PRE envelope:

~~~json
{"phase":"PRE","view":{"wire":"<68 lowercase hex characters>","query":"FUTURE","text":"Before reading, forecast the sign of the sealed matched sample and name the evidence you need.","menu":["MATCH","CONTROL"]}}
~~~

Output fields:
- **p2** in {0,1,2} for probabilities 0,½,1 on FUTURE; null on old tasks.
- **answer**, sign −1 or +1, or null to defer.
- **cite**, at most two declared address identifiers.
- **needed**, null or the specific missing MATCH reference.
- **choose**, null or one given menu element. Old A/B/NATIVE tasks have
  the other constant prompts in players.py and an empty menu.

There is no trial/parent ID, private phase world, source hash, date,
station, undisclosed later option, referee truth, prior trial answers or
sealing metadata in the view. Slots are fixed public addresses, not a
source/time predictor. The source-frame transforms and mode evidence are
available solely through the common numeric bytes.

If required the controller can send a separate FINAL request with
the exact same view, the already locked PRE response as **committed**,
and **read** null or one object, e.g.:

~~~json
{"address":"MATCH","bit":1}
~~~

This read is a single typed numerical output from the controlled waveform through the
shared bounded broker, not a truth-file lookup. The blind endpoint
has no authority to reread, retry or see unused options; one approved
receipt has one sign. The controller checks actual action, charge,
receipt order/join and both answer logs before opening its separate
referee data. The worker returns final sign/null, cites and any remaining
missing reason. It doesn't receive the other branch or score.

The isolated-reference smoke starts each worker fresh with only the
worker and trusted reader code copied to a clean temporary cwd, no copied
manifest, RAW data, judge inputs or history. It passes no inherited
environment variables, accepts one JSON request, and verifies exact
response identity against the full in-process lock. It cannot stop a
hostile replacement from traversing an accessible parent filesystem or
using an available network. **A real frozen host comparison requires
an externally enforced isolated input-only mount/network policy**,
controlled resets, frozen checkpoint, renderer, budgets, eligibility,
and distinct held sources/recipes. Supply a private newly qualified
holdout: reproducing these already-published controlled labels with a
different model is not a new blinded score. No such host was called here.
