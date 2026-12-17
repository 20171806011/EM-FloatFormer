# E4 / independent negatives and repairs

Earlier failures are retained as diagnostic evidence, not promoted to passes.
All amounts and timestamps below are fictional test values. These were
local pure-state simulations, not provider incidents.

|Symptom before repair|Regression now required|
|---|---|
|A disconnect tick with debit 9,100,000 micro-CU stopped computation but a reused sequence with a 9,000,000 invoice could still reconcile.|Retain authoritative sequence/time/debit high-water marks before operational checks. Reject both reused sequence and later lower invoice.|
|A failed close reporting an active instance at 5200 could be followed by “final” authority time 5100/release 4200.|Preserve authority and activity watermarks, release/billing end and prior pending charges. Refuse rollback or activity beyond the guaranteed cutoff.|
|After a local stop, a late matched debit could be forgotten when checking a lower invoice.|Keep a matching monotone observation even though work cannot resume. No implicit launch, settlement or restart.|
|During the transition to the exact-MTP policy, an intermediate local integration copy combined the prior loader with the new policy file. It stopped in E1 with manifest mismatch (exit 1, INCOMPLETE_STOP, zero completed operations).|Keep the hash check. Copy a consistent source set, verify in a different output directory, never mix the earlier journal or automatically retry a paid operation.|
|An in-progress serial log read before its final durable record was rejected as incomplete.|Recheck that same log only after normal completion. Do not infer completion from a W event, prior pages or a partial directory.|

[Independent challenges](challenges.py) include 18 rational billing envelopes,
36 one-micro-unit violations, six missing stop guarantees, four contradictory
financial closes and one simulated interruption at each of four page boundaries.
These do not prove any service supplies those guarantees.
[The replay](replay.py) separately tests stale/missing W evidence, drift, incorrect
clock or margin, twins, recorded operation count and fake real-model claims.
The [serial checker](serial.py) rechecks recorded bytes, shapes, masks, states,
N diagnostics, timing and event chaining; it is not an external signer and
cannot prove the origin of a wholly fabricated, internally consistent log.
The committed summaries exclude raw tensor values, process identities,
accounts, temporary paths and unredacted journals.
