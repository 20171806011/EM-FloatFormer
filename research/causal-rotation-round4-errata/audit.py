"""Exercise exact metrics on every admissible stationary width-three table."""
import contextlib
import hashlib
import io
import json

with contextlib.redirect_stdout(io.StringIO()) as transcript:
    import clock_holdout_corrected as exact

frozen = hashlib.sha256(transcript.getvalue().encode()).hexdigest()
assert frozen == "eccf91c40961b3942af1bfc52741fc4af8cf13cf3ce47d2acd40f4f84f4b7b06"

def reachable_layers(table):
    layers = [{0}]
    for _ in range(3):
        layers.append({table[2 * state + x] for state in layers[-1] for x in range(2)})
    return layers

affected = []
accepted = 0
for table in exact.product(range(3), repeat=6):
    result = exact.hit((table,), True, exact.a)
    if result is None:
        continue
    accepted += 1
    layers = reachable_layers(table)
    fixed = [max(map(len, layers)), len(set.union(*layers))]
    old = [max(len(layer | {0}) for layer in layers), fixed[1]]
    assert result == fixed
    if fixed != old:
        affected.append(dict(table=table, layers=[sorted(l) for l in layers], old=old, fixed=fixed))
assert accepted == 64 and len(affected) == 4
assert next(x for x in affected if x["table"] == (1, 1, 1, 2, 2, 1))["fixed"] == [2, 3]
print(json.dumps(dict(accepted=accepted, affected=affected, predictions=json.loads(transcript.getvalue())["observed"],
                      frozen_stdout_sha256=frozen), indent=2))
