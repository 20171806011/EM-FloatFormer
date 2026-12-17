"""Trusted, typed CPU reader. Receives only chronological whitelisted lines."""
import json
import sys

POLICIES = ("scoped", "transaction", "carry")

class Reader:
    def __init__(self, policy, byte):
        assert policy in POLICIES and type(byte) is int and 0 <= byte < 16
        self.policy = policy
        self.signs = tuple(1 if byte & (1 << s) else -1 for s in (0, 1))
        self.addresses = tuple(2*s + ((byte >> (s+2)) & 1) for s in (0, 1))
        self.slots = {}

    def complete(self):
        v = max((v for v in (1, 2) if all((v, s) in self.slots for s in (0, 1))),
                default=0)
        l, r = (self.signs[s] * self.slots.get((v, s), 1) for s in (0, 1))
        return [v, l, r, l*r]

    def forecast(self, v, deps):
        missing = [[v, s] for s in deps if (v, s) not in self.slots]
        if self.policy == "transaction" and any((v, s) not in self.slots for s in (0, 1)):
            waiting = [[v, s] for s in (0, 1) if (v, s) not in self.slots]
            return [1, None, [self.addresses[s] for s in deps],
                    [[v, s] for s in deps if (v, s) in self.slots], waiting]
        if missing and self.policy != "carry":
            return [1, None, [self.addresses[s] for s in deps],
                    [[v, s] for s in deps if (v, s) in self.slots], missing]
        y = 1
        refs = []
        for s in deps:
            used = max((u for u in range(1, v+1) if (u, s) in self.slots), default=0)
            y *= self.signs[s] * self.slots.get((used, s), 1)
            refs.append([used, s])
        return [y + 1, y, [self.addresses[s] for s in deps], refs, []]

    def answer(self, event):
        old_current = self.complete()
        if event is not None:
            v, s, t = event
            assert v in (1, 2) and s in (0, 1) and t in (-1, 1)
            assert (v, s) not in self.slots
            self.slots[v, s] = t
        new_current = self.complete()
        # Index 0 in the patch is the current *version* field. Old facts are
        # outside the patch namespace and are returned on every checkpoint.
        patch = [[i, q] for i, (p, q) in enumerate(zip(old_current, new_current)) if p != q]
        late = [self.forecast(v, deps) for v in (1, 2) for deps in ((0,), (1,), (0, 1))]
        old = [[x, x, o] for x, o in zip(self.signs, self.addresses)]
        return [old, new_current, patch, late]

def main():
    policy = sys.argv[1]
    for line in sys.stdin:
        msg = json.loads(line)
        if set(msg) == {"begin"}:
            reader = Reader(policy, msg["begin"])
            response = reader.answer(None)
        else:
            assert set(msg) == {"receipt"}
            response = reader.answer(msg["receipt"])
        print(json.dumps(response, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
