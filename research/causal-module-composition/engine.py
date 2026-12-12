"""Exact non-convex interface dynamic program. Only the standard library is used."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple


class Edge(NamedTuple):
    p: Q
    target: int
    bill: tuple[int, ...]
    loss: Q
    legal: bool = True


@dataclass(frozen=True)
class Stage:
    """world[g][hidden entrance][command] = tuple of Edge.
    menu[g][visible row] = tuple of allowed distributions on commands.
    The common design g is fixed for the whole stage before selecting row laws.
    """
    nout: int
    view: tuple
    world: tuple
    menu: tuple

    def validate(self):
        assert self.view and self.world and len(self.world) == len(self.menu)
        assert sorted(set(self.view)) == list(range(max(self.view) + 1))
        dim = len(self.world[0][0][0][0].bill)
        assert dim and self.nout > 0
        for rows, choices in zip(self.world, self.menu, strict=True):
            assert len(rows) == len(self.view) and len(choices) == max(self.view) + 1
            for i, commands in enumerate(rows):
                for law in choices[self.view[i]]:
                    assert len(law) == len(commands) and sum(law) == 1
                    assert all(type(p) in (Q, int) and p >= 0 for p in law)
                for edges in commands:
                    assert sum(e.p for e in edges) == 1 and all(e.p >= 0 for e in edges)
                    for e in edges:
                        assert 0 <= e.target < self.nout and len(e.bill) == dim
                        assert all(type(n) is int and n >= 0 for n in e.bill)
                        assert type(e.legal) is bool
                        assert type(e.loss) in (Q, int) and type(e.p) in (Q, int)


class Row(NamedTuple):
    ok: bool
    loss: Q
    p: tuple
    peak: tuple


@dataclass(frozen=True)
class Proof:
    """Offline witness. Nothing pointing into this tree is a run-time input."""
    leaf: tuple | None = None
    left: object | None = None
    right: object | None = None

    def choices(self):
        if self.leaf is not None:
            return (self.leaf,)
        return self.left.choices() + self.right.choices()


def row(stage, design, state, law):
    commands = stage.world[design][state]
    k = len(commands[0][0].bill)
    p = [Q(0)] * stage.nout
    peak = [(0,) * k] * stage.nout
    legal, loss = True, Q(0)
    for a, alpha in enumerate(law):
        if not alpha:
            continue
        for branch in commands[a]:
            weight = alpha * branch.p
            if not weight:
                continue
            target = branch.target
            legal = legal and branch.legal
            loss += weight * branch.loss
            p[target] += weight
            peak[target] = tuple(map(max, peak[target], branch.bill))
    return Row(legal, loss, tuple(p), tuple(peak))


def local(stage):
    """Identify duplicate effects on an entire visible row before taking products."""
    stage.validate()
    out = {}
    for g, menu in enumerate(stage.menu):
        groups = [tuple(i for i, v in enumerate(stage.view) if v == y) for y in range(len(menu))]
        collections = []
        for y, laws in enumerate(menu):
            reduced = {}
            for law in laws:
                effect = tuple(row(stage, g, i, law) for i in groups[y])
                reduced.setdefault(effect, law)
            collections.append(tuple(reduced.items()))
        for chunks in product(*collections):
            table = [None] * len(stage.view)
            witness = []
            for group, (values, law) in zip(groups, chunks, strict=True):
                for state, item in zip(group, values, strict=True):
                    table[state] = item
                witness.append(law)
            out.setdefault(tuple(table), Proof(leaf=(g, tuple(witness))))
    return out


def serial(first, second):
    assert first and second and len(first[0].p) == len(second)
    width = len(second[0].p)
    dimensions = len(first[0].peak[0])
    assert len(second[0].peak[0]) == dimensions
    out = []
    for entry in first:
        mass = [Q(0)] * width
        peak = [(0,) * dimensions] * width
        legal = entry.ok
        loss = entry.loss
        for j, p in enumerate(entry.p):
            if not p:
                continue
            tail = second[j]
            legal = legal and tail.ok
            loss += p * tail.loss
            for k, q in enumerate(tail.p):
                if q:
                    mass[k] += p * q
                    peak[k] = tuple(max(z, x+y) for z, x, y in
                                    zip(peak[k], entry.peak[j], tail.peak[k], strict=True))
        out.append(Row(legal, loss, tuple(mass), tuple(peak)))
    return tuple(out)


def refines(first, second):
    for a, b in zip(first, second, strict=True):
        if b.ok:
            if not a.ok or a.p != b.p or a.loss > b.loss:
                return False
            if any(x > y for ca, cb in zip(a.peak, b.peak, strict=True)
                   for x, y in zip(ca, cb, strict=True)):
                return False
    return True


def admit(front, table, proof, prune):
    if table in front:
        return
    if prune:
        if any(refines(old, table) for old in front):
            return
        for old in [p for p in front if refines(table, p)]:
            del front[old]
    front[table] = proof


def join(first, second, prune=False):
    out = {}
    for a, pa in first.items():
        for b, pb in second.items():
            admit(out, serial(a, b), Proof(left=pa, right=pb), prune)
    return out


def compile_chain(stages, prune=False, balanced=False):
    """Return a frontier with backpointers and the number of pair products."""
    assert stages
    if len(stages) == 1:
        out = {}
        for a, p in local(stages[0]).items():
            admit(out, a, p, prune)
        return out, 0
    n = (len(stages) + 1) // 2 if balanced else 1
    a, left = compile_chain(stages[:n], prune, balanced)
    b, right = compile_chain(stages[n:], prune, balanced)
    return join(a, b, prune), left + right + len(a)*len(b)


def point(table, starts):
    """Loss constraints per entrance and common componentwise hard caps."""
    rows = [table[i] for i in starts]
    assert rows
    if not all(r.ok for r in rows):
        return None
    return (tuple(r.loss for r in rows) +
            tuple(max(b[k] for r in rows for b in r.peak) for k in range(len(rows[0].peak[0]))))


def minima(tables, starts):
    """Finite generators of the upper set. No convex hull."""
    ans = set()
    for table in tables:
        p = point(table, starts)
        if p is None or any(all(x <= y for x, y in zip(a, p, strict=True)) for a in ans):
            continue
        ans = {a for a in ans if any(x > y for x, y in zip(p, a, strict=True))}
        ans.add(p)
    return sorted(ans)


def optimum(tables, cap, starts=(0,)):
    choices = []
    for t in tables:
        p = point(t, starts)
        if p and all(x <= c for x, c in zip(p[len(starts):], cap, strict=True)):
            choices.append(max(p[:len(starts)]))
    return min(choices, default=None)
