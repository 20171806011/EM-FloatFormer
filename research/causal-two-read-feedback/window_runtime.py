"""Run a compiled two-read program from JSON, with no optimization code."""
import argparse
from fractions import Fraction as Q
import json
import sys


class Runtime:
    """Only the name field changes during a trial. Its type indicates the
    externally supplied phase. Methods accept only that phase's input.
    """
    __slots__ = ("program", "name")

    def __init__(self, program):
        self.program = program
        self.name = (1, 0)

    def push(self, bit, mode):
        _, rank = self.name
        if bit not in (0, 1) or mode not in (-1, 1):
            raise ValueError("Expected a binary input and a sign")
        sign = mode if self.program["split"] else 1
        self.name = sign, self.program["transitions"][rank][bit]

    def first(self):
        _, _ = self.name
        return (Q(1), Q(0))

    def receive_first(self, z):
        sign, rank = self.name
        if z not in (-1, 1):
            raise ValueError("Expected a signed first receipt")
        self.name = sign, self.program["selections"][rank], z

    def second(self):
        sign, index, z = self.name
        c = self.program["bearings"][index]
        h = self.program["scale"]
        return Q(h*h-c*c, h*h+c*c), Q(2*c*h*sign*z, h*h+c*c)

    def receive_second(self, y):
        _, j, z = self.name
        if y not in (-1, 1):
            raise ValueError("Expected a signed second receipt")
        i = j//16
        label = 2*int(z == 1)+int(y == 1)
        self.name = i + ((label-i) % 4)

    def answer(self, task):
        if task not in ("U", "V"):
            raise ValueError("Unknown question")
        return Q(self.program["reports"][self.name][int(task == "V")])/32


def trace(program, digits, modes, z, y, query):
    if len(digits) != len(modes) or set(digits+modes)-set("01"):
        raise ValueError("Provide matching binary strings")
    reader = Runtime(program)
    for digit, mode in zip(digits, modes):
        reader.push(int(digit), 2*int(mode)-1)
    # The trace is an external observer. No transition reads it.
    log = {"pre": reader.name, "first": list(map(str, reader.first()))}
    reader.receive_first(z)
    log.update(mid=reader.name, second=list(map(str, reader.second())))
    reader.receive_second(y)
    log.update(last=reader.name, question=query, answer=str(reader.answer(query)))
    return log


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--digits", default="01101")
    args.add_argument("--modes", default="10010")
    args.add_argument("--z", type=int, choices=(-1, 1), default=1)
    args.add_argument("--y", type=int, choices=(-1, 1), default=-1)
    args.add_argument("--query", choices=("U", "V"), default="V")
    a = args.parse_args()
    program = json.load(sys.stdin)
    print(json.dumps(trace(program, a.digits, a.modes, a.z, a.y, a.query),
                     sort_keys=True, indent=2))
