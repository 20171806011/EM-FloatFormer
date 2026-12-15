"""Deterministic threshold and span tests, independent of the probability proof."""
import contextlib
import io
from fractions import Fraction as F
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")
with contextlib.redirect_stdout(io.StringIO()):
    v = runpy.run_path(str(Path(__file__).with_name("verify.py")))
write, read, C = v["write"], v["accept"], v["C"]

def span(columns):
    s = {0}
    for c in columns:
        s |= {x ^ c for x in s}
    return s

checks = 0
for n in (0, 1, 2, 5, 7, 9, 12, 36, 384):
    U = [(5*i + 11) % 384 for i in range(n)]
    z = [F(-1, 5) if i % 3 else F(1, 5) for i in range(384)]
    for j in U:
        z[j] = F((-1)**j, 6)
    S = span(C[7][j] for j in U)
    h = write(z, 7)
    for m in range(128):
        assert read(m, z, 7) == ((h ^ m) in S)
        checks += 1
for mag in [F(1, 2), F(499, 1000), F(501, 1000)]:
    z = [(-1)**j * mag for j in range(384)]
    h = write(z, 10)
    for m in range(1024):
        assert read(m, z, 10) == (m == h and mag >= F(1, 2))
        checks += 1
assert checks == 4224
print("PASS: 4224 exact threshold and decision tests")
