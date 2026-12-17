"""V39 synthetic packet world. No entry point: the external runner owns seed release.

Pass only a single wave (then a single late reference per independent branch) to
an ordinary receiver. All other outputs, including order, are evaluator-only.
"""
import hashlib
import json

import numpy as np

NS = "EMF/V39/world39/20261215/v1"
N, D = 8192, 768
CONDITIONS = ("flat20", "flat8", "clock6", "clock8", "clock10", "clock12",
              "offgrid8", "sweep8", "pulse8", "flat0")
CLOCKS = {"clock6": 6, "clock8": 8, "clock10": 10, "clock12": 12}
HELD_ONLY = frozenset(("clock6", "clock10"))
DEV_CONDITIONS = tuple(c for c in CONDITIONS if c not in HELD_ONLY)
GATED_CONDITIONS = tuple(c for c in CONDITIONS if c != "flat0")
LIMITS = {"dev": 8, "repblind": 64, "hostblind": 32}
FAMILIES = ("true", "iid", "edit2", "edit5", "burst8")
LAYOUTS = ("base", "swap", "move_late", "move_early")
PH = np.array([1, 1j, -1, -1j], dtype=np.complex128)


def _rng(salt, split, m, condition, purpose):
    # JSON array boundary prevents ambiguous seed concatenations. Each mother,
    # condition, split and purpose has a separate 256-bit namespace.
    key = json.dumps([NS, salt, split, m, condition, purpose],
                     ensure_ascii=True, separators=(",", ":")).encode("ascii")
    return np.random.Generator(np.random.PCG64(int.from_bytes(hashlib.sha256(key).digest(), "big")))


def _code(v):
    # Integral fourth-turns. Normalizing the first symbol identifies rotations
    # but not symbol substitutions, time shifts or conjugations.
    canonical = ((v.astype(np.int16) - int(v[0])) % 4).astype("u1")
    return hashlib.sha256(canonical.tobytes()).hexdigest()


def _messages(r, kinds, period):
    count = (D+period-1)//period
    represented = np.minimum(period, D-np.arange(count)*period)
    assert np.all(represented > 0) and int(represented.sum()) == D
    def new(k):
        return (2-k) * r.integers(0, 2+2*k, count, dtype=np.int16)
    z = [new(k) for k in kinds * 2]  # true pair, then independent same-class pair
    for edits in (2, 5, 8):
        for t, k in enumerate(kinds):
            pos = ((int(r.integers(count-7)) + np.arange(8)) if edits == 8
                   else r.choice(count, size=edits, replace=False))
            u = z[t].copy()
            u[pos] = (u[pos] + (r.integers(1, 4, size=edits) if k else 2)) % 4
            # Distances from the source over global quarter-turns, for both
            # the full symbol word and the actual exposed 768 clean samples.
            # This tests before channel/noise without reading the decoder.
            distance = (u-z[t]) % 4
            symbol_bins = np.bincount(distance, minlength=4)
            assert count - symbol_bins.max() == edits
            sample_bins = np.bincount(distance, weights=represented, minlength=4)
            assert D - sample_bins.max() == represented[pos].sum()
            z.append(u)
    codes = [_code(v) for v in z]
    # No retries. A collision is a failed construction, never an easy re-draw.
    assert len(set(codes)) == 10
    return PH[np.stack(z)], codes


def _positions(r, clock):
    q = int(r.integers(128)) if clock else 4 * int(r.integers(32))
    p0, p1, p2, p3 = [128*i + q for i in (12, 23, 38, 49)]
    return ((p1, p2), (p2, p1), (p1, p3), (p0, p2))


def _nuisance(r, condition, main):
    d = f0 = f1 = tap = 0.
    if condition in HELD_ONLY:
        d = float(r.uniform(.25, .75))
    elif condition in CLOCKS:
        d = int(r.integers(1, 4)) / 4.
    elif condition == "pulse8":
        tap = (-.14, .14)[int(r.integers(2))]
    elif main and condition == "offgrid8":
        f0 = f1 = (-1/96, -1/192, 1/192, 1/96)[int(r.integers(4))]
    elif main and condition == "sweep8":
        f0 = (-1/96, 1/96)[int(r.integers(2))]
        f1 = -f0
    return dict(d=d, f0=f0, f1=f1, tap=tap)


def _channel(x, n):
    """Sample-domain propagation, no circular folding; packet length fixed."""
    d, f0, f1, tap = n["d"], n["f0"], n["f1"], n["tap"]
    if d:
        y = (1-d) * x
        y[1:] += d * x[:-1]
        x = y
    if tap:
        y = .8 * x
        y[1:] += .2 * x[:-1]
        x = y.copy()
        x[2:] += (1j * tap) * y[:-2]
    if f0 or f1:
        t = np.arange(len(x), dtype=np.float64)
        x = x * np.exp((2j*np.pi) * (f0*t + (.5*(f1-f0)/(len(x)-1))*t*t))
    return x / np.sqrt(np.mean(np.abs(x)**2))


def _cn(r, shape):
    return (r.standard_normal(shape) + 1j*r.standard_normal(shape))/np.sqrt(2.)


def erase_phase(x):
    """Anti-shortcut input retaining every observed magnitude exactly up to c8."""
    return np.abs(np.asarray(x)).astype("<c8")


def match_power(x):
    """Anti-shortcut input matching whole-record or per-ref RMS; no true windows."""
    y = np.asarray(x, dtype=np.complex128)
    rms = np.sqrt(np.mean(np.abs(y)**2, axis=-1, keepdims=True))
    return (y / np.where(rms > 0, rms, 1)).astype("<c8")


def _clock_view(period, nuisance, phase_cycles):
    # Do not expose target slot, nominal symbol sequence, any clean signal or
    # other latent channels. Main rows have deterministic nuisance-only order.
    def one(n, phase):
        d, f0, f1 = n["d"], n["f0"], n["f1"]
        return dict(d=d, f0=f0, f1=f1, phase_cycles=float(phase))
    rows = [one(n, p) for n, p in zip(nuisance, phase_cycles)]
    return dict(period=period,
                main=sorted(rows[:2], key=lambda n: (n["d"], n["f0"], n["f1"], n["phase_cycles"])),
                refs=rows[2:])


def mother(split, m, condition, salt, *, host_permitted=False):
    """Return paired synthetic stimuli. The caller enforces global uniqueness.

    salt: nonempty string committed externally and independent per stage.
    split: dev, repblind, or hostblind. See METHODS.md before calling hostblind.
    Returns waves[4,8192], refs[10,768] as c8 and evaluation-only truth, codes,
    oracle_clock. The last may be passed only to a separated oracle diagnostic.
    """
    if not isinstance(split, str) or split not in LIMITS:
        raise ValueError("undeclared experimental split")
    if not isinstance(salt, str) or not salt or not salt.isascii():
        raise ValueError("declare nonempty ASCII salt")
    if not isinstance(m, (int, np.integer)) or isinstance(m, (bool, np.bool_)) or not 0 <= m < LIMITS[split]:
        raise ValueError("mother outside declared split")
    if condition not in CONDITIONS or (split == "dev" and condition in HELD_ONLY):
        raise ValueError("condition excluded from this split")
    if split == "hostblind" and host_permitted is not True:
        raise PermissionError("hostblind may not be generated before representation gate")
    m = int(m)
    rng = lambda purpose: _rng(salt, split, m, condition, purpose)
    period = CLOCKS.get(condition, 4)
    db = {"flat20": 20, "flat0": 0}.get(condition, 8)
    kinds = divmod(m % 4, 2)
    z, codes = _messages(rng("messages"), kinds, period)
    positions = _positions(rng("positions"), condition in CLOCKS)
    rp = rng("phase")
    rn = rng("channel")
    nuisance = [_nuisance(rn, condition, i < 2) for i in range(12)]
    if condition in HELD_ONLY:
        phase_cycles = rp.random(12)
        phases = np.exp((2j*np.pi)*phase_cycles)
    else:
        phase_k = rp.integers(0, 4, 12)
        phase_cycles = phase_k / 4.
        phases = PH[phase_k]
    streams = np.repeat(np.concatenate([z[:2], z]), period, axis=1)[:, :D]
    clean = np.stack([_channel(v * phase, n)
                      for v, phase, n in zip(streams, phases, nuisance)])
    assert clean.shape == (12, D)
    assert np.allclose(np.mean(np.abs(clean)**2, axis=1), 1, rtol=0, atol=1e-12)
    # Independent packet/reference/background AWGN. Paired layout interventions
    # TRANSPORT the same observed event, including its own independent noise.
    sd = 10.**(-db/20)
    packets = (clean[:2] + sd*_cn(rng("main_noise"), (2, D))).astype("<c8")
    refs = (clean[2:] + sd*_cn(rng("reference_noise"), (10, D))).astype("<c8")
    background = (sd*_cn(rng("background_noise"), N)).astype("<c8")
    waves = np.tile(background, (4, 1))
    truth = []
    for w, at in zip(waves, positions):
        assert abs(at[0]-at[1]) >= D and 0 <= min(at) and max(at)+D <= N
        for p, packet in zip(at, packets):
            w[p:p+D] = packet
        truth.append(dict(at=list(at), k=list(kinds), length=D))
    return dict(waves=waves, refs=refs, truth=truth, codes=codes,
                oracle_clock=_clock_view(period, nuisance, phase_cycles))
