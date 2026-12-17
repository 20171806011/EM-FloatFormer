"""Causal routing observations and evaluator-only outcomes on three public recordings."""
import hashlib
import json
from pathlib import Path

import numpy as np


def verify(path, expected):
    with path.open("rb") as f:
        h = hashlib.sha256()
        for chunk in iter(lambda: f.read(4 << 20), b""):
            h.update(chunk)
    if h.hexdigest() != expected:
        raise ValueError(f"Checksum mismatch for {path.name}")


def record(old_data, old_ref, estimates, payload, truth):
    # A single read per action. Construct both outcomes for offline paired scoring.
    predictions = (payload[:, :, None] * estimates.conj()).real >= 0
    return (np.column_stack([old_data, old_ref]), predictions == truth[:, :, None], truth)


def pluto(root):
    from numpy.lib.stride_tricks import sliding_window_view
    from scipy.io import loadmat

    path = root / "pluto" / "QPSKlink.mat"
    verify(path, "c029532908f9702fea4be3ce37d0e1de9138019e12dd06e228abb1b83525f2b7")
    mat = loadmat(path, variable_names=["Rx_data", "Tx_data"])
    barker = np.array([1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1])
    header = np.tile((0.707 + 0.707j) * barker, 2)
    old_index, new_index = [0, 31, 65, 96], [6, 19, 32, 64, 96]

    def align(f, indices):
        x = mat["Rx_data"][:, f]
        sw = sliding_window_view(x[:2920].reshape(-1, 20).T, 21, axis=1)
        corr = np.abs(sw @ header[:21].conj()) ** 2
        energy = np.sum(sw.real**2 + sw.imag**2, axis=2)
        start = int(np.argmax((corr / np.maximum(energy, 1e-30)).T))
        return x[start + 20 * np.asarray(indices)]

    splits = []
    for lo, hi in [(0, 3360), (4800, 7040)]:
        idx = np.arange(lo, hi - 1, 4)
        old = np.stack([align(f, old_index) for f in idx])
        new = np.stack([align(f + 1, new_index) for f in idx])
        h = new[:, :2] / header[[6, 19]]
        truth = mat["Tx_data"][new_index[2:]][:, idx + 1].real.T > 0
        splits.append(record(old[:, 1:], old[:, 0] / header[0], h[:, None, :], new[:, 2:], truth))
    yield "pluto", splits


def cttc(root):
    work = root / "cttc" / "work"
    source = work / "sources" / "source_QPSK.dat"
    verify(source, "6dc9635b72b34f2d792f7ec6522a0450181397fb616262b629ee593e35f3f1cb")
    bits = np.fromfile(source, dtype=np.uint8).astype(np.int8)
    offsets = np.array([0, 16, 20, 24, 126, 127, 135, 167, 199])
    anchors = json.loads(Path(__file__).with_name("routing_anchors.json").read_text())
    for a in anchors:
        path = work / "data" / a["capture_id"] / "file_2.dat"
        verify(path, a["sha256"])
        y = np.memmap(path, dtype="<c8", mode="r")
        src_bits = np.roll(bits, -a["bit_alignment"])
        syms = ((1 - 2*src_bits[::2]) + 1j * (1 - 2*src_bits[1::2])) / np.sqrt(2)
        sps = a["sps_eff"]
        base = a["anchor_rx_pos"] - a["anchor_src_sym"] * sps
        while base < 2_900_000:
            base += 500_000 * sps
        # Use only complete capture loops within each fold.
        loops = np.arange(int((len(y) - base) // (500_000*sps)))
        splits = []
        for lo, hi in [(0, 160_000), (334_096, 455_000)]:
            starts = np.arange(lo + 128, hi - 256, 2048)
            k = np.tile(starts, len(loops))[:, None] + offsets
            positions = base + (np.repeat(loops, len(starts))[:, None]*500_000 + k) * sps
            i = positions.astype(np.int64)
            f = positions - i
            samples = (1-f)*y[i] + f*y[i + 1]
            tx = syms[k]
            ref = samples[:, 0] / tx[:, 0]
            h = samples[:, 4:6] / tx[:, 4:6]
            splits.append(record(samples[:, 1:4], ref, h[:, None, :], samples[:, 6:], tx[:, 6:].real > 0))
        yield a["capture_id"], splits


def ofdm(root):
    import zipfile

    path = root / "ofdm" / "ofdm_valset_4_8_sdr.pth"
    verify(path, "e760079a888f37d8c33b21f327646930b4f2cb4511e8a309bcde22c6b1332058")
    # This exact hash has entries 0..741 complex64 grids, 742..1483 float32 labels.
    # The SHA pin above is required for this file-specific storage layout.
    with zipfile.ZipFile(path) as z:
        prefix = "ofdm_testset_4_8_sdr/data/"
        grid = np.stack([np.frombuffer(z.read(prefix+str(i)), "<c8").reshape(14,128)
                         for i in range(742)])
        labels = np.stack([np.frombuffer(z.read(prefix+str(i+742)), "<f4").reshape(1400,4)
                           for i in range(742)])
    assert np.all((labels == 0) | (labels == 1))
    pilots = [13, 21, 29, 37, 45, 53, 61, 69, 77, 85, 93, 101, 109, 114]
    pilot_tx = np.resize(0.7*np.array([-1-1j, -1+1j, 1-1j, 1+1j]), len(pilots))
    pairs = np.array([[21, 37], [53, 69], [85, 101]])
    carrier = np.array([29, 61, 93])
    used = [k for k in range(13, 115) if k != 64]
    coords = [(t,k) for t in range(14) for k in used if t != 2 or k not in pilots]
    payload_idx = [coords.index((8,int(k))) for k in carrier]
    splits = []
    for lo, hi in [(0, 340), (502, 742)]:
        old = np.arange(lo, hi - 1, 2)
        new = old + 1
        anchor = grid[old, 2, 61] / pilot_tx[pilots.index(61)]
        h = grid[new, 2][:,pairs] / pilot_tx[np.searchsorted(pilots,pairs)]
        splits.append(record(grid[old,1][:,carrier], anchor, h, grid[new,8][:,carrier], labels[new][:,payload_idx,0] == 1))
    yield "ofdm", splits
