"""Blind waveform-pair provenance, with held-out frequency/session groups."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import softmax
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import confusion_matrix, roc_auc_score


FREQS = (433, 708, 2450)
SNRS = (0, 10, 20)
LABELS = ("copy", "near", "far", "mismatch")
GROUPS = {"covariance": slice(0, 4), "phase": slice(4, 6),
          "cumulants": slice(6, 10), "combined": slice(None)}
FS = 2_000_000
WIDTH = 256
NEAR = 512
FAR = 346_000


def samples(stream, starts):
    return np.asarray(stream[np.asarray(starts)[:, None] + np.arange(WIDTH)], dtype=np.complex128)


def power(z):
    return np.mean(abs(z)**2, axis=1)


def iq(z):
    return np.stack((z.real, z.imag), axis=-1)


def covariance(x):
    centered = x - x.mean(axis=1, keepdims=True)
    return centered.transpose(0, 2, 1) @ centered / WIDTH


def whiten(z):
    x = iq(z)
    eigen, basis = np.linalg.eigh(covariance(x))
    if np.any(eigen <= 0):
        raise ValueError("singular empirical marginal covariance")
    inverse_root = (basis / np.sqrt(eigen[:, None, :])) @ basis.transpose(0, 2, 1)
    y = (x - x.mean(axis=1, keepdims=True)) @ inverse_root
    return y[:, :, 0] + 1j * y[:, :, 1]


def moments(x, y):
    """Moments over time inside a single pair. No session metadata enter here."""
    a, b = covariance(iq(x)), covariance(iq(y))
    mismatch = np.linalg.norm(a-b, axis=(1, 2)) / np.linalg.norm(a, axis=(1, 2))
    gain = np.abs(10*np.log10(power(y)/power(x)))
    x = x - x.mean(axis=1, keepdims=True)
    y = y - y.mean(axis=1, keepdims=True)
    x = x / np.sqrt(power(x))[:, None]
    y = y / np.sqrt(power(y))[:, None]
    mean = lambda z: z.mean(axis=1)
    cross = mean(x * y.conj())
    pseudo = mean(x * y)
    c42 = lambda z: mean(abs(z)**4) - 2 - abs(mean(z*z))**2
    c40 = lambda z: mean(z**4) - 3 * mean(z*z)**2
    cmix = mean(abs(x*y)**2) - 1 - abs(cross)**2 - abs(pseudo)**2
    ph = np.exp(1j * (np.angle(x) - np.angle(y)))
    features = np.column_stack((gain, mismatch, abs(cross), abs(pseudo),
                                abs(mean(ph)), abs(mean(ph**4)), c42(x), c42(y),
                                abs(c40(x)-c40(y)), cmix))
    features[abs(features) < 1e-12] = 0.0
    return features


def concentration(x, y):
    u = np.mean(x**4, axis=1)
    v = np.mean(y**4, axis=1)
    return float(abs(np.mean(np.exp(1j * (np.angle(u) - np.angle(v))))))


def load_panel(data):
    starts = np.linspace(2.2*FS, 8.4*FS, 240).astype(int)
    quiet = np.linspace(.12*FS, .82*FS, 240).astype(int)
    coherence_starts = np.linspace(1.3*FS, 1.9*FS, 320).astype(int)
    panels = {name: [] for name in ("raw", "raw_matched", "whitened")}
    audits = {}
    for freq, snr in itertools.product(FREQS, SNRS):
        session = f"f{freq}_snr{snr}_QPSK"
        current = data / session / "file_1.dat"
        with current.open("rb") as f:
            digest = hashlib.sha256()
            for chunk in iter(lambda: f.read(2**20), b""):
                digest.update(chunk)
        stream = np.memmap(current, dtype="<c8", mode="r")
        other = data / f"f{freq}_snr{SNRS[(SNRS.index(snr)+1)%3]}_QPSK" / "file_1.dat"
        other_stream = np.memmap(other, dtype="<c8", mode="r")
        old = samples(stream, starts)
        wrong = samples(stream, quiet)
        wrong[1::2] = samples(other_stream, starts[1::2]+3173)
        candidates = [old, samples(stream, starts+NEAR), samples(stream, starts+FAR), wrong]
        raw = np.stack([moments(old, y) for y in candidates], axis=1)
        old_white = whiten(old)
        matched = np.stack([moments(old_white, whiten(y)) for y in candidates], axis=1)
        keep_by_class = (raw[:, :, 0] <= .75) & (raw[:, :, 1] <= .20)
        keep = keep_by_class.all(axis=1)
        all_indices = np.arange(len(old))
        for name, rows, indices in (("raw", raw, all_indices), ("raw_matched", raw[keep], all_indices[keep]),
                                     ("whitened", matched, all_indices)):
            panels[name].append((freq, session, rows, indices))
        co_old = samples(stream, coherence_starts)
        near = concentration(co_old, samples(stream, coherence_starts+NEAR))
        far = concentration(co_old, samples(stream, coherence_starts+FAR))
        audits[session] = {
            "adc_sha256": digest.hexdigest(), "adc_bytes": current.stat().st_size,
            "jointly_retained": int(keep.sum()), "counts_passing_by_class": keep_by_class.sum(axis=0).tolist(),
            "mean_raw_abs_power_gap_db": raw[:, :, 0].mean(axis=0).tolist(),
            "mean_raw_relative_covariance_gap": raw[:, :, 1].mean(axis=0).tolist(),
            "max_whitened_abs_power_gap_db": float(matched[:, :, 0].max()),
            "max_whitened_relative_covariance_gap": float(matched[:, :, 1].max()),
            "visible_phase_concentration_near_far": [near, far],
            "carrier_proxy_gate": bool(near > .70 and far < np.exp(-1))}
    return panels, audits


def stack(panel, freq):
    pairs = [(features, np.repeat(indices, 4)) for f, _, features, indices in panel if f == freq]
    x = np.concatenate([p[0] for p in pairs]).reshape(-1, 10)
    return x, np.tile(np.arange(4), len(x)//4), np.concatenate([p[1] for p in pairs])


def scores(y, p, anchor_indices, mixed=True):
    assigned = p.argmax(axis=1)
    top = p.max(axis=1)
    high = {}
    for j, name in enumerate(LABELS):
        mask = (assigned == j) & (top >= .90)
        high[name] = {"count": int(mask.sum()), "correct": int((y[mask] == j).sum()),
                      "precision": float(np.mean(y[mask] == j)) if mask.any() else None}
    pairwise = {}
    for a, b in itertools.combinations(range(4), 2):
        ix = (y == a) | (y == b)
        pairwise[LABELS[a]+"_vs_"+LABELS[b]] = float(roc_auc_score(y[ix] == a, p[ix,a]/(p[ix,a]+p[ix,b])))
    ece = 0.
    for k in range(10):
        mask = (top >= k/10) & ((top < (k+1)/10) if k<9 else (top<=1))
        if mask.any():
            ece += mask.mean()*abs(top[mask].mean() - (assigned[mask] == y[mask]).mean())
    return {"count": len(y), "NLL_nat": float(-np.log(np.maximum(p[np.arange(len(y)),y], 1e-300)).mean()),
            "multiclass_Brier": float(np.mean(np.sum((p-np.eye(4)[y])**2,axis=1))), "ECE10": float(ece),
            "confusion": confusion_matrix(y, assigned, labels=np.arange(4)).tolist(),
            "ovr_auc": [float(roc_auc_score(y == j, p[:,j])) for j in range(4)],
            "pairwise_auc": pairwise,
            "average_posterior_by_source": [p[y==j].mean(axis=0).tolist() for j in range(4)],
            "posterior_by_mismatch_subtype": {
                name: (p[mask].mean(axis=0).tolist() if mask.any() else None) for name, mask in [
                    ("quiet", (y==3)&(anchor_indices%2==0)), ("cross_session", (y==3)&(anchor_indices%2==1))]} if mixed else {},
            "high_confidence": high}


def evaluate(panel, units=FREQS, group_unit="MHz", mixed=True, first_only=False):
    result = {}
    for group, cols in GROUPS.items():
        folds = {}
        predictions = []
        for j, test_freq in enumerate(units[:1] if first_only else units):
            train_freq, cal_freq = units[(j+1)%3], units[(j+2)%3]
            xtr, ytr, _ = stack(panel, train_freq)
            xcal, ycal, _ = stack(panel, cal_freq)
            xt, yt, anchors = stack(panel, test_freq)
            counts = [len(y)//4 for y in (ytr, ycal, yt)]
            if min(counts) < 12:
                folds[str(test_freq)] = {"status": "insufficient_joint_support", "counts_per_class": counts}
                continue
            mu, sd = xtr[:,cols].mean(axis=0), np.maximum(xtr[:,cols].std(axis=0), 1e-8)
            norm = lambda x: (x[:,cols]-mu)/sd
            classifier = LogisticRegression(C=1, solver="lbfgs", max_iter=1000)
            classifier.fit(norm(xtr),ytr)
            logits = classifier.decision_function(norm(xcal))
            def loss(temp):
                p = softmax(logits/temp, axis=1)
                return -np.log(np.maximum(p[np.arange(len(ycal)), ycal], 1e-300)).mean()
            temperature = minimize_scalar(loss, bounds=(.25,8.), method="bounded").x
            p = softmax(classifier.decision_function(norm(xt))/temperature,axis=1)
            p = np.maximum(p, 1e-150)
            p /= p.sum(axis=1, keepdims=True)
            stat = scores(yt, p, anchors, mixed)
            folds[str(test_freq)] = {"train_"+group_unit: train_freq, "calibration_"+group_unit: cal_freq,
                                     "temperature": temperature, **stat}
            predictions.append((yt,p,anchors))
        high_classes = [name for name in LABELS if sum(1 for f in folds.values()
                        if "high_confidence" in f and f["high_confidence"][name]["count"] >= 20
                        and f["high_confidence"][name]["precision"] >= .90) >= 2]
        result[group] = {"test_folds": folds, "high_confidence_classes": high_classes,
                         "pooled": scores(*[np.concatenate(col) for col in zip(*predictions)], mixed=mixed) if predictions else None}
    return result


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--cttc-data", type=Path, required=True, help="directory holding the nine capture folders")
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("reference_results.json"))
    args = parser.parse_args()
    panels,audits = load_panel(args.cttc_data)
    protocol = Path(__file__).with_name("REFERENCE_PROTOCOL.md")
    report = {"input": "Zenodo 4895133, original file_1.dat ADC, constructed retrieval pairs",
              "protocol_sha256_lf": hashlib.sha256(protocol.read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
              "class_order": LABELS, "sampling_Hz": FS, "window_samples": WIDTH,
              "audit": audits, "panels": {k:evaluate(p) for k,p in panels.items()}}
    with args.output.open("w", encoding="utf-8",newline="\n") as out:
        json.dump(report,out,indent=2,allow_nan=False)
        out.write("\n")


if __name__ == "__main__":
    main()
