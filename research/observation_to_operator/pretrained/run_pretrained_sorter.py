"""Late queries to a frozen per-record RF layer and a published ternary sorting GPT."""
import argparse
import base64
import hashlib
import json
from pathlib import Path

import numpy as np


COMMIT = "9da93742382f1bf36c020c38a1ace454e82c4490"
CHECKPOINT_URL = f"https://raw.githubusercontent.com/bbycroft/llm-viz/{COMMIT}/public/gpt-nano-sort-model.json"
CHECKPOINT_SHA256 = "a38d5f450e0c808305973c587cdd389ca4de92bbf60fa6a4482bf9a03f0a6051"
BINS, N_CHANNELS, QUERIES = 64, 48, 12
THRESHOLDS = [0.65, 1.10]
LEVELS = np.array([0.7, 1.0, 1.3])


def load_model(path):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != CHECKPOINT_SHA256:
        raise ValueError(f"Unexpected checkpoint. Get the pinned JSON from {CHECKPOINT_URL}.")
    state = json.loads(data)
    cfg = state.pop("config")
    weights = {}
    for name, entry in state.items():
        assert entry["dtype"] == "torch.float32"
        weights[name] = np.frombuffer(base64.b64decode(entry["data"]), dtype="<f4").reshape(entry["shape"])
    assert (cfg["n_layer"], cfg["n_head"], cfg["n_embd"], cfg["vocab_size"]) == (3, 3, 48, 3)
    return weights


def next_token(tokens, weights, prefix_embeddings=None):
    def linear(x, key):
        return x @ weights[key + ".weight"].T + weights[key + ".bias"]

    def norm(x, key):
        centered = x - x.mean(axis=-1, keepdims=True)
        standardized = centered / np.sqrt((centered**2).mean(axis=-1, keepdims=True) + 1.e-5)
        return standardized * weights[key + ".weight"] + weights[key + ".bias"]

    batch, t = tokens.shape
    token_vectors = weights["transformer.wte.weight"][tokens]
    if prefix_embeddings is not None:
        token_vectors[:, :6] = prefix_embeddings
    x = token_vectors + weights["transformer.wpe.weight"][:t]
    mask = np.triu(np.ones((t, t), dtype=bool), 1)
    for layer in range(3):
        key = f"transformer.h.{layer}"
        qkv = linear(norm(x, key + ".ln_1"), key + ".attn.c_attn")
        q, k, v = [z.reshape(batch, t, 3, 16).transpose(0, 2, 1, 3) for z in np.split(qkv, 3, axis=-1)]
        scores = q @ k.swapaxes(-1, -2) / 4
        scores = np.where(mask, -np.inf, scores)
        attention = np.exp(scores - scores.max(axis=-1, keepdims=True))
        attention /= attention.sum(axis=-1, keepdims=True)
        attended = (attention @ v).transpose(0, 2, 1, 3).reshape(batch, t, 48)
        x = x + linear(attended, key + ".attn.c_proj")
        z = linear(norm(x, key + ".ln_2"), key + ".mlp.c_fc")
        z = 0.5*z*(1 + np.tanh(np.sqrt(2/np.pi)*(z + 0.044715*z**3)))
        x = x + linear(z, key + ".mlp.c_proj")
    logits = norm(x[:, -1, :], "transformer.ln_f") @ weights["lm_head.weight"].T
    return logits.argmax(axis=-1)


def predict_sorted(tokens, weights):
    # Memoize within the evaluated batch, including erasure and swap arms.
    unique, inverse = np.unique(tokens, axis=0, return_inverse=True)
    answers = []
    for start in range(0, len(unique), 32):
        seq = unique[start:start+32].copy()
        for _ in range(6):
            seq = np.column_stack([seq, next_token(seq, weights)])
        answers.append(seq[:, 6:])
    return np.concatenate(answers)[inverse.reshape(-1)]


def propagate(h, x):
    # Independent time-domain oracle. The application only uses the written layer.
    return sum(h[d] * np.roll(x, d) for d in np.flatnonzero(h))


def to_bins(response_spectrum, indices):
    return np.searchsorted(THRESHOLDS, np.abs(response_spectrum[indices]), side="right")


def calibrate():
    rng_write = np.random.default_rng(41809)
    impulse_responses, written = [], []
    for _ in range(N_CHANNELS):
        delays = rng_write.choice(12, size=3, replace=False)
        h = np.zeros(BINS, dtype=complex)
        h[delays] = rng_write.normal(size=3) + 1j*rng_write.normal(size=3)
        h /= np.linalg.norm(h)
        pilot_spectrum = np.exp(2j*np.pi*rng_write.random(BINS))
        recorded_iq = propagate(h, np.fft.ifft(pilot_spectrum))
        written.append(pilot_spectrum.conj() * np.fft.fft(recorded_iq))
        impulse_responses.append(h)
    return impulse_responses, written


def make_panel():
    rng_query = np.random.default_rng(72021)
    impulse_responses, written = calibrate()
    # Independent late waveform queries are first made after the entire write phase.
    rows = {name: [] for name in ("matched", "swapped", "erased", "unit_channel", "oracle")}
    for i, h in enumerate(impulse_responses):
        for _ in range(QUERIES):
            bins = rng_query.choice(BINS, size=6, replace=False)
            phases = np.exp(2j*np.pi*rng_query.random(BINS))
            spectrum = rng_query.uniform(0.6, 1.4, BINS) * phases
            new_iq = np.fft.ifft(spectrum)
            truth = np.fft.fft(propagate(h, new_iq))
            rows["oracle"].append(to_bins(truth, bins))
            for arm, weights in (("matched", written[i]), ("swapped", written[(i+1) % N_CHANNELS]),
                                 ("erased", np.zeros(BINS)), ("unit_channel", np.ones(BINS))):
                predicted = weights * np.fft.fft(new_iq)
                rows[arm].append(to_bins(predicted, bins))
    return {name: np.stack(values) for name, values in rows.items()}


def metrics(answer, expected):
    hit = answer == expected
    return {"full_six_correct": int(hit.all(axis=1).sum()),
            "correct_by_ascending_rank": hit.sum(axis=0).tolist(),
            "correct": int(hit.sum()), "total": int(hit.size),
            "accuracy": round(float(hit.mean()), 6)}



def decode_from_written_embeddings(prompt_ids, tables, owners, weights):
    """Frozen GPT with a per-record input table for its six late prompt tokens."""
    output = []
    for start in range(0, len(prompt_ids), 32):
        ids = prompt_ids[start:start+32]
        record = owners[start:start+32]
        prefix = tables[record[:, None], ids]
        # Prompt placeholders are overwritten by this host input-layer lookup
        # before any Transformer block. Generated tokens use native embeddings.
        seq = np.zeros(ids.shape, dtype=int)
        for _ in range(6):
            seq = np.column_stack([seq, next_token(seq, weights, prefix)])
        output.append(seq[:, 6:])
    return np.concatenate(output)


def embedding_experiment(weights):
    # Extra prompt-token IDs index (frequency, transmit amplitude). The native three
    # rows stay frozen for generated output tokens and the original output head.
    channels, written = calibrate()
    native = weights["transformer.wte.weight"]
    def compile_table(response):
        amplitudes = np.abs(response[:, None]) * LEVELS[None, :]
        classes = np.searchsorted(THRESHOLDS, amplitudes, side="right")
        return native[classes.ravel()]

    snapshots = [compile_table(h) for h in written]
    unit_table = compile_table(np.ones(BINS))
    empty_table = compile_table(np.zeros(BINS))
    rng = np.random.default_rng(72164)
    prompt_ids, owners = [], []
    targets = []
    input_order = []
    for record, h in enumerate(channels):
        for _ in range(QUERIES):
            bins = rng.choice(BINS, size=6, replace=False)
            levels = rng.integers(0, len(LEVELS), size=BINS)
            phases = np.exp(2j*np.pi*rng.random(BINS))
            probe = np.fft.ifft(LEVELS[levels] * phases)
            truth = to_bins(np.fft.fft(propagate(h, probe)), bins)
            targets.append(np.sort(truth))
            input_order.append(truth)
            prompt_ids.append(bins * len(LEVELS) + levels[bins])
            owners.append(record)
    targets = np.stack(targets)
    prompt_ids, owners = np.stack(prompt_ids), np.asarray(owners)
    snapshots = np.stack(snapshots)
    out, analytic = {}, {}
    for name, tables in (("matched", snapshots), ("swapped", np.roll(snapshots, -1, axis=0)),
                         ("erased", np.broadcast_to(empty_table, snapshots.shape)),
                         ("unit_channel", np.broadcast_to(unit_table, snapshots.shape))):
        generated = decode_from_written_embeddings(prompt_ids, tables, owners, weights)
        out[name] = metrics(generated, targets)
        # Separate exact comparator on the same input table, never passed to GPT.
        vectors = tables[owners[:, None], prompt_ids]
        row_ids = (vectors[:, :, None, :] == native[None, None, :, :]).all(axis=-1)
        assert np.all(row_ids.sum(axis=-1) == 1)
        expected_from_table = np.sort(row_ids.argmax(axis=-1), axis=1)
        np.testing.assert_array_equal(generated, expected_from_table)
        analytic[name] = metrics(expected_from_table, targets)
    assert out["matched"]["full_six_correct"] == len(targets)
    assert out["swapped"]["full_six_correct"] < len(targets)
    return {
        "query_seed": 72164, "discrete_transmit_levels": LEVELS.tolist(),
        "expanded_prompt_token_count": int(BINS*len(LEVELS)),
        "writable_embedding_shape": list(snapshots[0].shape),
        "dense_fp32_embedding_bytes_per_record": snapshots[0].nbytes,
        "two_bit_dictionary_bytes_per_record": (BINS*len(LEVELS)*2+7)//8,
        "arms": out, "exact_sort_from_same_embeddings": analytic,
        "oracle_unsorted": metrics(np.stack(input_order), targets),
        "algorithmic_sort_oracle": metrics(np.sort(np.stack(input_order), axis=1), targets)
    }


def run(path):
    weights = load_model(path)
    rows = make_panel()
    oracle = rows.pop("oracle")
    targets = np.sort(oracle, axis=1)
    arms = list(rows)
    queries = len(oracle)
    all_predictions = predict_sorted(np.concatenate([rows[k] for k in arms]), weights)
    result = {
        "checkpoint_repo": "bbycroft/llm-viz", "checkpoint_revision": COMMIT,
        "checkpoint_sha256": CHECKPOINT_SHA256, "source_url": CHECKPOINT_URL,
        "checkpoint_trainable_scalars": sum(w.size for k, w in weights.items() if not k.endswith(".attn.bias")),
        "layers_heads_width": [3,3,48], "write_seed": 41809, "query_seed": 72021,
        "calibration_channels": N_CHANNELS, "probe_queries_per_channel": QUERIES,
        "query_panels": queries, "rank_positions_per_query": 6, "thresholds": THRESHOLDS,
        "physical_truth_class_counts": np.bincount(oracle.ravel(), minlength=3).tolist(),
        "input_order_baseline": metrics(rows["matched"], targets),
        "arms": {}
    }
    for index, arm in enumerate(arms):
        answer = all_predictions[queries*index:queries*(index+1)]
        result["arms"][arm] = {"pretrained_gpt": metrics(answer, targets),
                               "exact_sort": metrics(np.sort(rows[arm],axis=1), targets)}
    assert np.array_equal(rows["matched"], oracle)
    result["written_gpt_embedding"] = embedding_experiment(weights)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, required=True, help=f"Local checkpoint downloaded from {CHECKPOINT_URL}")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = json.dumps(run(args.checkpoint), indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")
