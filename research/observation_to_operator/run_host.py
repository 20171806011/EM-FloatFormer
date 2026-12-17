"""Frozen attention decoder with a pilot-written value map. Requires Python and NumPy."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np


N = 64
KEY_WIDTH = 6
CANDIDATES = 4
CHANNELS = 32
QUERIES_PER_CHANNEL = 12
SEEDS = {'split': 3129, 'fit': 9214, 'channels': 7321, 'pilot': 5553, 'queries': 9821}


def complex_normal(rng, shape):
    return (rng.normal(size=shape) + 1j * rng.normal(size=shape)) / np.sqrt(2)


def softmax(scores):
    weight = np.exp(scores - np.max(scores, axis=-1, keepdims=True))
    return weight / weight.sum(axis=-1, keepdims=True)


def address_setup():
    # The query and candidate keys use two fixed public coordinate systems.
    ids = np.arange(2**KEY_WIDTH)
    keys = 2.0 * ((ids[:, None] >> np.arange(KEY_WIDTH)) & 1) - 1.0
    rng = np.random.default_rng(SEEDS['split'])
    rotation, _ = np.linalg.qr(rng.normal(size=(KEY_WIDTH, KEY_WIDTH)))
    query_tokens = keys @ rotation
    order = rng.permutation(len(ids))
    return keys, query_tokens, order[:48], order[48:]


def sample_tasks(rng, pool, batch):
    # Sampling by random ranks gives unique addresses in each four-way menu.
    menu = pool[np.argsort(rng.random((batch, len(pool))), axis=1)[:, :CANDIDATES]]
    selected = rng.integers(CANDIDATES, size=batch)
    return menu, selected


class FrozenDecoder:
    """One cross-attention block and shared residual pointwise feed-forward readout.

    A request carries an address and zero in the three output coordinates. Each
    candidate carries an address and one new complex input waveform. A structured
    value projection uses the session's diagonal weights in Fourier coordinates.
    Attention routes the resulting I/Q values. An FFN residual fills the third
    output coordinate with a learned envelope estimate at each sample. No token
    normalization, positional LM, or pretrained language backbone is used.
    """

    def __init__(self, w_query, relu_directions, envelope_weights):
        self.w_query = w_query
        self.relu_directions = relu_directions
        self.envelope_weights = envelope_weights
        for parameter in self.parameters():
            parameter.setflags(write=False)

    def parameters(self):
        return self.w_query, self.relu_directions, self.envelope_weights

    def digest(self):
        result = hashlib.sha256()
        for p in self.parameters():
            result.update(np.asarray(p, dtype='<f8').tobytes())
        return result.hexdigest()

    def predict(self, requests, keys, probes, patch):
        # Dimensions: requests [B,D], keys [B,K,D], probes [B,K,N], patch [N].
        scores = np.einsum('bd,bkd->bk', requests @ self.w_query, keys) / np.sqrt(KEY_WIDTH)
        attention = softmax(scores)
        values = np.fft.ifft(patch * np.fft.fft(probes, axis=-1), axis=-1)
        wave = np.einsum('bk,bkn->bn', attention, values)
        outputs = np.stack([wave.real, wave.imag, np.zeros_like(wave.real)], axis=-1)
        hidden = np.maximum(outputs[..., :2] @ self.relu_directions, 0)
        outputs[..., 2] += hidden @ self.envelope_weights
        return outputs[..., 0] + 1j * outputs[..., 1], outputs[..., 2], attention


def fit_decoder(keys, query_tokens, train_ids):
    # Learn which public key a query refers to without RF records, channel labels,
    # channel weights or any of the held-out request/candidate addresses.
    rng = np.random.default_rng(SEEDS['fit'])
    weight = np.zeros((KEY_WIDTH, KEY_WIDTH))
    first = np.zeros_like(weight)
    second = np.zeros_like(weight)
    for step in range(1, 1201):
        menu, labels = sample_tasks(rng, train_ids, 96)
        rows = np.arange(len(labels))
        query = query_tokens[menu[rows, labels]]
        key = keys[menu]
        prob = softmax(np.einsum('bd,bkd->bk', query @ weight, key) / np.sqrt(KEY_WIDTH))
        prob[rows, labels] -= 1
        grad = query.T @ np.einsum('bk,bkd->bd', prob, key) / (len(rows) * np.sqrt(KEY_WIDTH))
        first = 0.9 * first + 0.1 * grad
        second = 0.999 * second + 0.001 * grad**2
        weight -= 0.12 * (first / (1 - 0.9**step)) / (np.sqrt(second / (1 - 0.999**step)) + 1e-8)

    # Fit a two-layer ReLU envelope readout on independent complex calibration
    # scalars, never on the test sources. Directions are fixed, output weights fit.
    directions = np.linspace(0, 2 * np.pi, 24, endpoint=False)
    relu_directions = np.stack([np.cos(directions), np.sin(directions)])
    calibration = rng.normal(size=(8192, 2))
    hidden = np.maximum(calibration @ relu_directions, 0)
    envelope_weights = np.linalg.lstsq(hidden, np.linalg.norm(calibration, axis=1), rcond=1e-10)[0]
    return FrozenDecoder(weight, relu_directions, envelope_weights)


def time_domain_truth(taps, signal):
    # Independent reference using only planted taps and direct time shifts.
    result = np.zeros_like(signal)
    for lag, coefficient in enumerate(taps):
        if coefficient != 0:
            result += coefficient * np.roll(signal, lag, axis=-1)
    return result


def write_patch(pilot_iq, received_iq):
    # This is exactly one step from zero, with real+imaginary Euclidean gradient
    # and step 1, for 0.5 * ||FFT(pilot)*w - FFT(received)||_2^2.
    return np.conj(np.fft.fft(pilot_iq)) * np.fft.fft(received_iq)


def sample_channels_pilots():
    channels_rng = np.random.default_rng(SEEDS['channels'])
    pilot_rng = np.random.default_rng(SEEDS['pilot'])
    taps = np.zeros((CHANNELS, N), dtype=complex)
    clean_patches = []
    noisy_patches = []
    for channel in taps:
        lags = np.r_[0, channels_rng.choice(np.arange(1, 17), size=3, replace=False)]
        channel[lags] = complex_normal(channels_rng, len(lags))
        channel /= np.linalg.norm(channel)
        pilot = np.fft.ifft(np.exp(2j * np.pi * pilot_rng.random(N)))
        received = time_domain_truth(channel, pilot)
        noise = complex_normal(pilot_rng, N)
        # Each baseline and its comparison use the same draw. This is finite-block
        # fixed SNR (20 dB), not i.i.d. AWGN after sample-norm normalization.
        noise *= 0.1 * np.linalg.norm(received) / np.linalg.norm(noise)
        clean_patches.append(write_patch(pilot, received))
        noisy_patches.append(write_patch(pilot, received + noise))
    return taps, np.array(clean_patches), np.array(noisy_patches)


def squared_norm(value):
    return float(np.vdot(value, value).real)


def evaluate(decoder, keys, tokens, test_ids):
    taps, clean, noisy = sample_channels_pilots()
    rng = np.random.default_rng(SEEDS['queries'])
    arms = ('matched', 'pilot_20dB', 'swapped_channel', 'erased', 'identity', 'wrong_request', 'direct_known_address')
    totals = {arm: np.zeros(3) for arm in arms}
    counts = {'correct': 0, 'total': 0}
    routing_min_probability = 1.0
    per_channel = []
    for ci in range(CHANNELS):
        # The patch is made once, before any test request or its probes are sampled.
        menu, chosen = sample_tasks(rng, test_ids, QUERIES_PER_CHANNEL)
        rows = np.arange(len(chosen))
        probes = complex_normal(rng, (len(rows), CANDIDATES, N))
        selected_probes = probes[rows, chosen]
        target = time_domain_truth(taps[ci], selected_probes)
        request = tokens[menu[rows, chosen]]
        other_request = tokens[menu[rows, (chosen + 1) % CANDIDATES]]
        case = {'channel': ci}
        for arm in arms:
            if arm == 'direct_known_address':
                wave = np.fft.ifft(clean[ci] * np.fft.fft(selected_probes, axis=-1), axis=-1)
                envelope = np.abs(wave)
            else:
                patch = {'swapped_channel': clean[(ci+1) % CHANNELS], 'erased': np.zeros(N),
                         'identity': np.ones(N), 'pilot_20dB': noisy[ci]}.get(arm, clean[ci])
                query = other_request if arm == 'wrong_request' else request
                wave, envelope, attention = decoder.predict(query, keys[menu], probes, patch)
                if arm == 'matched':
                    counts['correct'] += int(np.sum(np.argmax(attention, axis=1) == chosen))
                    counts['total'] += len(chosen)
                    routing_min_probability = min(routing_min_probability, float(attention[rows, chosen].min()))
            den = squared_norm(target)
            wave_err = squared_norm(wave - target)
            env_err = squared_norm(envelope - np.abs(target))
            totals[arm] += [wave_err, env_err, den]
            case[arm] = float(np.sqrt(wave_err / den))
        per_channel.append(case)
    metrics = {a: {'waveform_relative_l2': float(np.sqrt(w/d)),
                   'envelope_relative_l2': float(np.sqrt(e/d))} for a, (w,e,d) in totals.items()}
    return metrics, {'correct': counts['correct'], 'total': counts['total'],
                     'min_target_probability': routing_min_probability}, per_channel


def run():
    keys, tokens, train_ids, test_ids = address_setup()
    assert len(set(train_ids) & set(test_ids)) == 0
    decoder = fit_decoder(keys, tokens, train_ids)
    initial_digest = decoder.digest()
    metrics, routing, per_channel = evaluate(decoder, keys, tokens, test_ids)
    assert decoder.digest() == initial_digest
    assert routing['correct'] == routing['total']
    assert metrics['matched']['waveform_relative_l2'] < 0.025
    assert metrics['matched']['envelope_relative_l2'] < 0.025
    assert metrics['direct_known_address']['waveform_relative_l2'] < 1e-12
    assert 0.07 < metrics['pilot_20dB']['waveform_relative_l2'] < 0.13
    for arm in ('swapped_channel', 'erased', 'identity', 'wrong_request'):
        assert metrics[arm]['waveform_relative_l2'] > 0.8
    return {'protocol': {'seeds': SEEDS, 'fft_bins': N, 'channels': CHANNELS,
                         'queries_per_channel': QUERIES_PER_CHANNEL, 'candidates_per_query': CANDIDATES,
                         'channels_model': 'four complex taps, unit L2 norm, causal lags 0..16, circular block',
                         'address_train': train_ids.tolist(), 'address_test': test_ids.tolist(),
                         'host': 'single cross-attention decoder with Fourier-diagonal structured value map and residual samplewise ReLU envelope head; no pretrained language model',
                         'write': 'one pilot before all queries; analytic one-step channel gradient, complex128, N coefficients; no query or answer labels',
                         'calibration': 'address-only cross entropy (48 addresses, 1200 Adam steps), independent synthetic absolute-amplitude regression (8192 scalars)',
                         'host_trainable_parameters': KEY_WIDTH**2+24,
                         'host_frozen_sha256_float64': initial_digest,
                         'evaluation': 'paired comparisons; all candidate and query addresses from separate 16-address pool; independent seeded new analogue probes',
                         'normalization': 'sqrt(total squared error / total true squared norm) over all 32 channels and 384 queries; unitless'},
            'routing': routing, 'metrics': metrics, 'per_channel_waveform_relative_l2': per_channel}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='save full protocol and per-channel data as JSON')
    args = parser.parse_args()
    results = run()
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'routing': results['routing'], 'metrics': results['metrics']}, indent=2))
