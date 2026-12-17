"""Measured CSI to writable address embeddings in a frozen pretrained sorting GPT."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from urllib.request import urlopen

import numpy as np

from replay_csi import ANCHOR, BINS, COMMIT, EXPECTED, SOURCE, records

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "pretrained"))
from run_pretrained_sorter import CHECKPOINT_SHA256, decode_from_written_embeddings, load_model

QUERY_SEED = 62048
ARMS = ("old_weights", "late_one_bin", "flat_from_late", "erased", "halfband_rotated_plus_late")


def summarize(predicted_classes, generated, truth):
    """Report all three stages on the same individual example population."""
    sorted_target = np.sort(truth, axis=1)
    analytic = np.sort(predicted_classes, axis=1)
    def accuracy(ans):
        correct = ans == sorted_target
        return {"full_panels_correct":int(correct.all(axis=1).sum()),
                "panels":int(len(ans)), "full_panel_accuracy":float(correct.all(axis=1).mean()),
                "rank_labels_correct":int(correct.sum()), "rank_labels":int(correct.size),
                "rank_accuracy":float(correct.mean()),
                "correct_by_ascending_rank":correct.sum(axis=0).tolist()}
    input_correct = predicted_classes == truth
    return {"unsorted_bin_accuracy":float(input_correct.mean()),
            "unsorted_bins_correct":int(input_correct.sum()), "unsorted_bins":int(input_correct.size),
            "gpt":accuracy(generated), "exact_sort_same_inputs":accuracy(analytic),
            "gpt_vs_exact_sort_mismatched_labels":int(np.count_nonzero(generated!=analytic))}


def run(data, checkpoint):
    assert sha256(data).hexdigest() == EXPECTED
    weights = load_model(checkpoint)
    native = weights["transformer.wte.weight"]
    frames = records(data)
    assert [item[0] for item in frames] == list(range(72, 101))
    keep = np.delete(np.arange(BINS), ANCHOR)
    order = np.random.default_rng(QUERY_SEED).permutation(keep)
    panels = np.stack([np.roll(order, -j)[:6] for j in range(len(order))])
    assert len(np.unique(np.sort(panels, axis=1),axis=0)) == 29
    assert np.all(np.bincount(panels.ravel(),minlength=BINS)[keep] == 6)
    infos, truth_panel, prompts, owners = [], [], [], []
    thresholds_by_mode = {}
    written_rows = {arm:[] for arm in ARMS}
    for ntx in (1, 2, 3):
        mode = [r for r in frames if r[1] == ntx]
        old_id, _, old = mode[0]
        thresholds = np.quantile(np.abs(old[keep]), [1/3, 2/3],method="linear")
        assert 0 < thresholds[0] < thresholds[1]
        thresholds_by_mode[str(ntx)] = thresholds.tolist()
        def quantize(values):
            return np.searchsorted(thresholds, np.abs(values), side="right")
        rolled = np.roll(old,BINS//2)
        for seq, _, future in mode[1:]:
            # The encoder may access only the old CSI and one designated later tone.
            ref = future[ANCHOR]
            estimates = {"old_weights":old, "late_one_bin":old*(ref/old[ANCHOR]),
                         "flat_from_late":np.full(BINS, ref), "erased":np.zeros(BINS),
                         "halfband_rotated_plus_late":rolled*(ref/rolled[ANCHOR])}
            for arm in ARMS:
                written_rows[arm].append(quantize(estimates[arm]))
            owners.extend([len(infos)]*len(panels))
            infos.append({"mode_ntx":ntx,"write_packet":old_id,"test_packet":seq})
            prompts.append(panels)
            # Future CSI outside ANCHOR is accessible only to the scorer.
            truth_panel.append(quantize(future)[panels])
    prompts, owners, truth = np.concatenate(prompts), np.array(owners), np.concatenate(truth_panel)
    mode_per_panel = np.array([infos[i]["mode_ntx"] for i in owners])
    sets = {"overall":np.ones(len(owners), dtype=bool)}
    sets.update({f"mode_{ntx}":mode_per_panel == ntx for ntx in (1,2,3)})
    results = {}
    for arm in ARMS:
        codes = np.stack(written_rows[arm])
        gpt = decode_from_written_embeddings(prompts, native[codes], owners, weights)
        input_codes = codes[owners[:,None],prompts]
        np.testing.assert_array_equal(gpt, np.sort(input_codes, axis=1))
        results[arm] = {name:summarize(input_codes[mask],gpt[mask],truth[mask])
                        for name,mask in sets.items()}
    return {"source_commit":COMMIT,"source_sha256":EXPECTED,"checkpoint_sha256":CHECKPOINT_SHA256,
            "query_seed":QUERY_SEED,"zero_based_reference_bin":ANCHOR,
            "query_order_zero_based":order.tolist(),"thresholds_from_first_packet_by_mode":thresholds_by_mode,
            "tie_policy":"left-closed classes; threshold equality maps up; tied labels repeat",
            "actual_modes_and_packets":infos,"panels":len(owners),"distinct_bins_per_packet":len(keep),
            "withheld_bin_values":len(keep)*len(infos),"overlapping_rank_positions":int(truth.size),
            "host_table":"30 native embedding row IDs; 60 packed bits or 30 x 48 float32 entries",
            "rewriting_state":"rebuilding the table after a later reference also uses the original 30 complex CSI coefficients and the two mode thresholds; 60 bits describes only the read-only token table", 
            "measured_target_histogram_with_panel_repetitions":np.bincount(truth.ravel(),minlength=3).tolist(),
            "results":results}


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--checkpoint",type=Path,required=True)
    ap.add_argument("--data",type=Path)
    ap.add_argument("--output",type=Path)
    args=ap.parse_args()
    if args.data:
        data=args.data.read_bytes()
    else:
        with urlopen(SOURCE,timeout=30) as response:
            data=response.read()
    result=run(data,args.checkpoint)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    for arm, rows in result["results"].items():
        print(arm, rows["overall"])
