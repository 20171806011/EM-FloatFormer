"""Supplement after natural fixed-index matching attrition; see reserve protocol."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path

from reference_provenance import FREQS, SNRS, FS, FAR, NEAR, LABELS, covariance, evaluate, iq, moments, np, power, samples


def choose_marginal_match(old, donors):
    """Select one unmodified candidate per anchor using only two marginal distances."""
    cov_a = covariance(iq(old))
    p_a = power(old)
    candidates, costs = [], []
    for z in donors:
        candidates.append(z)
        d1 = abs(10*np.log10(power(z)/p_a))
        d2 = np.linalg.norm(covariance(iq(z))-cov_a, axis=(1,2))/np.linalg.norm(cov_a,axis=(1,2))
        costs.append((d1/.75 + d2/.20, (d1<=.75)&(d2<=.20)))
    cost = np.asarray([v[0] for v in costs])
    valid = np.asarray([v[1] for v in costs])
    ix = np.argmin(np.where(valid.any(axis=0)[None,:] & ~valid,np.inf,cost),axis=0)
    return np.asarray(candidates)[ix,np.arange(len(old))]


def build(data):
    anchors = int(8.70*FS) + 8192*np.arange(240)
    quiet = int(.865*FS) + 768*np.arange(240)
    panels = {"cross_session": [], "presignal": []}
    audit = {}
    for freq,snr in itertools.product(FREQS,SNRS):
        sid = f"f{freq}_snr{snr}_QPSK"
        def stream(f):
            return np.memmap(data/f"f{f}_snr{snr}_QPSK"/"file_1.dat",mode="r",dtype="<c8")
        target = stream(freq)
        old = samples(target, anchors)
        common = [moments(old,z) for z in (old,samples(target,anchors+NEAR),samples(target,anchors+FAR))]
        donor_pool = []
        for other in FREQS:
            if other == freq:
                continue
            parity = [f for f in FREQS if f != other].index(freq)
            donor = stream(other)
            for lag in range(4096+256*parity,7937,512):
                donor_pool.append(samples(donor,anchors+lag))
        quiet_pool = [samples(target, quiet+k) for k in (0,256)]
        audit[sid] = {}
        for category, pool in (("cross_session",donor_pool),("presignal",quiet_pool)):
            wrong = choose_marginal_match(old,pool)
            rows = np.stack(common+[moments(old,wrong)],axis=1)
            match = ((rows[:,:,0]<=.75)&(rows[:,:,1]<=.20)).all(axis=1)
            panels[category].append((snr,sid,rows[match],np.flatnonzero(match)))
            audit[sid][category] = {"retained_anchor_indices": np.flatnonzero(match).tolist(),
                                    "n_retained": int(match.sum()),
                                    "max_retained_abs_power_db": float(rows[match,:,0].max()) if match.any() else None,
                                    "max_retained_rel_covariance": float(rows[match,:,1].max()) if match.any() else None}
    return audit,panels


def two_snr(panel):
    result = {}
    for source,target in ((10,20),(20,10)):
        split = []
        for snr,sid,rows,indices in panel:
            if snr == target:
                split.append((snr,sid,rows,indices))
            if snr == source:
                for group,mask in (("source_early",indices<=91),("source_late",indices>=140)):
                    split.append((group,sid,rows[mask],indices[mask]))
        result[str(target)] = evaluate(split,units=(target,"source_early","source_late"),
                                       group_unit="subset",mixed=False,first_only=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cttc-data",type=Path,required=True)
    parser.add_argument("--output",type=Path,default=Path(__file__).with_name("reference_reserve_results.json"))
    args = parser.parse_args()
    protocol = Path(__file__).with_name("REFERENCE_RESERVE_PROTOCOL.md").read_bytes().replace(b"\r\n",b"\n")
    audit,panels = build(args.cttc_data)
    feasibility = two_snr(panels["cross_session"])
    high = [name for name in LABELS if all(
        (x["combined"]["pooled"] is not None and
         x["combined"]["pooled"]["high_confidence"][name]["count"] >= 20 and
         x["combined"]["pooled"]["high_confidence"][name]["precision"] >= .90)
        for x in feasibility.values())]
    supplement = Path(__file__).with_name("REFERENCE_TWO_SNR_PROTOCOL.md").read_bytes().replace(b"\r\n",b"\n")
    result = {"class_order": LABELS, "protocol_sha256_lf":hashlib.sha256(protocol).hexdigest(),
              "input":"original ADC; subsequent independent time holdout; retrieval constructed",
              "audit":audit,"panels":{k:evaluate(v,units=SNRS,group_unit="nominal_dB",mixed=False) for k,v in panels.items()},
              "exploratory_two_snr_protocol_sha256_lf":hashlib.sha256(supplement).hexdigest(),
              "exploratory_two_snr_by_test_dB":feasibility,"two_snr_combined_high_confidence_classes":high}
    with args.output.open("w",encoding="utf8",newline="\n") as out:
        json.dump(result,out,indent=2,allow_nan=False)
        out.write("\n")


if __name__=="__main__":
    main()
