"""CPU causal pilot reacquisition and held-out transfer. See RECOVERY_PROTOCOL.md."""
import argparse
import hashlib
import json
import os
import sys
import types
import zipfile
from pathlib import Path

for thread_var in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[thread_var] = "1"

import numpy as np
from scipy.io import loadmat
from scipy.special import logsumexp

EPS = 1e-18
HERE = Path(__file__).resolve().parent


def load_ofdm(path):
    """Read the SHA-verified Stage 8 dataset directly from its contiguous tensor storage."""
    with zipfile.ZipFile(path) as archive:
        prefix = "ofdm_testset_4_8_sdr/data/"
        def read(index, dtype, shape):
            return np.frombuffer(archive.read(prefix+str(index)),dtype).reshape(shape)
        iq = np.stack([read(j,"<c8",(14,128)) for j in range(742)]).astype(np.complex128)
        labels = np.stack([read(j+742,"<f4",(1400,4)) for j in range(742)])
    assert np.all((labels==0)|(labels==1))
    labels = labels.astype(np.int8)
    pilot = np.array([13,21,29,37,45,53,61,69,77,85,93,101,109,114])
    used = np.r_[13:64,65:115]
    coords = [(j,k) for j in range(14) for k in used if j != 2 or k not in pilot]
    levels = np.array([-3,-1,1,3])/np.sqrt(10)
    alphabet = np.array([a+1j*b for a in levels for b in levels])
    ds = types.SimpleNamespace(iq=iq,labels=labels,tx_syms=alphabet[labels @ np.array([8,4,2,1])])
    od = types.SimpleNamespace(PILOT_SCS_14=pilot,USED_SCS=used,DATA_COORDS_128=np.array(coords),
        PILOT_TX_14=np.resize(.7*np.array([-1-1j,-1+1j,1-1j,1+1j]),14),PILOT_SYM=2,
        CONST16=alphabet,BITS16=np.array([[(i>>s)&1 for s in [3,2,1,0]] for i in range(16)]))
    return ds, od


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def ls(x, y):
    return np.vdot(x, y) / max(float(np.vdot(x, x).real), EPS)


def local_cubic(values, positions):
    idx = np.floor(positions).astype(int)
    u = positions-idx
    return (values[idx-1]*(-u*(u-1)*(u-2)/6)
            +values[idx]*((u+1)*(u-1)*(u-2)/2)
            -values[idx+1]*((u+1)*u*(u-2)/2)
            +values[idx+2]*((u+1)*u*(u-1)/6))


def bit_llr(y, h, noise, constellation, mapping):
    l = -abs(y[:, None] - np.broadcast_to(h, y.shape)[:, None] * constellation) ** 2 / max(noise, EPS)
    return np.column_stack([logsumexp(l[:, b == 1], axis=1) - logsumexp(l[:, b == 0], axis=1)
                            for b in mapping.T])


def metrics(llr, bits):
    bits = bits.astype(np.int16)
    llr = np.broadcast_to(llr, bits.shape)
    return np.array([bits.size, np.logaddexp(0, (1 - 2 * bits) * llr).sum(),
                     ((llr > 0) != bits).sum(), (llr == 0).sum(),
                     np.sum(((llr > 0) != bits) * (llr != 0)) + 0.5 * np.sum(llr == 0)])


def pack(rows):
    if not rows:
        return {"bits": 0}
    v = np.sum(rows, axis=0)
    return dict(bits=int(v[0]), nll=float(v[1]/v[0]), ber=float(v[2]/v[0]),
                ties=int(v[3]), tie_randomized_ber=float(v[4]/v[0]))


def ofdm_recovery(ds, od):
    p, x = od.PILOT_SCS_14, od.PILOT_TX_14
    k = od.USED_SCS
    rs, ks = od.DATA_COORDS_128.T
    pos = np.searchsorted(k, ks)
    hp = ds.iq[:, od.PILOT_SYM, p] / x

    def score(h):
        a = np.interp(p[1::2], p[::2], h[::2])
        b = np.interp(p[::2], p[1::2], h[1::2])
        return float((sum(abs(a-h[1::2])**2)+sum(abs(b-h[::2])**2))/max(sum(abs(h)**2), EPS))

    threshold = float(np.quantile([score(h) for h in hp[:340]], .95))
    old = np.interp(k, p, hp[634])
    track = old.copy()
    lock_lost, abandoned, good = False, False, 0
    records, history, pending, revisions = [], {}, [], []
    unchanged_count = checked_count = 0
    for t in range(635, 686):
        h = hp[t]
        conflict = score(h) > threshold
        fresh = np.interp(k, p, h)
        if conflict:
            lock_lost, abandoned, good = True, True, 0
        else:
            good += 1
        reacquired = bool(lock_lost and good >= 2)
        if reacquired:
            lock_lost = False
        if not lock_lost:
            track = fresh
        if not abandoned:
            old = fresh
        blind = old * ls(old[np.searchsorted(k, p)], h)
        prior_hashes = {j:hashlib.sha256(a.tobytes()).digest() for j,a in history.items()}
        y = ds.iq[t, rs, ks]
        noise = float(np.mean(abs(ds.iq[t][:, np.r_[0:6, 122:128]])**2))
        ll_old = bit_llr(y, blind[pos], noise, od.CONST16, od.BITS16)
        zero = np.zeros_like(ll_old)
        ll_lock = zero if lock_lost else bit_llr(y, track[pos], noise, od.CONST16, od.BITS16)
        ll_gate = zero if conflict else ll_old
        revise_now = pending.copy() if reacquired else []
        for j in revise_now:
            # Only late public pilots and the buffered old public pilots/payload enter this revision.
            hj = fresh*ls(fresh[np.searchsorted(k,p)],hp[j])
            zj = ds.iq[j,rs,ks]
            n0j = float(np.mean(abs(ds.iq[j][:,np.r_[0:6,122:128]])**2))
            revised = bit_llr(zj,hj[pos],n0j,od.CONST16,od.BITS16)
            previous = history[j]
            history[j] = revised
            # The attached evaluator reads labels only after both LLR versions exist.
            revisions.append({"tti":j,"arrival_tti":t,
                              "before":metrics(previous,ds.labels[j]).tolist(),
                              "after":metrics(revised,ds.labels[j]).tolist()})
        if reacquired:
            pending.clear()
        if lock_lost:
            pending.append(t)
        scoped = set(prior_hashes)-set(revise_now)
        passed = sum(hashlib.sha256(history[j].tobytes()).digest()==prior_hashes[j] for j in scoped)
        if revise_now:
            checked_count += len(scoped)
            unchanged_count += passed
        history[t] = ll_lock.copy()
        arms = {"old": ll_old, "abandon": zero if abandoned else ll_old,
                "relock": ll_lock, "instant_gate": ll_gate}
        records.append({"tti": t, "conflict": bool(conflict), "score": score(h),
                        "reacquired": reacquired, "history_checked": len(scoped),
                        "history_identical": passed,
                        "arms": {a: metrics(l, ds.labels[t]).tolist() for a,l in arms.items()}})
    regions = {}
    for tag, a, b in [("before",635,654), ("burst",655,665), ("after",666,685)]:
        rows = [r for r in records if a <= r["tti"] <= b]
        regions[tag] = {arm: pack([r["arms"][arm] for r in rows]) for arm in arms}
    return {"threshold": threshold, "records": records, "regions": regions,
            "history_comparisons": sum(r["history_checked"] for r in records),
            "history_identical": sum(r["history_identical"] for r in records),
            "backlog_revisions":revisions,"still_pending":pending,
            "non_target_checks_at_revision":checked_count,
            "non_target_identical_at_revision":unchanged_count}


def envelope_score(y):
    blocks = (abs(y[8:120])**2).reshape(7, 16).mean(axis=1)
    return float(np.var(blocks)/max(np.mean(blocks)**2, EPS))


def cttc_recovery(train_scores, packets):
    threshold = float(np.quantile(train_scores, .95))
    table, events, final_history = {}, [], {}
    constellation = np.array([1+1j, 1-1j, -1+1j, -1-1j])/np.sqrt(2)
    mapping = np.column_stack([constellation.real < 0, constellation.imag < 0])
    for unit_id, y, xknown, truth, noise in packets:
        conflict = bool(envelope_score(y) > threshold)
        h0 = ls(xknown[:6], y[:6])
        mid = ls(xknown[6:8], y[126:128])
        rate = np.angle(mid*np.conj(h0))/124.
        first_idx, late_idx = np.arange(8,126), np.arange(128,254)
        ll_first = bit_llr(y[first_idx],h0,noise,constellation,mapping)
        published = np.zeros_like(ll_first) if conflict else ll_first.copy()
        prior = {k:hashlib.sha256(v.tobytes()).digest() for k,v in final_history.items()}
        final_history[unit_id] = published.copy()
        ll_old = bit_llr(y[late_idx],h0,noise,constellation,mapping)
        h_new = mid*np.exp(1j*rate*(late_idx-126.5))
        ll_new = bit_llr(y[late_idx],h_new,noise,constellation,mapping) if conflict else ll_old
        if conflict:
            h_early = mid*np.exp(1j*rate*(first_idx-126.5))
            final_history[unit_id] = bit_llr(y[first_idx],h_early,noise,constellation,mapping)
        for region, idx, arms in [
            ("early",first_idx,{"old":ll_first,"abandon":published,"relock":published}),
            ("late",late_idx,{"old":ll_old,"abandon":np.zeros_like(ll_old) if conflict else ll_old,
                              "relock":ll_new}),
            ("early_revisited",first_idx,{"old":ll_first,"abandon":published,"relock":final_history[unit_id]})]:
            b = np.column_stack([truth[idx].real < 0,truth[idx].imag < 0])
            for cohort in (["all","conflict"] if conflict else ["all","unflagged"]):
                for arm, l in arms.items():
                    table.setdefault((cohort,region,arm),[]).append(metrics(l,b))
        events.append({"id": unit_id, "conflict": conflict, "score": envelope_score(y),
                       "nontarget_checked_at_revision":len(prior) if conflict else 0,
                       "nontarget_identical_at_revision":sum(hashlib.sha256(final_history[k].tobytes()).digest()==v
                                                              for k,v in prior.items()) if conflict else 0})
    return {"threshold":threshold, "events":events,
            "conflict_count":sum(r["conflict"] for r in events),
            "regions":{"/".join(k):pack(v) for k,v in table.items()}}


def transfer_packet(t, x, y, h0, tc, hc, te, he, group, noise_floor=0.0):
    """The masks select disjoint fit, gate and score coordinates prior to calling."""
    u = t - np.mean(t)
    poly = np.array([x*u**j for j in range(4)]).T
    coef1 = np.linalg.lstsq(poly,y,rcond=None)[0]
    phys = poly[:,:2]
    beta = np.linalg.lstsq(phys,y,rcond=None)[0]
    om2 = float((beta[1]/(beta[0]+EPS)).imag)
    dev = np.column_stack([np.ones(len(t)), x*np.exp(2j*np.pi*3.1*t)])
    trend = np.column_stack([x*u**j for j in range(2,6)])
    core = np.column_stack([phys,dev])
    resid = trend - core @ (np.linalg.pinv(core) @ trend)
    U,S,_ = np.linalg.svd(resid,full_matrices=False)
    pkt = U[:, S > 1e-10 * max(np.linalg.norm(trend),1.)]
    nuis = np.column_stack([dev,pkt])
    proj = np.eye(len(t))-nuis @ np.linalg.pinv(nuis)
    design = proj @ phys
    gram_inv = np.linalg.pinv(design.conj().T @ design+1e-9*np.eye(2))
    w = gram_inv @ design.conj().T @ (proj @ (y-h0*x))
    h3 = h0+w[0]
    dof = len(t)-np.linalg.matrix_rank(nuis)-np.linalg.matrix_rank(design)
    if dof <= 0 and noise_floor <= 0:
        raise ValueError("GLS variance requires positive residual freedom or independent noise calibration")
    var = max(noise_floor,np.linalg.norm(proj @ (y-phys @ np.array([h3,w[1]])))**2/max(dof,1))
    se = np.sqrt(max(0.,var*gram_inv[1,1].real))/max(abs(h3),EPS)
    om3_raw = float((w[1]/(h3+EPS)).imag)
    om3 = .9*np.sign(om3_raw)*max(0.,abs(om3_raw)-max(.08,se))
    yc = h3*np.exp(1j*om3*(tc-t.mean()))
    gate = bool(np.mean(abs(yc-hc)**2) < np.mean(abs(h0-hc)**2))
    d = te-t.mean()
    norm = max(float(np.mean(abs(he)**2)), EPS)
    def risk(pred):
        return float(np.mean(abs(pred-he)**2)/norm)
    return {"group":group, "om":om2, "base":risk(h0),"residual_complex_dof":int(dof),
            "t1":risk(np.polynomial.polynomial.polyval(d,coef1)),
            "t3":risk(h3*np.exp(1j*om3*d)), "gate":gate,
            "t2_args":(beta[0],d,he,norm)}


def transfer_summary(prior, rows):
    scores, groups, ablations = [], {}, []
    for r in rows:
        h,d,he,norm = r["t2_args"]
        r2 = float(np.mean(abs(h*np.exp(1j*(.35*r["om"]+.65*prior)*d)-he)**2)/norm)
        gains = np.array([r["base"]-r["t1"],r["base"]-r2,r["base"]-r["t3"],
                          (r["base"]-r["t3"]) if r["gate"] else 0.])
        scores.append(gains)
        ablations.append([r["base"]-float(np.mean(abs(h*np.exp(1j*f*r["om"]*d)-he)**2)/norm)
                          for f in (.35,1.)])
        groups.setdefault(r["group"],[]).append(gains)
    scores = np.array(scores)
    group_means = {k:np.mean(v,axis=0).tolist() for k,v in groups.items()}
    return {"sample_count":len(rows),"source_phase_rate":prior,
            "mean_baseline_risk":float(np.mean([r["base"] for r in rows])),
            "mean_gain":np.mean(scores,axis=0).tolist(),
            "negative_fraction":np.mean(scores<0,axis=0).tolist(),
            "T2_zero_prior_and_target_only_gain":np.mean(ablations,axis=0).tolist(),
            "zero_residual_complex_dof_count":sum(r["residual_complex_dof"]<=0 for r in rows),
            "fallback_fraction":float(np.mean([not r["gate"] for r in rows])),
            "cluster_means":group_means}


def ofdm_transfer(ds, od):
    p, x = od.PILOT_SCS_14, od.PILOT_TX_14
    gate = np.arange(14)%4 == 1
    # Score raw received symbols vs evaluator-only TX symbols at nonpilot RE.
    rs, ks = od.DATA_COORDS_128.T
    scale = lambda k: (k-13)/101.
    ret = {"train":[], "test":[]}
    for tag,ids in [("train",range(0,340,4)),("test",range(502,742))]:
        for t in ids:
            y = ds.iq[t,od.PILOT_SYM,p]
            h0 = ls(x[~gate][:2],y[~gate][:2])
            r = transfer_packet(scale(p[~gate]),x[~gate],y[~gate],h0,scale(p[gate]),y[gate]/x[gate],
                                scale(ks),ds.iq[t,rs,ks]/ds.tx_syms[t],f"block{(t-502)//20:02}")
            ret[tag].append(r)
    return ret


def pluto_transfer(path):
    hdr = np.tile(np.array([1,1,1,1,1,-1,-1,1,1,-1,1,-1,1])*(.707+.707j),2)
    rx = loadmat(path,variable_names=["Rx_data"])["Rx_data"]
    if rx.shape == (7560,7096):
        rx = rx.T
    assert rx.shape == (7096,7560)
    def symbols(v):
        v = np.asarray(v,dtype=np.complex128)
        omega = np.angle(np.vdot(v[:-2520],v[2520:]))/2520
        r = v*np.exp(-1j*omega*np.arange(len(v)))
        # The sync correlator reads exactly 13 publicly known header symbols.
        line = r.reshape(-1,20).T
        s = np.lib.stride_tricks.sliding_window_view(line[:,:138],13,axis=1)
        s2 = np.lib.stride_tricks.sliding_window_view(line[:,126:264],13,axis=1)
        score = abs((s+s2) @ hdr[:13].conj()) / np.sqrt(np.maximum((abs(s)**2+abs(s2)**2).sum(-1),EPS))
        offset = int(np.argmax(score.T))
        return v[offset+np.arange(26)*20]
    ret = {"train":[], "test":[]}
    fit = np.arange(0,21,2)
    ck = np.arange(7,21,2)
    te = np.arange(21,26)
    assert not (set(ck) & (set(fit)|set(range(6))|set(te)))
    for tag,ids in [("train",range(3500,4500,10)),("test",range(4800,7040,5))]:
        for i in ids:
            y = symbols(rx[i])
            h0 = ls(hdr[:6],y[:6])
            ret[tag].append(transfer_packet(fit/25,hdr[fit],y[fit],h0,ck/25,y[ck]/hdr[ck],
                                            te/25,y[te]/hdr[te],f"block{(i-4800)//140:02}"))
    return ret


def main(args):
    manifest = json.loads((HERE/"recovery_inputs.json").read_text())
    for rel, value in manifest.items():
        if digest(args.data_root/rel) != value:
            raise ValueError("Data integrity failure in "+rel)
    print("Verified 12 recording hashes.",flush=True)
    if args.ofdm_code is not None:
        reader=(args.ofdm_code/"ofdm_data.py").read_bytes().replace(b"\r\n",b"\n")
        if hashlib.sha256(reader).hexdigest() != "efe7a75192d1f9885d5cd00854766947ab84323c7cba149dd82ca38e486d486e":
            raise ValueError("Unexpected upstream OFDM reader version")
    sys.path.insert(0,str(args.cttc_code.parent))
    from realdata_cttc_qpsk import adapter as ca
    ofdm, od = load_ofdm(args.data_root/"ofdm"/"ofdm_valset_4_8_sdr.pth")
    out = {"ofdm_recovery":ofdm_recovery(ofdm,od)}
    panels = {"OFDM":ofdm_transfer(ofdm,od),
              "Pluto":pluto_transfer(args.data_root/"pluto"/"QPSKlink.mat")}
    print("Processed OFDM and Pluto.",flush=True)
    cdir = args.data_root/"cttc"/"work"
    _,even,odd = ca.load_source_qpsk(cdir/"sources")
    train_scores, f708 = [], []
    for name, mhz, db, hint in ca.ALL_CAPTURES:
        anchor = ca.anchor_capture(cdir/"data",name,mhz,db,hint,even,odd)
        ds = ca.extract_packets_for_capture(cdir/"data",anchor,even,odd,
                                            per_loop_counts={"train":(20,4),"dev":(12,4),"test":(20,4)})
        ca.verify_zero_leakage(ds)
        panels[name] = {"train":[], "test":[]}
        for tag in ["train","test"]:
            for pkt in ds[tag]["target"]:
                grid = 32+pkt.frac_rx_offset+np.arange(256)*4
                y = local_cubic(pkt.y_iq_4x,grid)
                x = pkt.x_known
                if tag=="train" and mhz in [433,2450] and db==10:
                    train_scores.append(envelope_score(y))
                if tag=="test" and mhz==708 and db==10:
                    f708.append((pkt.unit_id,y,x,pkt.x_all_true,pkt.bg_noise_var))
                fit,ck,te = ca.KNOWN_IDX[:8],ca.KNOWN_IDX[8:],ca.HOLDOUT_IDX
                h0 = ls(x[:6],y[:6])
                panels[name][tag].append(transfer_packet(fit/255,x[:8],y[fit],h0,ck/255,y[ck]/x[8:],
                                                         te/255,pkt.h_offline_ref[te],pkt.cluster_id,pkt.bg_noise_var))
                if tag == "test":
                    # Re-evaluate the same frozen estimators on noisy, independently masked probe symbols.
                    panels[name][tag][-1]["masked_probe"] = transfer_packet(
                        fit/255,x[:8],y[fit],h0,ck/255,y[ck]/x[8:],
                        te/255,y[te]/pkt.x_all_true[te],pkt.cluster_id,pkt.bg_noise_var)
        print("Processed "+name+".",flush=True)
    out["cttc_recovery"] = cttc_recovery(train_scores,f708)
    sessions = [k for k in panels if k.startswith("f")]
    transfer = {}
    for target in panels:
        sources = {"CTTC":sessions, "Pluto":["Pluto"], "OFDM":["OFDM"]}
        if target in sessions:
            sources["CTTC_LOSO"] = [s for s in sessions if s != target]
            del sources["CTTC"]
        for source, names in sources.items():
            if target in names:
                continue
            prior = float(np.mean([np.mean([r["om"] for r in panels[s]["train"]]) for s in names]))
            transfer[source+"->"+target] = transfer_summary(prior,panels[target]["test"])
            if target in sessions:
                transfer[source+"->"+target]["masked_noisy_probes"] = transfer_summary(
                    prior,[r["masked_probe"] for r in panels[target]["test"]])
    out["transfer"] = {"tier_order":["T1","T2","T3","T3_gated"],"direction":transfer}
    args.output.write_text(json.dumps(out,sort_keys=True,allow_nan=False,indent=1)+"\n",encoding="utf8",newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-root",type=Path,required=True)
    parser.add_argument("--cttc-code",type=Path,required=True)
    parser.add_argument("--ofdm-code",type=Path,help="Optional independent baseline reader version check")
    parser.add_argument("--output",type=Path,default=HERE/"results"/"recovery.json")
    main(parser.parse_args())
