"""A3. Caller already armed the pre-import process guard. There is no fit mode."""
from contextlib import contextmanager, ExitStack
from dataclasses import replace
import gc
import hashlib
import math
import os
from pathlib import Path
import shutil
import sys
import tempfile
from unittest.mock import patch

import assemble as spec
from assemble import need
import linux_guard as g
import linux_compute as lc
from linux_smoke import check_torch, load_torch
import v2j_contract as c
from v2j_contract import A, P, T, F, C25, FULL, FIRST, TRAIN, fingerprint, canonical
from v2j_associations import direct_metadata, ordered_members

SLICES = tuple((ep, key) for ep, splits in c.SPLITS.items() for key in (TRAIN, *splits))
RESERVE = 256 * 1024 * 1024  # in addition to the largest compact temporary mapping
DIMS = ((64,307), (24,271), (4,64), (24,192))


def disk():
    path = Path(os.environ["TMPDIR"])
    need(path.is_dir() and path.resolve() == path and path == Path(tempfile.gettempdir())
         and path.stat().st_uid == os.getuid() and path.stat().st_mode & 0o077 == 0,
         "uncontrolled temporary mapping location")
    need(shutil.disk_usage(path).free >= c.BITS[FULL] + RESERVE, "insufficient temporary space")


def column_match(ep, key, fields, pins):
    names = spec.expected_keys(c, ep, key)
    name = ep + "/" + key
    need(set(fields) == set(pins) == set(names), name + ": unexpected logical fields")
    for k in names:
        need(fingerprint(fields[k]) == pins[k], name + ": design drift at " + k)
    return fingerprint(pins)


def design(au, d, ep, key, pins):
    """No old score, H, raw x or coordinate hash enters this function."""
    import torch
    info = d.info
    n = 4096 if key == TRAIN else 1024
    p = n//2
    need((ep, key) in SLICES and len(d.targets) == len(d.examples) == n
         and info["pairs"] == p and info["seed"] == c.DATA[key]
         and info["split"] == (TRAIN if key == c.ID else key), "wrong generator plan")
    expected = set(spec.FIXED) | {"coord_sha256", "sha256_x"}
    if key != TRAIN:
        expected.update(("targets", "strata", "templates"))
    need(set(info) == expected, "unclassified generator field")
    fields = {k: info[k] for k in expected - {"coord_sha256", "sha256_x"}}
    if key != TRAIN:
        need(canonical(fields["targets"]) == canonical(d.targets)
             and fields["strata"] == [e.stratum_id for e in d.examples[:p]]
             and fields["templates"] == [e.template_id for e in d.examples[:p]],
             "disconnected evaluation order")
    if ep in (A, P):
        if key == TRAIN:
            z = au.schedule(d.examples)
            need(z.dtype == torch.bool and z.shape == (40, 2048) and au.ROLE_SEED == c.SEEDS[0],
                 "role dimensions")
            # schedule() itself asserts per-stratum counts, complement and per-parent totals.
            fields["roles"] = dict(seed=au.ROLE_SEED, epochs=len(z), parents=p,
                                    swapped_per_stratum=128, odd_is_complement=True,
                                    swapped_per_parent=20, digest=au.tensor_hash(z))
        else:
            fields["earlier_first"] = [int(e.query_intervals[0][0] < e.query_intervals[1][0])
                                       for e in d.examples]
    matches = column_match(ep, key, fields, pins)
    order = [(str(e.parent_group_id), str(e.stratum_id), str(e.template_id)) for e in d.examples]
    need(order[:p] == order[p:] and len({v[0] for v in order[:p]}) == p,
         "paired parent set")
    need(all(e.endpoint == ep and e.split == info["split"] and e.member_index == int(i >= p)
             and e.donor_pair_id is None and len(e.query_intervals) == (2 if ep in (A, P) else 0)
             and e.query_intervals == d.examples[i%p].query_intervals
             and e.pair_id == d.examples[i%p].pair_id for i, e in enumerate(d.examples)),
         "member, intervention or query mismatch")
    need(canonical(d.targets) == canonical([e.target_value for e in d.examples]), "detached labels")
    coords, mask = d.coords, d.mask
    need(coords.shape == (n,116,17) and mask.shape == (n,116) and mask.dtype == torch.bool
         and coords.dtype == torch.float32 and torch.isfinite(coords).all()
         and au.tensor_hash(coords) == info["coord_sha256"]
         and not coords[:,:92,16].any() and torch.equal(coords[:p], coords[p:])
         and torch.equal(mask[:p], mask[p:]), "metadata geometry or within-pair drift")
    base = au.leg.build_phase1_token_valid_mask(d.examples)
    need(torch.equal(mask[:,:92], base) and torch.equal(mask[:,92:], base[:,64:88])
         and mask[:,92:].all(), "prefix / active-tail masks")
    au.bit_equal(coords[:,:92,:16], au.leg.build_phase1_coord_features(d.examples))
    if ep in (T, F):
        need(not coords[...,10:14].any(), "Design B query leak")
    crop = lc.prefix_meta(d)
    return dict(name=ep + "/" + key, members=n, logical_columns=len(fields),
                logical_fingerprint=matches, role_sha256=fields.get("roles",{}).get("digest"),
                ordered_members_sha256=ordered_members(d), member_order_sha256=fingerprint(order),
                targets_sha256=fingerprint(d.targets),
                windows_sha256=fingerprint([e.query_intervals for e in d.examples]),
                sha256_x=info["sha256_x"], coord_sha256=info["coord_sha256"],
                coord92_sha256=au.tensor_hash(crop.coords), mask_sha256=au.tensor_hash(mask),
                mask92_sha256=au.tensor_hash(crop.mask),
                valid_rows={FULL:int(mask.sum()), FIRST:int(base.sum())})


def bytehash(t):
    import torch
    raw = t.detach().contiguous().view(torch.uint8).numpy()
    return hashlib.sha256(memoryview(raw).cast("B")).hexdigest()


def stream(au, raw, h, weights, coords, mask, *, inverse):
    """64 rows at a time, in the same order as R5's materialized FP32 path."""
    import torch
    n = len(h)
    blocks = (*raw, h)
    need(n in (128,1024,4096) and len(blocks) == len(DIMS) and
         all(t.shape == (n,*shape) and t.dtype == torch.float32 and t.device.type == "cpu"
             for t,shape in zip(blocks,DIMS,strict=True)), "compact block mismatch")
    sha = {v:{q:hashlib.sha256() for q in c.PREC} for v in (FULL,FIRST)}
    residuals, signal = [], []
    beta, u = weights[0][1][1], weights[1][au.RECON]
    with torch.no_grad():
        for i in range(0, n, 64):
            sl = slice(i, i+64)
            x = au.legacy.synthesize(au.PACKET, [v[sl] for v in blocks], weights, mask[sl,92])
            need(x.shape == (64,116,2560) and x.dtype == torch.float32 and
                 x.device.type == "cpu" and torch.isfinite(x).all(), "invalid packet")
            x92, c92, m92 = lc.prefix_inputs(x, coords[sl], mask[sl])
            need(x92.shape[1] == c92.shape[1] == m92.shape[1] == 92, "crop geometry")
            bf = x.bfloat16()
            need(torch.isfinite(bf).all(), "nonfinite quantized packet")
            for v in (FULL,FIRST):
                for q, z in (("fp32", x), ("bf16", bf)):
                    buf = z[:,:c.WIDTHS[v]].contiguous().view(torch.uint8).numpy()
                    sha[v][q].update(memoryview(buf).cast("B"))
                    del buf
            del z
            if inverse:
                back = (bf[:,au.REL].float() / beta) @ u
                residuals.append((back - h[sl]).norm(dim=-1))
                signal.append(h[sl].norm(dim=-1))
                del back
            del x, x92, c92, m92, bf
    inv = None
    if inverse:
        err, ref = torch.cat(residuals), torch.cat(signal)
        inv = dict(relative_frobenius=float(err.norm()/ref.norm().clamp_min(1e-12)),
                   max_absolute_row_l2=float(err.max()),
                   max_relative_row_l2=float((err/ref.clamp_min(1e-12)).max()))
        need(all(math.isfinite(v) and v >= 0 for v in inv.values()), "invalid inverse")
    return {v:{q:f.hexdigest() for q,f in m.items()} for v,m in sha.items()}, inv


def parity(pp, d, raw, h, weights):
    au = pp.au
    full = pp.verify_factored_parity(A, (*raw,h), pp.factored_bases(weights), weights, d)
    full.update(variant=C25, sha256_x=d.info["sha256_x"], H128_sha256=au.tensor_hash(h))
    gc.collect()
    crop = lc.prefix_parity(pp, d, raw, h, weights)
    need(full["H128_sha256"] == crop["H128_sha256"] and
         full["sha256_x"] == crop["sha256_x"], "parity members differ")
    return {FULL:full, FIRST:crop}


@contextmanager
def closed(pp, sc):
    """Block high-level train/archive entry points as well as the two optimizer constructors."""
    from coordinate_only import no_optimizer_parity
    denied = []
    def forbidden(*args, **kwargs):
        denied.append(True)
        raise RuntimeError("A3 forbids old numerical admissions, scores and fits")
    with ExitStack() as stack:
        for obj, names in (
                (c, ("archives", "reuse")),
                (lc, ("train","direct_fit","evaluate","prepare","precheck_slice","parity",
                      "admission","admit_only","compute")),
                (sc, ("_train_arm","_evaluate","_direct","run_endpoint","startup_parity",
                      "_dataset","initialize")),
                (sc.rt, ("archives",)),
                (pp.au, ("fit","fit_a","fit_full")),
                (pp.au.p, ("fit_opt_a_probe","_fit_opt_a_probe_fast"))):
            for field in names:
                stack.enter_context(patch.object(obj, field, forbidden))
        with no_optimizer_parity(pp) as calls:
            yield calls
        need(not denied and [x["length"] for x in calls] == [116, 92],
             "forbidden call or incomplete parity")


def mock_metadata(torch, au):
    """13 purely artificial tables. Never touches an upstream data generator or checkpoint."""
    from types import SimpleNamespace as NS
    passed, rejected = [], []
    for ep,key in SLICES:
        p = 2048 if key == TRAIN else 512
        split = TRAIN if key == c.ID else key
        xs = [NS(endpoint=ep,split=split,parent_group_id="toy-parent-"+str(i),
                 stratum_id=split+"_toy_"+str(i%8),template_id="toy-template-"+str(i%5),
                 pair_id="toy-pair-"+str(i),member_index=m,donor_pair_id=None,
                 target_value=(i+1,i+4) if ep == T else (1-2*m),
                 query_intervals=((1,2),(3,6)) if ep in (A,P) else ())
              for m in range(2) for i in range(p)]
        targets = [e.target_value for e in xs]
        fields = dict(pairs=p, split=split, seed=c.DATA[key], signature_disjoint=True,
                      interval_columns_10_14_exact_zero=ep in (T,F),
                      timing_meta_equal=p if ep == T else 0,
                      phase_power_equal=p if ep == P else 0)
        if key != TRAIN:
            fields.update(targets=targets, strata=[e.stratum_id for e in xs[:p]],
                          templates=[e.template_id for e in xs[:p]])
        coords, mask = torch.zeros(2*p,116,17), torch.ones(2*p,116,dtype=torch.bool)
        info = dict(fields, sha256_x=fingerprint("toy"), coord_sha256=au.tensor_hash(coords))
        if ep in (A,P):
            if key == TRAIN:
                fields["roles"] = dict(seed=2241900,epochs=40,parents=2048,
                         swapped_per_stratum=128,odd_is_complement=True,swapped_per_parent=20,
                         digest=au.tensor_hash(au.schedule(xs)))
            else:
                fields["earlier_first"] = [1]*(2*p)
        d = au.direct.Dataset(coords,mask,xs,targets,info)
        pins = {k:fingerprint(v) for k,v in fields.items()}
        mock_leg = NS(build_phase1_token_valid_mask=lambda x:torch.ones(len(x),92,dtype=torch.bool),
                      build_phase1_coord_features=lambda x:torch.zeros(len(x),92,16))
        with patch.object(au, "leg", mock_leg):
            result = design(au,d,ep,key,pins)
            passed.append(result["logical_columns"])
            if (ep,key) == (T,c.PROMO):
                d.mask[0,-1] = False
                try:
                    design(au,d,ep,key,pins)
                except ValueError as exc:
                    need(str(exc) == "metadata geometry or within-pair drift", "wrong mask refusal")
                    rejected.append("unpaired_tail_mask")
                else:
                    raise ValueError("admitted invalid mask")
                d.mask[0,-1] = True
                d.examples[0],d.examples[1] = d.examples[1],d.examples[0]
                try:
                    design(au,d,ep,key,pins)
                except ValueError as exc:
                    need(str(exc) == "disconnected evaluation order", "wrong order refusal")
                    rejected.append("reordered_evaluation")
                else:
                    raise ValueError("admitted invalid order")
        for k in fields:
            bad = dict(pins)
            bad[k] = "0"*64
            try:
                column_match(ep,key,fields,bad)
            except ValueError as exc:
                need(str(exc).endswith("design drift at " + k), "wrong mutation refusal")
                rejected.append(k)
            else:
                raise ValueError("admitted corrupt logical column")
    return dict(toy_tables=len(passed), toy_columns=sum(passed), matching_failures=len(rejected),
                waveform_generator_calls=0, masks_and_legacy_coords="artificial")


def synthesis(torch, pp, sc):
    """Compare a streamed pair to an independent explicit full materialization."""
    from synthetic_path import synthetic_inputs
    au = pp.au
    disk()
    with synthetic_inputs(torch, pp, sc) as fx, closed(pp, sc) as calls:
        metadata = mock_metadata(torch,au)
        gc.collect()
        d, _ = au.generate(A, TRAIN, set())
        raw, h, weights = fx.raw, fx.h, fx.weights
        coords, mask = d.coords[:128], d.mask[:128]
        digests, inv = stream(au, raw, h, weights, coords, mask, inverse=True)
        full = au.legacy.synthesize(au.PACKET, [*raw,h], weights, mask[:,92])
        # Equality with stock hashing and round_trip, including the inactive rows in this
        # artificial fixture. No claim its random projection satisfies orthogonality.
        for view in (FULL,FIRST):
            for q in c.PREC:
                chosen = full if q == "fp32" else full.bfloat16()
                need(bytehash(chosen[:,:c.WIDTHS[view]]) == digests[view][q], "streaming hash")
                del chosen
        direct = au.round_trip(full[:,au.REL], h, weights[1][au.RECON], weights[0][1][1])
        need(canonical(inv) == canonical(direct), "streaming inverse")
        del full
        test = parity(pp, d, raw, h, weights)
    return dict(slices=[], synthetic_only=True, checkpoint_reads=0, compact_rows=128,
                packet_sha256=digests, metadata_controls=metadata, synthetic_inverse_checked=True, parity=test, absorptions=calls)


def load_reference(torch, au, cache, anchor):
    import basis as b
    def guard():
        check_torch(torch)
        need(not torch.is_autocast_enabled("cpu"), "CPU autocast")
    guard()
    need(os.environ["STAGE14_PUBLIC_CACHE_DIR"] == str(cache)
         and b.R5 == spec.LINUX_U and au.RECON == b.RECON, "reference contract")
    files = b.prehash(cache, c)
    src, qr, provenance = b.observe_sources(au, files, torch, guard)
    weights = au.bases(qr, src)
    u = weights[1][au.RECON]
    need(u.shape == (2560,192) and weights[0][1][1] == float(qr.spec_proj.beta) == c.BETA,
         "reference geometry")
    trace = b.trace_u(src[au.RECON].orth_proj, u, torch, au.tensor_hash)
    old = anchor["result"]
    need(trace["original_au_bases_sha256"] == spec.LINUX_U and
         canonical(trace) == canonical({k:old[k] for k in trace}), "Linux U trace drift")
    need(canonical(provenance) == canonical(old["provenance"])
         and b.prehash(cache, c) == files, "source provenance changed")
    guard()
    return qr, weights, dict(linux_U=spec.LINUX_U, beta=c.BETA, checkpoint_sha256=b.SHA,
                             trace_sha256=fingerprint(trace), signs=trace["signs"],
                             provenance_sha256=fingerprint(provenance), passed=True)


def slice_once(torch, pp, sc, ep, key, seen, qr, weights, pins):
    au = pp.au
    d, xs = au.generate(ep, key, seen)
    row = design(au, d, ep, key, pins)
    n = row["members"]
    need(len(xs) == n and all(x.waveform.shape == (8192,) and x.waveform.dtype.name == "complex64"
                               for x in xs), "wrong waveform")
    disk()
    sample = None
    with sc.banks(xs, qr, d, (C25,)) as (raw, sketches):
        h = sketches[C25]
        need(set(sketches) == {C25} and not xs and d.info["H_sha256"] == {C25: au.tensor_hash(h)}
             and sum(x.numel()*4 for x in (*raw,h)) == c.BITS[FULL]*n//4096, "bank/row count")
        row.update(H_sha256=d.info["H_sha256"][C25], compact_raw_sha256=[au.tensor_hash(t) for t in raw])
        if ep == T and key != TRAIN:
            direct_metadata(au, au.isolated_coords(replace(d)), h, row)
        hashes, inv = stream(au, raw, h, weights, d.coords, d.mask, inverse=(key != TRAIN))
        row.update(packet_sha256=hashes, bf16_Ut_inverse=inv)
        need(key == TRAIN or 0 < inv["relative_frobenius"] < 0.01, "BF16 inverse gate")
        if (ep,key) == (A,TRAIN):
            sample = ([v[:128].clone() for v in raw], h[:128].clone())
        del h
    # No borrowed pointer into the closed mapping.
    if sample is not None:
        row["parity"] = parity(pp, d, *sample, weights)
    return row


def execute(args, anchor, progress):
    need(g.GUARD and "torch" not in sys.modules, "worker must import guarded CPU Torch once")
    m, verify = c.bound_sources()
    need(m["head"] == c.PIN and verify._cpu_build() == c.TORCH and "torch" not in sys.modules,
         "unexpected source or CPU build")
    torch = load_torch()
    from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
    sc, au = verify.sc, pp.au
    old = anchor["result"]
    need(torch.backends.cpu.get_cpu_capability() == old["cpu_capability"]
         and torch.version.git_version == old["torch_git"]
         and spec.sha(torch.__config__.show().encode()) == old["torch_config_sha256"]
         and tuple(au.DIMS) == DIMS and canonical(pp.V2I_ABSORB_CFG) == canonical(c.CFG)
         and pp.COMPACT_BYTES == c.BITS[FULL] and au.SEEDS == c.DATA
         and au.FIT_SEED == au.ROLE_SEED == au.p.PHASE2_PROBE_FIT_SEED == c.SEEDS[0],
         "CPU ABI, dimensions or method drift")
    check_torch(torch)
    if args.action == "synthetic":
        return synthesis(torch, pp, sc)
    need(args.action == "issue", "not an A3 action")
    import basis as b
    logical = c.parse(spec.read(spec.ROOT/"logical.json"))["slices"]
    with closed(pp, sc) as calls:
        progress("linux_basis")
        qr, weights, provenance = load_reference(torch, au, args.cache, anchor)
        rows, seen = [], {}
        for ep, key in SLICES:
            name = ep + "/" + key
            check_torch(torch)
            progress(name, rows)
            row = slice_once(torch, pp, sc, ep, key, seen.setdefault(ep,set()), qr, weights,
                             logical[name])
            rows.append(row)
            gc.collect()
            check_torch(torch)
        progress("post_hash", rows)
        b.prehash(args.cache, c)
        need(au.tensor_hash(weights[1][au.RECON]) == spec.LINUX_U, "final U drift")
    return dict(slices=rows, synthetic_only=False, reference=provenance, absorptions=calls)
