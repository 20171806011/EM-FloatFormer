"""External-scoring unit checks using ONLY the already public first DEV pair.

No new pages generated, no projector, no challenge to a reader, no holdout.
All hashes tagged as synthetic fixtures; no claim of an actual recording.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import development as dev
import external_capture as ext


def reject(fn, reason):
    try:
        fn()
    except ext.Stop as ex:
        if str(ex)!=reason:
            raise
    else:
        raise AssertionError("accepted "+reason)


def test():
    refs, pair, _ = dev.make(2126101,0,5056)
    x, truth = pair[0]
    data = x.tobytes()
    stub = ext.digest(b"TEST-ONLY-SYNTHETIC-NOT-A-REAL-RECEIVER")
    m = dict(recording_kind="receiver_noise_with_staged_pilots",
             recording_unit_sha256=stub, license_evidence_sha256=stub,
             partition_lock_sha256=stub, acquisition_protocol_sha256=stub,
             page_sha256=ext.digest(data), verified_lawful_offline_use=True,
             independent_unit=True, unexposed_not_reserved=True, complete_gapless=True,
             sample_rate_hz=1, format="complex64_le_8192",
             precommitted_full_page_not_event_crop=True)
    kind = ext.admit(data,m)
    reject(lambda:ext.admit(data[:-1],m), "LENGTH")
    reject(lambda:ext.admit(data,dict(m,unexposed_not_reserved=False)), "MISSING_ATTESTATION")
    reject(lambda:ext.admit(data,dict(m,side_label="x")), "CAPTURE_SCHEMA")
    reject(lambda:ext.admit(data,dict(m,page_sha256=stub)), "CAPTURE_DIGEST")
    reject(lambda:ext.admit(b"\x00\x00\x80\x7f"+data[4:],m), "NONFINITE")
    # Degenerate two-boundary framing is rejected, not a fictitious zero runner.
    reject(lambda:ext.raw_oracle(data[:8]+bytes(len(data)-8),refs["A"].tobytes(),None),
           "NO_DISTINCT_RUNNER")
    for key, ref in refs.items():
        raw = ref.tobytes()
        t = dict(page_sha256=ext.digest(data),reference_sha256=ext.digest(raw),
                 label_source_sha256=stub, truth_fixed_before_reveal=True,
                 start_or_null=truth.get(key), duration=769,label_type="hybrid_staged")
        r = ext.check_truth(data,raw,t,kind)
        peak,gap,_,n = dev.raw_scores(x,ref)
        assert r["raw_gate"] and r["peak"]==float(peak) and r["gap"]==float(gap)
        assert r["eligible"]==n and r["full_lags"]==7424
        reject(lambda:ext.check_truth(data,raw,dict(t,label_type='physical_independent'),kind),
               "LABEL_KIND")
    assert not ext.raw_oracle(data,refs["A"].tobytes(),truth["A"]+1)["raw_gate"]
    print("PASS DEV-only: 4 exact oracle comparisons; shifted truth failed; malformed input checks passed")


if __name__=="__main__":
    test()
