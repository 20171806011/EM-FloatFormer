#!/usr/bin/env python3
"""Separate pinned CPU raw FFT/adjacent coherence check, no encoder or model."""
import hashlib
import json
from pathlib import Path
import sys

from stimulus import GAINS,STARTS,build
from truth import SCALES

def need(ok,message):
    if not ok:
        raise RuntimeError(message)

def equal(torch,a,b):
    return torch.equal(a.contiguous().view(torch.uint8),b.contiguous().view(torch.uint8))

def maximum_gap(torch,a,b):
    return float((a-b).abs().max())

def main():
    import torch
    need(sys.byteorder=="little" and torch.version.cuda is None and torch.__version__=="2.14.1+cpu",
         "pinned CPU FFT")
    torch.set_num_threads(1)
    signals=[]
    for p in range(len(STARTS)):
        for gain in GAINS:
            for swap in (False,True):
                signals.append(build(p,gain,swap))
    x=torch.view_as_complex(torch.tensor(signals,dtype=torch.float32,device="cpu"))
    out=[]
    for scale in SCALES:
        with torch.no_grad():
            window=torch.hann_window(scale,periodic=True,dtype=torch.float32,device="cpu")
            spectrum=torch.stft(x,n_fft=scale,hop_length=scale//4,win_length=scale,window=window,
                                center=False,normalized=False,onesided=False,return_complex=True)
            s0,s1=spectrum[::2],spectrum[1::2]
            p0=s0.real.square()+s0.imag.square()
            p1=s1.real.square()+s1.imag.square()
            t0=s0[:,:,1:]*s0[:,:,:-1].conj()
            t1=s1[:,:,1:]*s1[:,:,:-1].conj()
            f0=s0[:,1:]*s0[:,:-1].conj()
            f1=s1[:,1:]*s1[:,:-1].conj()
            need(spectrum.isfinite().all(),"raw FFT finite")
            out.append(dict(n_fft=scale,hann_periodic=True,center=False,hop=scale//4,
                paired_spectra=int(s0.shape[0]),frames=int(s0.shape[-1]),bin_power_elements=int(p0.numel()),
                exact_bin_power_bytes=equal(torch,p0,p1),max_bin_power_abs=maximum_gap(torch,p0,p1),
                complex_time_lag_numeric_equal=bool(torch.equal(t0,t1)),
                complex_frequency_lag_numeric_equal=bool(torch.equal(f0,f1)),
                max_complex_time_lag_abs=maximum_gap(torch,t0,t1),
                max_complex_frequency_lag_abs=maximum_gap(torch,f0,f1)))
    need(all(q["exact_bin_power_bytes"] for q in out),"pinned CPU STFT power pairs differ")
    # Do not assert bit equality for complex lags: signed zeros differ even when
    # numeric imaginary part is exactly zero. CPU raw FFT is not the G2 encoder.
    return dict(status="CPU_RAW_FFT_ONLY",torch=str(torch.__version__),scales=out,
                raw_input="freeze_12_public_matched_waves",encoded_frontend=False,host_evaluated=False,
                actual_bf16_power_or_G2_packet_equality=None,optimizer_steps=0,gpu=False)

if __name__=="__main__":
    if len(sys.argv)!=1:
        raise SystemExit("fft_raw.py [no arguments]")
    print(json.dumps(main(),sort_keys=True,indent=2,allow_nan=False))
