"""Spot-check spectral estimator with known synthetic tones."""
import numpy as np
from replay import tone
rng=np.random.default_rng(1207)
fs=6048
n=fs*5
t=np.arange(n)/fs
f=np.fft.rfftfreq(1<<(4*n-1).bit_length(),1/fs)
err=[]
for _ in range(64):
    shifts = rng.uniform(-50,50,size=2)
    waveform = sum(np.cos(2*np.pi*(base+x)*t)
                   for base,x in zip((1000,1500),shifts)) + rng.normal(0,.1,n)
    p=abs(np.fft.rfft(waveform*np.hanning(n),n=2*(len(f)-1)))**2
    err.extend(abs(tone(p,f,b)-s) for b,s in zip((1000,1500),shifts))
assert max(err)<.001
assert tone(np.ones_like(f),f,1000) is None
print("128 synthetic tone estimates: all within 0.001 Hz; flat spectrum rejected.")
