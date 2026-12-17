# Timing-blind sweep of selected archive files

Reuse the same 39 SHA-pinned recordings from ten Balis Table 1
examples. Detection runs over the common WAV interval, starting
from each file intersection rather than the optical reference. Use
the first 30 seconds to freeze spectral baselines. Score frames every
125 ms, with the same 250 ms Hann window, frequency band and signal
statistic as the timing pilot. Avoid overlap between the final
reference FFT and the first scored FFT. No optical time is passed
to the scan. Prior marker interpolation is used offline and may
look ahead to a marker, so do not infer real-time delay.
Compare fixed Humain, strongest station, and two-station
coincidence. All use a 375 ms trailing neighborhood. Threshold
trigger at first above-threshold frame while outside a two-second refractory
period. Score absolute optical distance <=2 s as a match; >4 s
as off-reference; intermediate is separate. Off-reference is
not a negative class. Leave one optical event's entire files out
of threshold selection. For each method, choose lowest threshold
on fixed grid [6,60] dB in 0.5 dB steps at six target burdens
12, 24, 48, 96, 192, 384 off-reference candidates per hour. Evaluate
that frozen choice on held-out scans. All WAV intersections and
methods share scoring exposure. No global precision/FAR claims.

Secondary, added after the primary comparison: destroy simultaneity
by cyclically shifting each non-Humain scored station stream by fixed
multiples of eight seconds in file order. Leave Humain unchanged.
This is a noncausal misalignment control and neither a null hypothesis
test nor a substitute for verified empty sky.
