# Exact raw-visibility bound for this admitted stimulus family

This is a supporting written proof for the frozen raw trial, not a model or field result. Set L=769 and block period 128. Each page has two length-L rectangular supports with gap greater than 1,024. On each support the complex samples are a real unit BPSK chip times (1+i·s/64), s in {−1,+1}. Empty positions have zero energy. The candidate reference is its 128-periodic clean unit BPSK chip vector over L; constant nonzero complex rescaling has no effect on normalized squared correlation. Admission bounds absolute cyclic autocorrelation at every nonzero shift and cross-correlation at every shift by 64 of 128 terms. There are no acquisition holes in this family.

The true candidate has real inner product L. Its captured energy is L·4097/4096 and reference energy is L, so its normalized squared score is at least 4096/4097. A complete candidate lag sees at most one actual support. At nonzero whole-period displacement in the matching carrier, overlap m≤L−128=641; a Cauchy bound restricted to that overlap yields normalized squared score at most 641/769.

For an admitted different carrier or a nonzero cyclic phase, let an eligible lag have overlap m, with m≥ceil(L/4)=193 given the energy threshold. Split it into q complete groups of 128 terms and a remainder r. Its absolute real part is at most 64q+r, less than 5m/6 (indeed r<256q); its imaginary part is at most m/64. Its score is therefore no larger than (25/36 + 1/4096)/(1+1/4096), less than 641/769. Ineligible windows do not enter raw adjudication. The true target is unique, and the runner gap is at least

```text
4096/4097 - 641/769 = 523647 / 3150593 > 1/8.
```

The exhaustive scorer still checks every eligible finite window and its measured runner. This bound says nothing about whether an unchanged encoded prefix preserves those locations, whether the chosen public readout finds them, or whether the separately compiled reference bank is an economical interface.
