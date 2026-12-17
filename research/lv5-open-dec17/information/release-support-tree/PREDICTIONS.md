# R38 support-tree replay
- Binary branch control disclosure after the second commit: width 2 before knowing whether release tick 2 or 3, width 1 after both respective disclosures. Exhaust all binary payloads and valid masks.
- GF5, L=4, r=2, after committing four payloads: refine {4,5,6,7} to {4,6}, explicitly forming two already-compressed two-record groups, then refine to {4} (merge their syndromes) or {6} (drop former group, append two records). Every zero/two-or-fewer-erasure recovery remains exact without restoring the expired older group.
- Identical possible release support {L,...,2L-1} with earlier announcement uses peak r; withheld branch metadata until after X_L commits forces L at that common node. Test widths for all 1<=r<=L<=7.
