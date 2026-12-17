Freeze the policies and all metrics before replay. Same four raw normal records per root; true requested branch is independently scored by generated truth, not encoder reconstruction. Expected exact calibrated / independently shuffled accuracies:
- early: 5/6 / 1/2, final 4 bits;
- late no escrow: 7/12 / 5/12, final 4;
- late rewrite: 5/6 / 1/2, 4 cut bits released/reused and final 4;
- append at equal cap: 2/3 / 2/3, final 4;
- append larger: 11/12 / 3/4, final 8 (not same budget).
Each protocol consumes 8 raw coefficient bits on every evaluation; candidate checks and archive registers must be reported separately. No selection of a best strategy after scoring. These exact synthetic results are not real observations.
Replay: python audit.py | cmp - audit.json
