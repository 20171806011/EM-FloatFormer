# Preregistered independent rotating-stream holdout

**Do not run an oracle before this file is a Git commit.** This fixture was chosen analytically. It changes the core model's rotation and one sensor, rather than using its abstract rate as a finite-input predictor.

T=2, X_0=0, X_t=R X_{t−1}+e_1 u_t, Z=X_2/2, R=((5,−12),(12,5))/13. Each input belongs to {0,1/2,1}. Index the inputs by i,j in {0,1,2}; then Z=((5i+13j)/52,12i/52). Sensor A reads Z_1−Z_2; sensor B reads Z_2. All noise is in the closed interval [−6/52,6/52]; absolute error must be ≤1/13. The question (1 or 2) is revealed only after both loads. For the *designated cross menu*, q=1 uses A and q=2 uses B. It has the same timing as the core complementary menu but is not an orthogonal coordinate read. For label-preselect, choose a single sensor from the label before seeing the query. For label-postselect, choose from label and query. Skipping a read is allowed. Public layers, fixed deterministic initial state, free writes, no hidden workspace between layers.

| None | Designated cross | Preselect | Postselect | Fixed A | Fixed B |
|---:|---:|---:|---:|---:|---:|
| 9 | 3 | 3 | 3 | 3 | 6 |

Rationale without an oracle: any no-read pair either differs by 12/52 in the second target or by 13/52 in the first. For q=1, a valid label using sensor A needs all A receipts disjoint: the only distinct pairs with first target separation ≤4/52 have i difference 2 and opposite j difference 1, and their A centers differ by 27/52. The A centers are −14,−7,−1,0,6,12,13,19,26 divided by 52; all compatible classes of exact sensor resolution have at most four points. A q=1 class using B has at most two: same/adjacent i conflict on q=1, including equality of the closed B intervals for adjacent i. This implies ≥3 even with postselection. A sorted A-only partition into three classes is {−14,−1,12,26}, {−7,6,19}, {0,13}, in units of 1/52. Those suffice for pre and post; the cross menu can use separate full rows (A separates j and within a row the target of q=2 is constant). Fixed B distinguishes only outer rows; each paired outer cell gets at most one point from each row, and middle row states must be singleton. All constructions retain i at the first cut, which fits every listed peak. A first-cut width <3 would require direct policy enumeration rather than relying on retention of i.

Independent oracle must enumerate all nonempty subsets and test receipt-conditioned intervals at every endpoint and each open span, then solve set partition on valid labels. It must not use the analytically proposed groups to prune. Prediction tolerance: exact integer widths, no tolerance permitted. Retain a mismatch as a failed prediction alongside the original Git SHA. Do not tune the system after seeing the exact replay.

