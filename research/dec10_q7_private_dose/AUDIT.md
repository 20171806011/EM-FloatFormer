# Controlled private dose: operating and scoring checklist

This is a planned physical control plus a synthetic stage test. Do not
publish the synthetic receipt as instrument evidence. Use an authorized
cabled or shielded binary pilot/voltage setup with a calibrated trigger.
Refer to the preceding repository Q7 bench for control-state sign
verification, graph of independent receiver/witness paths, and sealed
copy/live routing receipt. Not all acquisition rigs can separately
enter the truly live path, or can qualify a perfect baseline.

1. Lock the physical signed target, upstream reference monitor,
   acquisition aperture and hard eligibility **before** choosing any
   diagnostic assignment. Verify genuine baseline Y, old reliability a,
   late reference private flip rate xi and timing separately across
   polarities; the mathematical small model assumes the normalized
   baseline live bit equals the late state. On a real analog setup
   quantify departures from this ideal; extra sign noise cannot be
   called independently introduced purely because two instruments
   have different names. Controlled added random flips can validate
   the algorithm without claiming unknown hardware privacy.
2. Declare a diagnostic mixture for independent parent episodes:
   probability rho of flag J; physical flip intensity eta **only in
   the path of a true freshly acquired Y**; max eta at most 1/2 for
   this study; no effect on the physical state, chosen lineage,
   deadlines, sample capture, pairing or validity. Fix a block schema
   preventing all test episodes from being repeated samples of one
   drifting parent. Precompute or draw J from an independent source
   before late acquisition. Keep separate controller audit logs for
   J, actual old/live acquisition IDs and example-private flip draws.
   The private flip bit is not exposed to the blind estimator.
3. Acquire the external Z at the same late aperture in every arm.
   Do not transform Z by the primary diagnostic flip. The initially
   retained old report, verifier labels and physical state itself are
   also untouched. Put the verified perturbation inside a trusted
   live comparator path, before the fresh-vs-copy delivery selector;
   deliberately apply the **same numerical postprocessor to any
   delivered candidate** in a separate negative-control run, not in
   the main analysis. Credible triggering is a required physical
   receipt, not a consequence of the expected empirical counts.
4. The blind stream has independent ID, assigned flag J and signs
   X,Y,Z only. Calibration and evaluation parent IDs, verified
   latent state controls and active path receipts stay in a separate
   controller escrow. Score the two matched cells
   (X equals Z, Y differs from X) and (X differs from Z, Y differs
   from X); the first cell estimates the crossover. Count X differing
   from Y on **unassigned** rows to estimate the nuisance L-minus.
   Keep realized flag count as descriptive, not the denominator in
   the demonstrated unconditioned estimator (which uses locked N rho).
   Precommit both estimates and source hashes before parsing external
   labels. Reserve unperturbed trials for full-mix estimation; if all
   trials are dose-assigned the locked-slice analysis can still apply
   with known nuisance, but the simple general estimator needs a
   baseline. Invalid/missing cases require a prespecified or
   independently verified selection law; do not drop mismatches.
5. After the blind commit, check the independently keyed state,
   actual candidate lineage and whether a private applied flip truly
   entered only the marked live path. Compare rho and eta control
   outcomes by old/new sign and route, and record actual realized flip
   count separately from intended expected dose. Independently verify
   that the witness was acquired separately and never received the
   diagnostic perturbation. A realized simulator or physical state
   label can score rates, not establish that unchecked field settings
   or same-source copies obey the model.

## Analyzer I/O

The synthetic generator emits a plan JSON, a blind JSON with
`id,j,x,y,z`, and a separate sealed JSON with
`id,copied,s0,s1,true_private_flip`. The commit phase reads only plan
and blind records. The adjudicator requires an exact matching ID set,
an unchanged plan and blind SHA-256, and the commitment token. It
checks simple modeled eligibility and the sign path relation against
independent controller labels. This is *not* a cryptographic proof
that the labels are physically accurate, or a noise-independence test
for an unsupervised source; qualify those externally before setting
mode `PHYSICAL_CONTROLLER_EXPORT`. Such a controller can export the
same JSON shapes. The software demonstration intentionally accepts
only $0<\rho<1$ so that its optional general-population baseline
estimate has a probability denominator. The theorem for the locked
slice separately includes $\rho=1$. The `known_slice` field is an
explicit closed-design assumption, not automatically validated by
the file mode or a good-looking re-run. The sample estimator outputs
a noisy rate vector without simplex clipping or certification.

```sh
python3 -B audit.py fixture /tmp/q7-dose --profile=rare_loud --xi=1/8
C=$(python3 -B audit.py commit /tmp/q7-dose/plan.json /tmp/q7-dose/blind.json /tmp/q7-dose/commit.json)
python3 -B audit.py adjudicate /tmp/q7-dose/plan.json /tmp/q7-dose/blind.json /tmp/q7-dose/commit.json /tmp/q7-dose/sealed.json "$C"
```

The bundled four runs are software fixtures with 16,384 episodes
each. The two policies spend the same intended expected dose 512:
one selects fraction 1/16 with intensity 1/2, the other selects
fraction 1/2 with intensity 1/16. With the perfect witness both
have effective scale 512; with witness flip 1/8 their scales are
409.6 and 170.667. They show receipt/accounting and proper rule
separation, not a Monte Carlo power claim from one seed. The exact
order comes from the complete experiment calculation.
