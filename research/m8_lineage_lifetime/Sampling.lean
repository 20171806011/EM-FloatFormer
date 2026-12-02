import Std

/-!
Random audits of a fixed finite panel. Each entry of the sampling frame is a
source row. Its truth trajectory is fixed. Draw indices uniformly with replacement;
the randomness is in the choice of index, not in a fresh truth on rereading a row.
Counting the finite sample space avoids distributional assumptions about receivers.
-/

namespace M8Sampling

/-- Prepend each admissible first draw to every possible tail. -/
def extendDraws (frame : List α) (tails : List (List α)) : List (List α) :=
  frame.flatMap (fun i => tails.map (i :: ·))

/-- Every ordered sequence of r draws with replacement. -/
def draws (frame : List α) : Nat → List (List α)
  | 0 => [[]]
  | r + 1 => extendDraws frame (draws frame r)

theorem length_extendDraws (frame : List α) (tails : List (List α)) :
    (extendDraws frame tails).length = frame.length * tails.length := by
  induction frame with
  | nil => simp [extendDraws]
  | cons i rest ih =>
    change ((tails.map (i :: ·)) ++ extendDraws rest tails).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

theorem total_draws (frame : List α) (r : Nat) :
    (draws frame r).length = frame.length ^ r := by
  induction r with
  | zero => simp [draws]
  | succ r ih => simp [draws, length_extendDraws, ih, Nat.pow_succ, Nat.mul_comm]

theorem all_clean_extend (clean : α → Bool) (frame : List α) (tails : List (List α)) :
    (extendDraws frame tails).filter (fun s => s.all clean) =
      extendDraws (frame.filter clean) (tails.filter (fun s => s.all clean)) := by
  induction frame with
  | nil => simp [extendDraws]
  | cons i rest ih =>
    change ((tails.map (i :: ·) ++ extendDraws rest tails).filter _) = _
    rw [List.filter_append, ih]
    cases h : clean i <;>
      simp [h, extendDraws, List.filter_map, Function.comp_def]

theorem all_clean_draws (clean : α → Bool) (frame : List α) (r : Nat) :
    (draws frame r).filter (fun s => s.all clean) = draws (frame.filter clean) r := by
  induction r with
  | zero => simp [draws]
  | succ r ih => simp [draws, all_clean_extend, ih]

theorem clean_count (bad : α → Bool) (frame : List α) :
    (frame.filter (fun i => !bad i)).length = frame.length - frame.countP bad := by
  rw [← List.countP_eq_length_filter]
  have partition := List.length_eq_countP_add_countP bad (l := frame)
  simpa using (show frame.countP (fun i => decide (¬bad i)) =
    frame.length - frame.countP bad by omega)

/-- Exact favorable sample count; the denominator is supplied by total_draws. -/
theorem zero_findings (bad : α → Bool) (frame : List α) (r : Nat) :
    ((draws frame r).filter (fun s => s.all (fun i => !bad i))).length =
      (frame.length - frame.countP bad) ^ r := by
  rw [all_clean_draws, total_draws, clean_count]

/-- The bad event is issuing the upper bound k after no discoveries while d > k.
    Exact integer comparison on counts, with shared positive denominator S^r
    whenever S > 0. -/
theorem false_certificate_bound (bad : α → Bool) (frame : List α) (r k : Nat)
    (h : k < frame.countP bad) :
    ((draws frame r).filter (fun s => s.all (fun i => !bad i))).length ≤
      (frame.length - (k + 1)) ^ r := by
  rw [zero_findings]
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (by omega) _) _

theorem bound_attained (bad : α → Bool) (frame : List α) (r k : Nat)
    (h : frame.countP bad = k + 1) :
    ((draws frame r).filter (fun s => s.all (fun i => !bad i))).length =
      (frame.length - (k + 1)) ^ r := by
  rw [zero_findings, h]

/-- Select r *distinct* positions, retaining their frame order. Uniform sampling
    of these outcomes is simple random sampling without replacement. The two
    branches respectively exclude and include the current row. -/
def samples : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | i :: rest, r + 1 => samples rest (r + 1) ++ (samples rest r).map (i :: ·)

/-- Binomial coefficient by Pascal's recursion, including r > s. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | s + 1, r + 1 => choose s (r + 1) + choose s r

theorem total_samples (frame : List α) (r : Nat) :
    (samples frame r).length = choose frame.length r := by
  induction frame generalizing r with
  | nil => cases r <;> rfl
  | cons i rest ih => cases r <;> simp [samples, choose, ih]

theorem all_clean_samples (clean : α → Bool) (frame : List α) (r : Nat) :
    (samples frame r).filter (fun s => s.all clean) = samples (frame.filter clean) r := by
  induction frame generalizing r with
  | nil => cases r <;> rfl
  | cons i rest ih =>
    cases r with
    | zero => simp [samples]
    | succ r =>
      rw [samples, List.filter_append, ih]
      cases h : clean i <;> simp [h, samples, List.filter_map, Function.comp_def, ih]

theorem choose_mono (r : Nat) {a b : Nat} (hab : a ≤ b) : choose a r ≤ choose b r := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    cases r <;> simp [choose]

theorem zero_findings_distinct (bad : α → Bool) (frame : List α) (r : Nat) :
    ((samples frame r).filter (fun s => s.all (fun i => !bad i))).length =
      choose (frame.length - frame.countP bad) r := by
  rw [all_clean_samples, total_samples, clean_count]

theorem distinct_false_certificate_bound (bad : α → Bool) (frame : List α) (r k : Nat)
    (h : k < frame.countP bad) :
    ((samples frame r).filter (fun s => s.all (fun i => !bad i))).length ≤
      choose (frame.length - (k + 1)) r := by
  rw [zero_findings_distinct]
  exact choose_mono _ (Nat.sub_le_sub_left (by omega) _)

theorem distinct_bound_attained (bad : α → Bool) (frame : List α) (r k : Nat)
    (h : frame.countP bad = k + 1) :
    ((samples frame r).filter (fun s => s.all (fun i => !bad i))).length =
      choose (frame.length - (k + 1)) r := by
  rw [zero_findings_distinct, h]

/-- A sharpness witness for every allowed k: mark precisely the first d row indices. -/
theorem first_d_bad (s d : Nat) (hd : d ≤ s) :
    (List.range s).countP (fun i => decide (i < d)) = d := by
  induction s with
  | zero => simp_all
  | succ s ih =>
    by_cases h : d ≤ s
    · rw [List.range_succ, List.countP_append, ih h]
      simp [Nat.not_lt.mpr h]
    · have heq : d = s + 1 := by omega
      rw [heq]
      have allBad : (List.range (s+1)).countP (fun i => decide (i < s+1)) =
          (List.range (s+1)).length := by
        apply List.countP_eq_length.mpr
        intro i hi
        simpa using (List.mem_range.mp hi)
      simpa using allBad

/-- Positive count of distinct samples when a sampling design is possible. -/
theorem choose_pos (s r : Nat) (h : r ≤ s) : 0 < choose s r := by
  induction s generalizing r with
  | zero => have : r = 0 := by omega
            simp [this, choose]
  | succ s ih =>
    cases r with
    | zero => simp [choose]
    | succ r => have hp := ih r (by omega)
                simp only [choose]
                omega

/-- Cross-multiplied type-I bound for a pre-specified rational nominal level
    p / den, when the true row-error budget is exceeded. -/
theorem distinct_level (bad : α → Bool) (frame : List α) (r k p den : Nat)
    (h : k < frame.countP bad)
    (design : den * choose (frame.length - (k + 1)) r ≤ p * choose frame.length r) :
    den * ((samples frame r).filter (fun s => s.all (fun i => !bad i))).length ≤
      p * (samples frame r).length := by
  rw [total_samples]
  exact Nat.le_trans (Nat.mul_le_mul_left den (distinct_false_certificate_bound _ _ _ _ h)) design

#print axioms length_extendDraws
#print axioms total_draws
#print axioms all_clean_extend
#print axioms all_clean_draws
#print axioms clean_count
#print axioms zero_findings
#print axioms false_certificate_bound
#print axioms bound_attained

#print axioms total_samples
#print axioms all_clean_samples
#print axioms choose_mono
#print axioms zero_findings_distinct
#print axioms distinct_false_certificate_bound
#print axioms distinct_bound_attained
#print axioms first_d_bad
#print axioms choose_pos
#print axioms distinct_level

end M8Sampling
