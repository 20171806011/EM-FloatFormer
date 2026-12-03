import PivotColumns
import Sampling
import Audit

/-! Whole-lineage audits for a fixed proxy panel. Uniform recovery requires
    separation of all compatible lifetime labels by the audited observations.
    At radius one the set of necessary rows itself suffices. -/

namespace M8Design

open M8Lifetime

def mismatch {S T : Nat} (x y : Trace S T) : Mask S :=
  fun i => decide (¬ ∀ j, x i j = y i j)

theorem distance_count {S T : Nat} (x y : Trace S T) :
    M8Audit.rowDist x y = countRows (mismatch x y) := by
  unfold M8Audit.rowDist countRows
  generalize List.finRange S = rows
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ← ih]
    by_cases h : ∀ j, x i j = y i j <;> simp [M8Audit.rowCost, mismatch, h, Nat.add_comm]

theorem distance_iff_mask {S T : Nat} (x y : Trace S T) (k : Nat) :
    M8Audit.rowDist x y ≤ k ↔ ∃ B, Budget k B ∧ Fits y x B := by
  rw [distance_count]
  constructor
  · intro h
    exact ⟨mismatch x y, h, fun i hi => by simpa [mismatch] using hi⟩
  · rintro ⟨B, budget, fits⟩
    apply Nat.le_trans _ budget
    apply List.countP_mono_left
    intro i _ hi
    cases hb : B i with
    | false => simp [mismatch, fits i hb] at hi
    | true => rfl

/-- All feasible states producing the same whole-row audit have the same H. -/
def Identifies {S T : Nat} (valid : Trace S T → Prop) (q : Nat) (A : Mask S) : Prop :=
  ∀ x z, valid x → valid z → M8Audit.agrees A x z → lifetime x q = lifetime z q

/-- A deterministic rule reading only the truth on A. The bits outside A in the
    supplied audit record may be filled arbitrarily. -/
def HasDecoder {S T : Nat} (valid : Trace S T → Prop) (q : Nat) (A : Mask S) : Prop :=
  ∃ read : Trace S T → Nat, ∀ x g, valid x → M8Audit.agrees A x g → read g = lifetime x q

theorem decoder_iff {S T : Nat} (valid : Trace S T → Prop) (q : Nat) (A : Mask S) :
    HasDecoder valid q A ↔ Identifies valid q A := by
  classical
  constructor
  · rintro ⟨read, correct⟩ x z hx hz agree
    exact (correct x z hx agree).symm.trans (correct z z hz (fun _ _ _ => rfl))
  · intro h
    let read (g : Trace S T) :=
      if witness : ∃ x, valid x ∧ M8Audit.agrees A x g then lifetime witness.choose q else 0
    refine ⟨read, ?_⟩
    intro x g hx hag
    have w : ∃ z, valid z ∧ M8Audit.agrees A z g := ⟨x, hx, hag⟩
    simp only [read, dite_eq_left w]
    exact h _ x w.choose_spec.1 hx (fun i hi j => (w.choose_spec.2 i hi j).trans (hag i hi j).symm)

theorem identifies_iff_hits {S T : Nat} (valid : Trace S T → Prop) (q : Nat) (A : Mask S) :
    Identifies valid q A ↔
    ∀ x z, valid x → valid z → lifetime x q ≠ lifetime z q →
      ∃ i, A i = true ∧ ∃ j, x i j ≠ z i j := by
  classical
  constructor
  · intro h x z hx hz diff
    apply Classical.byContradiction
    intro hno
    apply diff (h x z hx hz ?_)
    intro i hi j
    exact Classical.byContradiction (fun ne => hno ⟨i, hi, j, ne⟩)
  · intro h x z hx hz agree
    exact Classical.byContradiction (fun ne => by
      obtain ⟨i, hi, j, diff⟩ := h x z hx hz ne
      exact diff (agree i hi j))

/-- Whole rows other than i are fixed. This includes the unchanged proxy. -/
def Outside {S T : Nat} (y x : Trace S T) (i : Fin S) : Prop :=
  ∀ r, r ≠ i → x r = y r

def One {S T : Nat} (y x : Trace S T) : Prop :=
  x = y ∨ ∃ i, Outside y x i

def Pivotal {S T : Nat} (y : Trace S T) (q : Nat) (i : Fin S) : Prop :=
  ∃ x, Outside y x i ∧ lifetime x q ≠ lifetime y q

/-- Once a changed row is known, two worlds at radius one which agree on that
    row are identical. -/
theorem lock_one {S T : Nat} {y x z : Trace S T} {i : Fin S}
    (outside : Outside y x i) (changed : x i ≠ y i) (hz : One y z)
    (agree : x i = z i) : x = z := by
  rcases hz with rfl | ⟨r, other⟩
  · exact False.elim (changed agree)
  · have same : r = i := by
      apply Classical.byContradiction
      intro h
      exact changed (agree.trans (other i (Ne.symm h)))
    subst r
    funext row
    by_cases h : row = i
    · simpa [h] using agree
    · exact (outside row h).trans (other row h).symm

theorem one_design {S T : Nat} (y : Trace S T) (q : Nat) (A : Mask S) :
    Identifies (One y) q A ↔ ∀ i, Pivotal y q i → A i = true := by
  classical
  constructor
  · intro h i pivotal
    obtain ⟨x, outside, unequal⟩ := pivotal
    cases seen : A i with
    | true => rfl
    | false =>
      exfalso
      apply unequal (h x y (Or.inr ⟨i, outside⟩) (Or.inl rfl) ?_)
      intro r hr j
      have off : r ≠ i := by intro he; simp_all
      exact congrFun (outside r off) j
  · intro includes x z hx hz hag
    have lock (u v : Trace S T) (hu : One y u) (hv : One y v)
        (ag : M8Audit.agrees A u v) (diff : lifetime u q ≠ lifetime y q) : u = v := by
      rcases hu with rfl | ⟨i, outside⟩
      · exact False.elim (diff rfl)
      · have changed : u i ≠ y i := by
          intro he
          have allEq : u = y := by
            funext r
            by_cases e : r = i
            · simpa [e] using he
            · exact outside r e
          exact diff (congrArg (fun w => lifetime w q) allEq)
        exact lock_one outside changed hv (funext (ag i (includes i ⟨u, outside, diff⟩)))
    by_cases dx : lifetime x q = lifetime y q
    · by_cases dz : lifetime z q = lifetime y q
      · exact dx.trans dz.symm
      · have he := lock z x hz hx (fun i hi j => (hag i hi j).symm) dz
        rw [he]
    · rw [lock x z hx hz hag dx]

theorem outside_iff {S T : Nat} (y x : Trace S T) (i : Fin S) :
    Outside y x i ↔ Fits y x (onlyRow i) := by
  constructor
  · intro ho r hi j
    exact congrFun (ho r (by simpa [onlyRow] using hi)) j
  · intro hf r h
    exact funext (hf r (by simp [onlyRow, h]))

theorem one_eq_ball {S T : Nat} (y : Trace S T) :
    One y = (fun x => M8Audit.rowDist x y ≤ 1) := by
  funext x
  apply propext
  rw [distance_iff_mask]
  constructor
  · rintro (rfl | ⟨i, ho⟩)
    · exact ⟨fun _ => false, by simp [Budget, countRows], fun _ _ _ => rfl⟩
    · exact ⟨onlyRow i, by simp [Budget, countRows_onlyRow], (outside_iff y x i).mp ho⟩
  · rintro ⟨B, budget, fits⟩
    rcases (budget_one_iff_empty_or_onlyRow B).mp budget with rfl | ⟨i, rfl⟩
    · exact Or.inl (funext fun r => funext (fits r rfl))
    · exact Or.inr ⟨i, (outside_iff y x i).mpr fits⟩

/-- End-to-end: the explicit proxy-column test gives exactly the rows which
    every uniformly correct nonadaptive audit design must include. -/
theorem minimal_audit {S T : Nat} (y : Trace S T) (q : Nat) (A : Mask S) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ 1) q A ↔
      ∀ i, PivotAt y q i → A i = true := by
  rw [← one_eq_ball y, decoder_iff, one_design]
  have bridge (i : Fin S) : Pivotal y q i ↔ PivotAt y q i := by
    unfold Pivotal
    simp only [outside_iff]
    exact single_row_pivot_iff y i q
  simp only [bridge]

theorem true_horizon_possible {S T : Nat} (x y : Trace S T) (k q : Nat)
    (hd : M8Audit.rowDist x y ≤ k) : Possible y (Budget k) q (lifetime x q) := by
  obtain ⟨B, budget, fits⟩ := (distance_iff_mask x y k).mp hd
  exact ⟨B, budget, x, fits, lifetime_spec x q⟩

/-- With no restriction on contaminated rows, every horizon can occur under
    exactly the same proxy for any nontrivial threshold. -/
theorem unrestricted_horizon {S T : Nat} (y : Trace S T) (q h : Nat)
    (positive : 0 < q) (inRange : q ≤ S) (onGrid : h ≤ T) :
    Possible y (Budget S) q h := by
  apply (sharp_lifetime _ _ _ _).mpr
  refine ⟨fun _ => true, by simp [Budget, countRows], onGrid, ?_, ?_⟩
  · intro _ _
    simpa [upper, countRows] using inRange
  · intro _ _
    simpa [lower, countRows] using positive

/-- After inspecting arbitrary complete truth rows, the same mask test on the
    patched proxy, with those rows protected and the budget reduced, is exact. -/
theorem audited_sharp {S T : Nat} (y g : Trace S T) (A : Mask S) (k q h : Nat) :
    (∃ x, M8Audit.agrees A x g ∧ M8Audit.rowDist x y ≤ k ∧ lifetime x q = h) ↔
    M8Audit.spent A g y ≤ k ∧
    ∃ B, Budget (k - M8Audit.spent A g y) B ∧ (∀ i, A i = true → B i = false) ∧
      MaskPasses (M8Audit.patch A g y) B q h := by
  let p := M8Audit.patch A g y
  constructor
  · rintro ⟨x, ag, dist, rfl⟩
    obtain ⟨_, spent, residual⟩ := (M8Audit.audit_budget_iff A x g y k).mp ⟨ag, dist⟩
    let B := mismatch x p
    have fits : Fits p x B := fun i hi => by simpa [B, mismatch] using hi
    refine ⟨spent, B, ?_, ?_, (fixed_mask_iff p B _ _).mp ⟨x, fits, lifetime_spec x q⟩⟩
    · simpa only [Budget, B, ← distance_count] using residual
    · intro i hi
      have eq : ∀ j, x i j = p i j := by
        simpa [p, M8Audit.patch, hi] using ag i hi
      simp [B, mismatch, eq]
  · rintro ⟨spent, B, budget, protectedRows, passes⟩
    obtain ⟨x, fits, life⟩ := (fixed_mask_iff p B q h).mpr passes
    have ag : M8Audit.agrees A x g := by
      intro i hi j
      simpa [p, M8Audit.patch, hi] using fits i (protectedRows i hi) j
    have residual := (distance_iff_mask x p _).mpr ⟨B, budget, fits⟩
    exact ⟨x, ag, ((M8Audit.audit_budget_iff A x g y k).mpr ⟨ag, spent, residual⟩).2,
      lifetime_unique (lifetime_spec x q) life⟩

/-- If the sharp proxy-only set misses the true horizon, only zero-finding
    samples can issue that erroneous set under the zero-discovery rule. -/
theorem omission_count {S T : Nat} (x y : Trace S T) (q k r : Nat)
    (missed : ¬ Possible y (Budget k) q (lifetime x q)) :
    ((M8Sampling.samples (List.finRange S) r).filter
      (fun s => s.all (fun i => !mismatch x y i))).length ≤
      M8Sampling.choose (S - (k+1)) r := by
  have over : k < M8Audit.rowDist x y :=
    Nat.lt_of_not_ge (fun hd => missed (true_horizon_possible x y k q hd))
  rw [distance_count] at over
  simpa using M8Sampling.distinct_false_certificate_bound (mismatch x y) (List.finRange S) r k over

#print axioms distance_count
#print axioms distance_iff_mask
#print axioms decoder_iff
#print axioms identifies_iff_hits
#print axioms lock_one
#print axioms one_design
#print axioms outside_iff
#print axioms one_eq_ball
#print axioms minimal_audit
#print axioms true_horizon_possible
#print axioms unrestricted_horizon
#print axioms audited_sharp
#print axioms omission_count
end M8Design
