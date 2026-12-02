import Bridge

/-! Minimum new tones when any existing ordered target-device reference tones,
including both endpoints, must be retained. -/
namespace M9.Grid

/-- Split each existing gap into a nonempty sequence of smaller gaps with the
same total length. The index counts the new readout slots. -/
inductive Refines : List Nat → List Nat → Nat → Prop where
  | nil : Refines [] [] 0
  | cons {g : Nat} {gs part rest : List Nat} {n : Nat}
      (hp : 0 < part.length) (hs : part.sum = g) (tail : Refines gs rest n) :
      Refines (g :: gs) (part ++ rest) (part.length - 1 + n)

def minimumNew (gs : List Nat) (r : Nat) : Nat :=
  match gs with
  | [] => 0
  | g :: tail => (g-1) / (2*r+1) + minimumNew tail r

theorem shifted_mark_mem (part rest : List Nat) {p : Nat} (hp : p ∈ marks rest) :
    part.sum + p ∈ marks (part ++ rest) := by
  induction part with
  | nil => simpa using hp
  | cons g gs ih =>
    simp only [List.cons_append, List.sum_cons, marks, List.mem_cons, List.mem_map]
    exact Or.inr ⟨gs.sum + p, ih, by omega⟩

theorem Refines.retains {gs new : List Nat} {n : Nat} (h : Refines gs new n) :
    ∀ p ∈ marks gs, p ∈ marks new := by
  induction h with
  | nil => exact fun _ h => h
  | @cons g gs part rest n _ hs _ ih =>
    intro p hp
    simp only [marks, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact zero_mem_marks _
    · rw [← hs]
      exact shifted_mark_mem part rest (ih q hq)

theorem Refines.size_span {gs new : List Nat} {n : Nat} (h : Refines gs new n) :
    new.length = gs.length + n ∧ new.sum = gs.sum := by
  induction h with
  | nil => simp
  | cons hp hs _ ih =>
    rcases ih with ⟨hl, hsum⟩
    simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]
    constructor <;> omega

theorem single_cost_iff (g j r : Nat) :
    (g-1)/(2*r+1) ≤ j ↔ g ≤ (j+1)*(2*r+1) := by
  have hm : 0 < (j+1)*(2*r+1) := Nat.mul_pos (by omega) (by omega)
  have he := Nat.div_lt_iff_lt_mul (x := g-1) (y := j+1) (k := 2*r+1) (by omega)
  omega

theorem refinement_cost_lower {gs new : List Nat} {n : Nat} (h : Refines gs new n)
    (r : Nat) (hc : Covers new r) : minimumNew gs r ≤ n := by
  induction h with
  | nil => simp [minimumNew]
  | @cons g gs part rest n hp hs _ ih =>
    have hb := (covers_iff_gaps (part ++ rest) r).mp hc
    have hbp : ∀ x ∈ part, x ≤ 2*r+1 := fun x hx => hb x (List.mem_append_left _ hx)
    have hbr : ∀ x ∈ rest, x ≤ 2*r+1 := fun x hx => hb x (List.mem_append_right _ hx)
    have h₁ := bounded_sum part _ hbp
    have hslots : part.length - 1 + 1 = part.length := by omega
    have hg : (g-1)/(2*r+1) ≤ part.length - 1 := by
      apply (single_cost_iff _ _ _).mpr
      rwa [hslots, ← hs]
    have h₂ := ih ((covers_iff_gaps rest r).mpr hbr)
    simp only [minimumNew]
    omega

theorem refinement_cost_attained (gs : List Nat) (r : Nat) :
    ∃ new, Refines gs new (minimumNew gs r) ∧ Covers new r := by
  induction gs with
  | nil => exact ⟨[], Refines.nil, (covers_iff_gaps [] r).mpr (by simp)⟩
  | cons g gs ih =>
    obtain ⟨rest, href, hc⟩ := ih
    let j := (g-1)/(2*r+1)
    have hg : g ≤ (j+1)*(2*r+1) := (single_cost_iff g j r).mp (Nat.le_refl j)
    obtain ⟨part, hlen, hsum, hb⟩ := split_capacity (j+1) g (2*r+1) hg
    have hp : 0 < part.length := by rw [hlen]; exact Nat.zero_lt_succ _
    have hslots : (part.length-1) = j := by rw [hlen]; exact Nat.add_sub_cancel _ _
    have hnew := Refines.cons hp hsum href
    rw [hslots] at hnew
    refine ⟨part ++ rest, hnew, (covers_iff_gaps _ _).mpr ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hb x hx
    · exact (covers_iff_gaps rest r).mp hc x hx

/-- Full budget-width threshold for an extension of any old grid. -/
theorem refinement_width_iff (gs : List Nat) (k e W : Nat) :
    (∃ new n, Refines gs new n ∧ n ≤ k ∧ widthAtMost (gridDesign new) e W) ↔
    2*e ≤ W ∧ minimumNew gs (W - 2*e) ≤ k := by
  constructor
  · rintro ⟨new, n, href, hn, hw⟩
    have hb := (width_iff _ _ _).mp hw
    have hc : Covers new (W - 2*e) := (grid_radius_le_iff_covers _ _).mp (by omega)
    exact ⟨by omega, Nat.le_trans (refinement_cost_lower href _ hc) hn⟩
  · rintro ⟨he, hcost⟩
    obtain ⟨new, href, hc⟩ := refinement_cost_attained gs (W-2*e)
    have hr := (grid_radius_le_iff_covers _ _).mpr hc
    exact ⟨new, _, href, hcost, (width_iff _ _ _).mpr (by omega)⟩

#print axioms shifted_mark_mem
#print axioms Refines.retains
#print axioms Refines.size_span
#print axioms single_cost_iff
#print axioms refinement_cost_lower
#print axioms refinement_cost_attained
#print axioms refinement_width_iff
end M9.Grid
