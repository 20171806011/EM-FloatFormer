import Envelope
import Grid

/-! Instantiate the finite calibration model on every integer frequency 0,...,H.
The probe index is its slot in the actual ordered list of reference tones. -/
namespace M9.Grid

def finPoints (n : Nat) (hn : 0 < n) : Points (Fin n) where
  items := List.finRange n
  nonempty := by
    intro h
    have he := congrArg List.length h
    simp at he
    omega
  complete := List.mem_finRange

theorem mark_bound (gs : List Nat) {p : Nat} (hp : p ∈ marks gs) : p ≤ gs.sum := by
  induction gs generalizing p with
  | nil => simpa [marks] using hp
  | cons g gs ih =>
    simp only [marks, List.mem_cons, List.mem_map] at hp
    simp only [List.sum_cons]
    rcases hp with hp | ⟨s, hs, hsp⟩
    · omega
    · have hb := ih hs
      omega

/-- Distance in frequency ticks, written with natural truncated subtraction. -/
def ticks (a b : Nat) : Nat := (a - b) + (b - a)

def gridDesign (gs : List Nat) :
    Design (Fin (gs.sum + 1)) (Fin (marks gs).length) where
  sites := finPoints _ (by omega)
  probes := finPoints _ (by cases gs <;> simp [marks])
  loc := fun i => ⟨(marks gs).get i, Nat.lt_succ_of_le (mark_bound gs ((marks gs).get_mem i))⟩
  dist := fun a b => ticks a.val b.val
  self := by intro a; simp [ticks]
  symm := by intro a b; simp only [ticks]; omega
  triangle := by intro a b c; simp only [ticks]; omega

/-- The min-max radius can be tested directly by a witness probe at every site. -/
theorem radius_le_iff_witness {X I : Type} (D : Design X I) (r : Nat) :
    M9.radius D ≤ r ↔ ∀ x, ∃ i, D.dist x (D.loc i) ≤ r := by
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := D.probes.minimum_attained (fun i => D.dist x (D.loc i))
    change D.dist x (D.loc i) = near D x at hi
    have hx := D.sites.le_maximum (near D) x
    change near D x ≤ M9.radius D at hx
    exact ⟨i, by omega⟩
  · intro h
    obtain ⟨x, hx⟩ := D.sites.maximum_attained (near D)
    change near D x = M9.radius D at hx
    obtain ⟨i, hi⟩ := h x
    have hnear := D.probes.minimum_le (fun j => D.dist x (D.loc j)) i
    change near D x ≤ D.dist x (D.loc i) at hnear
    omega

theorem grid_radius_le_iff_covers (gs : List Nat) (r : Nat) :
    M9.radius (gridDesign gs) ≤ r ↔ Covers gs r := by
  rw [radius_le_iff_witness]
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := h ⟨x, Nat.lt_succ_of_le hx⟩
    change ticks x ((marks gs).get i) ≤ r at hi
    simp only [ticks] at hi
    exact ⟨_, (marks gs).get_mem i, by constructor <;> omega⟩
  · intro h x
    obtain ⟨p, hp, hnear⟩ := h x.val (Nat.le_of_lt_succ x.isLt)
    obtain ⟨i, hi⟩ := List.get_of_mem hp
    rcases hnear with ⟨hleft, hright⟩
    refine ⟨i, ?_⟩
    change ticks x.val ((marks gs).get i) ≤ r
    simp only [ticks]
    omega

theorem grid_radius_eq (gs : List Nat) :
    M9.radius (gridDesign gs) = radius gs := by
  apply Nat.le_antisymm
  · exact (grid_radius_le_iff_covers gs _).mpr ((covers_iff_radius gs _).mpr (Nat.le_refl _))
  · exact (covers_iff_radius gs _).mp ((grid_radius_le_iff_covers gs _).mp (Nat.le_refl _))

/-- Complete reading-to-design equivalence, including the deterministic noise
floor. Already supplied endpoints have the same error bound as added tones. -/
theorem design_width_iff (H k e W : Nat) :
    (∃ gs : List Nat, gs.length ≤ k+1 ∧ gs.sum = H ∧ widthAtMost (gridDesign gs) e W) ↔
    2*e ≤ W ∧ H ≤ (k+1) * (2*(W-2*e)+1) := by
  constructor
  · rintro ⟨gs, hl, hs, hwidth⟩
    have hw := (width_iff _ _ _).mp hwidth
    refine ⟨by omega, (design_iff_capacity H k _).mp ⟨gs, hl, hs, ?_⟩⟩
    apply (grid_radius_le_iff_covers gs _).mp
    omega
  · rintro ⟨he, hc⟩
    obtain ⟨gs, hl, hs, hcover⟩ := (design_iff_capacity H k _).mpr hc
    have hr := (grid_radius_le_iff_covers gs _).mpr hcover
    refine ⟨gs, hl, hs, (width_iff _ _ _).mpr ?_⟩
    omega

#print axioms mark_bound
#print axioms radius_le_iff_witness
#print axioms grid_radius_le_iff_covers
#print axioms grid_radius_eq
#print axioms design_width_iff
end M9.Grid
