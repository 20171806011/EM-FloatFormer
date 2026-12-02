import Std

/-! Target-receiver frequency grid. A gap list gives the successive distances
between the ordered reference tones; zero gaps are permitted. -/

namespace M9.Grid

/-- Absolute grid distance at most r, written without truncated subtraction. -/
def Near (x p r : Nat) : Prop := x ≤ p + r ∧ p ≤ x + r

/-- Probe coordinates (including both endpoints), starting at zero. -/
def marks : List Nat → List Nat
  | [] => [0]
  | g :: gs => 0 :: (marks gs).map (fun p => g + p)

def Covers (gaps : List Nat) (r : Nat) : Prop :=
  ∀ x, x ≤ gaps.sum → ∃ p ∈ marks gaps, Near x p r

/-- The largest within-gap integer-grid distance to an adjacent endpoint. -/
def radius : List Nat → Nat
  | [] => 0
  | g :: gs => max (g / 2) (radius gs)

theorem zero_mem_marks (gs : List Nat) : 0 ∈ marks gs := by
  cases gs <;> simp [marks]

theorem endpoint_mem_marks (gs : List Nat) : gs.sum ∈ marks gs := by
  induction gs with
  | nil => simp [marks]
  | cons g gs ih =>
    simp only [List.sum_cons, marks, List.mem_cons, List.mem_map]
    exact Or.inr ⟨gs.sum, ih, rfl⟩

theorem gap_maximum (g : Nat) :
    (∀ t ≤ g, min t (g - t) ≤ g / 2) ∧
    min (g / 2) (g - g / 2) = g / 2 := by
  constructor
  · intro t ht
    omega
  · omega

theorem covers_cons_iff (g : Nat) (gs : List Nat) (r : Nat) :
    Covers (g :: gs) r ↔ g ≤ 2 * r + 1 ∧ Covers gs r := by
  constructor
  · intro h
    constructor
    · have hmid : g / 2 ≤ (g :: gs).sum := by simp only [List.sum_cons]; omega
      obtain ⟨p, hp, hnear⟩ := h (g/2) hmid
      rcases hnear with ⟨hleft, hright⟩
      simp only [marks, List.mem_cons, List.mem_map] at hp
      rcases hp with hp | ⟨s, _, hp⟩ <;> omega
    · intro x hx
      have hupper : g + x ≤ (g :: gs).sum := by simp only [List.sum_cons]; omega
      obtain ⟨p, hp, hnear⟩ := h (g+x) hupper
      rcases hnear with ⟨hleft, hright⟩
      simp only [marks, List.mem_cons, List.mem_map] at hp
      rcases hp with hp | ⟨s, hs, hp⟩
      · exact ⟨0, zero_mem_marks gs, by constructor <;> omega⟩
      · exact ⟨s, hs, by constructor <;> omega⟩
  · rintro ⟨hgap, hrest⟩ x hx
    simp only [List.sum_cons] at hx
    simp only [marks, List.mem_cons, List.mem_map]
    by_cases hfirst : x ≤ g
    · by_cases hleft : x ≤ r
      · exact ⟨0, Or.inl rfl, by constructor <;> omega⟩
      · exact ⟨g, Or.inr ⟨0, zero_mem_marks gs, by omega⟩, by constructor <;> omega⟩
    · obtain ⟨s, hs, hnear⟩ := hrest (x-g) (by omega)
      rcases hnear with ⟨hleft, hright⟩
      exact ⟨g+s, Or.inr ⟨s, hs, rfl⟩, by constructor <;> omega⟩

theorem covers_iff_gaps (gs : List Nat) (r : Nat) :
    Covers gs r ↔ ∀ g ∈ gs, g ≤ 2 * r + 1 := by
  induction gs with
  | nil =>
    constructor
    · simp
    · intro _ x hx
      simp only [List.sum_nil] at hx
      exact ⟨0, zero_mem_marks [], by constructor <;> omega⟩
  | cons g gs ih => simp [covers_cons_iff, ih]

theorem covers_iff_radius (gs : List Nat) (r : Nat) :
    Covers gs r ↔ radius gs ≤ r := by
  induction gs with
  | nil => simp [covers_iff_gaps, radius]
  | cons g gs ih =>
    rw [covers_cons_iff, ih]
    simp only [radius]
    omega

theorem bounded_sum (gs : List Nat) (C : Nat) (hb : ∀ g ∈ gs, g ≤ C) :
    gs.sum ≤ gs.length * C := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := hb g List.mem_cons_self
    have htail := ih (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Greedy construction, with repeated endpoint tones allowed as padding. -/
theorem split_capacity (n H C : Nat) (h : H ≤ n * C) :
    ∃ gs : List Nat, gs.length = n ∧ gs.sum = H ∧ ∀ g ∈ gs, g ≤ C := by
  induction n generalizing H with
  | zero =>
    have hzero : H = 0 := by simpa using h
    exact ⟨[], by simp [hzero]⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have htail : H - min H C ≤ n * C := by omega
    obtain ⟨gs, hl, hs, hb⟩ := ih (H - min H C) htail
    refine ⟨min H C :: gs, ?_, ?_, ?_⟩
    · simp [hl]
    · simp only [List.sum_cons, hs]
      omega
    · intro g hg
      rcases List.mem_cons.mp hg with hg | hg
      · omega
      · exact hb g hg

/-- At most k new interior tones supplement the two given endpoints. -/
theorem design_iff_capacity (H k r : Nat) :
    (∃ gs : List Nat, gs.length ≤ k + 1 ∧ gs.sum = H ∧ Covers gs r) ↔
    H ≤ (k + 1) * (2 * r + 1) := by
  constructor
  · rintro ⟨gs, hl, hs, hc⟩
    rw [← hs]
    exact Nat.le_trans (bounded_sum gs _ ((covers_iff_gaps gs r).mp hc))
      (Nat.mul_le_mul_right _ hl)
  · intro h
    obtain ⟨gs, hl, hs, hb⟩ := split_capacity (k+1) H (2*r+1) h
    exact ⟨gs, Nat.le_of_eq hl, hs, (covers_iff_gaps gs r).mpr hb⟩

#print axioms zero_mem_marks
#print axioms endpoint_mem_marks
#print axioms gap_maximum
#print axioms covers_cons_iff
#print axioms covers_iff_gaps
#print axioms covers_iff_radius
#print axioms bounded_sum
#print axioms split_capacity
#print axioms design_iff_capacity

end M9.Grid
