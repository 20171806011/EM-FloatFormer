import Std

/-! Finite multiscale packing with actual floor bins on rational coordinates.
Coordinates are expressed in units of the smallest relevant separation.
States, labels and lists of bad levels are arbitrary. -/
namespace M2Signature

def width : Nat → Rat
  | 0 => 1
  | n+1 => 2*width n

theorem width_pos (j : Nat) : 0 < width j := by
  induction j with
  | zero => decide
  | succ j ih => simp only [width]; grind

theorem find_level (L : Nat) (u : Rat) (hlo : 1 < u) (hhi : u ≤ width L) :
    ∃ j, j < L ∧ width j < u ∧ u ≤ 2*width j := by
  induction L with
  | zero => simp only [width] at hhi; grind
  | succ L ih =>
    by_cases prev : u ≤ width L
    · obtain ⟨j,hj,hl,hu⟩ := ih prev
      exact ⟨j, by omega, hl, hu⟩
    · exact ⟨L, by omega, by grind, hhi⟩

def colour (s : Rat) (j : Nat) : Int := (s / width j).floor % 3

theorem separation_colour (s t : Rat) (j : Nat)
    (hl : width j ≤ t-s) (hu : t-s ≤ 2*width j) :
    colour s j ≠ colour t j := by
  let h := width j
  have hp : 0 < h := width_pos j
  have invpos := Rat.inv_pos.mpr hp
  have low := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt invpos)
  have high := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt invpos)
  have hi := Rat.inv_mul_cancel h (by grind)
  change h*h⁻¹ ≤ (t-s)*h⁻¹ at low
  change (t-s)*h⁻¹ ≤ (2*h)*h⁻¹ at high
  have lo : s/h + 1 ≤ t/h := by grind
  have up : t/h ≤ s/h + (2:Int) := by grind
  have a := Rat.floor_monotone lo
  have b := Rat.floor_monotone up
  rw [Rat.floor_add_one] at a
  rw [Rat.floor_add_intCast] at b
  change (s/h).floor % 3 ≠ (t/h).floor % 3
  omega

def signature (s : Rat) (bad : List Nat) : List (Nat × Int) :=
  bad.map (fun j => (j, colour s j))

theorem bad_match {s t : Rat} {bs bt : List Nat}
    (hs : signature s bs = signature t bt) {j : Nat} (hj : j ∈ bs) :
    j ∈ bt ∧ colour s j = colour t j := by
  have hl : (j,colour s j) ∈ signature s bs := List.mem_map.mpr ⟨j,hj,rfl⟩
  rw [hs] at hl
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hl
  have heq : i=j := congrArg Prod.fst he
  subst i
  exact ⟨hi, (congrArg Prod.snd he).symm⟩

/-- The analytic collision argument supplies only `collision`: at a separated
scale it is impossible that both points have a good level. Every use of
ordering, dyadic scale selection, list matching and integer colour is below. -/
theorem packing {X Label : Type} (s : X → Rat) (label : X → Label)
    (bad : X → List Nat) (L : Nat)
    (diam : ∀ x y, s y - s x ≤ width L)
    (collision : ∀ x y, label x = label y → ∀ j, j < L →
        width j < s y - s x → s y - s x ≤ 2*width j →
        j ∈ bad x ∨ j ∈ bad y)
    (x y : X) (same : label x = label y)
    (hs : signature (s x) (bad x) = signature (s y) (bad y)) :
    -1 ≤ s y-s x ∧ s y-s x ≤ 1 := by
  have forward (a b : X) (lab : label a = label b)
      (eq : signature (s a) (bad a) = signature (s b) (bad b)) : s b-s a ≤ 1 := by
    by_cases hn : s b-s a ≤ 1
    · exact hn
    · obtain ⟨j,hj,hlo,hhi⟩ := find_level L (s b-s a) (by grind) (diam a b)
      have ne := separation_colour (s a) (s b) j (Rat.le_of_lt hlo) hhi
      cases collision a b lab j hj hlo hhi with
      | inl ba => exact False.elim (ne (bad_match eq ba).2)
      | inr bb => exact False.elim (ne (bad_match eq.symm bb).2.symm)
  have left := forward y x same.symm hs.symm
  exact ⟨by grind, forward x y same hs⟩

#print axioms width_pos
#print axioms find_level
#print axioms separation_colour
#print axioms bad_match
#print axioms packing

section Ordered
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast

/-- Natural bin numbers for a nonnegative real coordinate. Only the
    half-open interval specification of the floor is needed. -/
theorem separated_bins {s t h : R} {i k : Nat} (hh : 0 < h)
    (hs : (i:R)*h ≤ s ∧ s < ((i:R)+1)*h)
    (ht : (k:R)*h ≤ t ∧ t < ((k:R)+1)*h)
    (hl : h ≤ t-s) (hu : t-s ≤ 2*h) : i%3 ≠ k%3 := by
  have h₁ : i < k := by
    by_cases cr : k ≤ i
    · have hc := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ cr
      have he := OrderedRing.mul_le_mul_of_nonneg_right hc (show 0 ≤ h by grind)
      grind
    · omega
  have h₂ : k < i+3 := by
    by_cases cr : i+3 ≤ k
    · have hc := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ cr
      rw [Semiring.natCast_add] at hc
      have he := OrderedRing.mul_le_mul_of_nonneg_right hc (show 0 ≤ h by grind)
      grind
    · omega
  omega

/-- Real-applicable packing with a physical base width h(0). Instantiate
    bin numbers with floor(s/h(j)). The single analytic assumption says
    a collision forces at least one state to have that exceptional level. -/
theorem packing_ordered {X Label : Type} (s : X → R) (label : X → Label)
    (bad : X → List Nat) (bin : X → Nat → Nat) (L : Nat) (h : Nat → R)
    (h0 : 0 < h 0) (step : ∀ j, h (j+1) = 2*h j)
    (bins : ∀ x j, (bin x j:R)*h j ≤ s x ∧ s x < ((bin x j:R)+1)*h j)
    (diam : ∀ x y, s y-s x ≤ h L)
    (collision : ∀ x y, label x = label y → ∀ j, j<L →
       h j < s y-s x → s y-s x ≤ 2*h j → j ∈ bad x ∨ j ∈ bad y)
    (x y : X) (lab : label x = label y)
    (hs : (bad x).map (fun j => (j,bin x j % 3)) =
          (bad y).map (fun j => (j,bin y j % 3))) :
    -(h 0) ≤ s y-s x ∧ s y-s x ≤ h 0 := by
  have hp : ∀ j, 0 < h j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih => rw [step]; grind
  have shell (n : Nat) (u : R) (lo : h 0 < u) (up : u ≤ h n) :
      ∃ j, j<n ∧ h j < u ∧ u ≤ 2*h j := by
    induction n with
    | zero => grind
    | succ n ih =>
      by_cases prev : u ≤ h n
      · obtain ⟨j,hj,small,large⟩ := ih prev
        exact ⟨j,by omega,small,large⟩
      · rw [step] at up
        exact ⟨n,by omega,by grind,up⟩
  let sig (a : X) := (bad a).map (fun j => (j,bin a j%3))
  have matchBin (a b : X) (eq : sig a = sig b) (j : Nat) (mem : j ∈ bad a) :
      bin a j%3 = bin b j%3 := by
    have entry : (j,bin a j%3) ∈ sig a := List.mem_map.mpr ⟨j,mem,rfl⟩
    rw [eq] at entry
    obtain ⟨i,_,hi⟩ := List.mem_map.mp entry
    have ij : i=j := congrArg Prod.fst hi
    subst i
    exact (congrArg Prod.snd hi).symm
  have forward (a b : X) (same : label a = label b) (eq : sig a = sig b) :
      s b-s a ≤ h 0 := by
    by_cases hn : s b-s a ≤ h 0
    · exact hn
    · obtain ⟨j,hj,lo,hi⟩ := shell L (s b-s a) (by grind) (diam a b)
      have ne := separated_bins (hp j) (bins a j) (bins b j) (by grind) hi
      rcases collision a b same j hj lo hi with mem | mem
      · exact False.elim (ne (matchBin a b eq j mem))
      · exact False.elim (ne (matchBin b a eq.symm j mem).symm)
  have rev := forward y x lab.symm hs.symm
  exact ⟨by grind,forward x y lab hs⟩
end Ordered
#print axioms separated_bins
#print axioms packing_ordered
end M2Signature
