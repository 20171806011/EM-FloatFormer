import Std

/-! Ordered-ring part of the collision converse. Differences are taken in
increasing source-coordinate order. Risk-to-target bounds are hypotheses
which the Gaussian midpoint estimate supplies at the indicated radii. -/
namespace M3Collision
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def within (x radius : R) : Prop := -radius ≤ x ∧ x ≤ radius

/-- Sensor shift from a primary action to any bounded action displacement. -/
theorem shift_bound (w d s row gap h : R) (hw : within w row)
    (hd : within d gap) (hs : 0 ≤ s) (hsh : s ≤ h) (hg : 0 ≤ gap) :
    within (w - d*s) (row + gap*h) := by
  obtain ⟨wl, wu⟩ := hw
  obtain ⟨dl, du⟩ := hd
  have lo := OrderedRing.mul_le_mul_of_nonneg_right dl hs
  have hi := OrderedRing.mul_le_mul_of_nonneg_right du hs
  have ub := OrderedRing.mul_le_mul_of_nonneg_left hsh hg
  constructor <;> grind

/-- Eliminating the two unknown heights costs P when the query gap is 1/P. -/
theorem pair_inverse (dz du t q P E : R) (hP : 0 ≤ P)
    (hgap : 1 ≤ P*(q-t)) (hu : 0 ≤ du)
    (ht : within (dz-t*du) E) (hq : within (dz-q*du) E) :
    du ≤ 2*P*E := by
  obtain ⟨tl, tu⟩ := ht
  obtain ⟨ql, qu⟩ := hq
  have h : (q-t)*du ≤ 2*E := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hgap hu
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h hP
  grind

/-- One close action pair may change with every message. Its loose error
first traps the horizontal coordinate. Perfectly separated endpoint queries
at the sharper error then force a small source section in the same row. -/
theorem two_stage_row (w s u z t q g at₀ at₁ σ L gap P E e : R)
    (hs : 0 ≤ s) (hu : s ≤ u) (hsL : s ≤ L)
    (hw : within w σ) (hg : within g gap) (hgap : 0 ≤ gap)
    (hP : 0 ≤ P) (htq : 1 ≤ P*(q-t))
    (hat₀ : within at₀ 1) (hat₁ : within at₁ 1)
    (hprimary : within (z-t*u) E)
    (hpartner : within (w-g*s) (σ+gap*L) → within (z-q*u) E)
    (hzero : within (w-at₀*s) (σ+2*P*E) → within z e)
    (hone : within (w-at₁*s) (σ+2*P*E) → within (z-u) e) :
    s ≤ 2*e ∧ within z e := by
  have hb := shift_bound w g s σ gap L hw hg hs hsL hgap
  have hi := pair_inverse z u t q P E hP htq (by grind) hprimary (hpartner hb)
  have hc : s ≤ 2*P*E := by grind
  have hz' := shift_bound w at₀ s σ 1 (2*P*E) hw hat₀ hs hc (by grind)
  have ho' := shift_bound w at₁ s σ 1 (2*P*E) hw hat₁ hs hc (by grind)
  have hz := hzero (by simpa [Semiring.one_mul] using hz')
  have ho := hone (by simpa [Semiring.one_mul] using ho')
  have h₁ := hz.2
  obtain ⟨h₂, _⟩ := ho
  exact ⟨by grind, hz⟩

/-- Probability bookkeeping for a good set selected using total query risk
and endpoint risk. The two Markov tail bounds are multiplied through. -/
theorem retained_mass (badSum badEnd good : R)
    (hs : 8*badSum ≤ 1) (he : 8*badEnd ≤ 2)
    (cover : 1 ≤ good+badSum+badEnd) : 5 ≤ 8*good := by grind

/-- The conditional risk of any query, selected after seeing a message
and its seed, is bounded by the sum of its nonnegative query risks. -/
theorem selected_le_total (xs : List R) (v : R) (hv : v ∈ xs)
    (hn : ∀ x ∈ xs, 0 ≤ x) : v ≤ xs.sum := by
  have nonneg (ys : List R) (hy : ∀ y ∈ ys, 0 ≤ y) : 0 ≤ ys.sum := by
    induction ys with
    | nil => simp [le_refl]
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hy' := ih (by intro x hx; exact hy x (by simp [hx]))
      simp only [List.sum_cons]
      grind
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    have hn' : ∀ x ∈ xs, 0 ≤ x := by intro x hx; exact hn x (by simp [hx])
    have ha := hn a (by simp)
    have hsum := nonneg xs hn'
    simp only [List.mem_cons] at hv
    simp only [List.sum_cons]
    rcases hv with heq | htail
    · grind
    · have hx := ih htail hn'
      grind

/-- A weighted finite version of the Markov step, with an independently
chosen bad set. It multiplies through by the threshold to allow zero
probability atoms and avoid division. -/
theorem finite_markov {α : Type} (xs : List α) (w risk : α → R)
    (bad : α → Bool) (T : R) (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hr : ∀ x ∈ xs, 0 ≤ risk x) (hb : ∀ x ∈ xs, bad x = true → T ≤ risk x) :
    T * (xs.map (fun x => if bad x then w x else 0)).sum ≤
        (xs.map (fun x => w x * risk x)).sum := by
  induction xs with
  | nil => simp [Semiring.mul_zero, le_refl]
  | cons a xs ih =>
    have hwa := hw a (by simp)
    have hra := hr a (by simp)
    have hi := ih (by intro x hx; exact hw x (by simp [hx]))
      (by intro x hx; exact hr x (by simp [hx]))
      (by intro x hx; exact hb x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    cases hba : bad a with
    | false =>
      have hp := OrderedRing.mul_le_mul_of_nonneg_left hra hwa
      simp
      grind
    | true =>
      have hp := OrderedRing.mul_le_mul_of_nonneg_left (hb a (by simp) hba) hwa
      simp
      grind

#print axioms shift_bound
#print axioms pair_inverse
#print axioms two_stage_row
#print axioms retained_mass
#print axioms selected_le_total
#print axioms finite_markov
end M3Collision
