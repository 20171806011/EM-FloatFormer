import Stop
namespace Dimension
noncomputable section

variable {D : Type} {P : List D → Prop} {u v : List D} {n : ℕ}

/-- Once two prefixes both realize their prescribed map at a fixed date,
    a common next draw maintains that property for both or neither. -/
def synced (P : List D → Prop) :=
  ∀ u v : List D, u.length=v.length → P u → P v → ∀ d, P (u++[d]) ↔ P (v++[d])

def repeated (P : List D → Prop) (n : ℕ) (v : List D) :=
  ∀ d, v=[d] → survives P (List.replicate n d)

theorem repeated_imp (h : repeated P (n+1) v) : repeated P n v := by
  intro d e
  have k := h d e
  rw [List.replicate_succ'] at k
  exact ((survives_next rfl).mp k).1

theorem bad_update (link : synced P) (lu : u.length=n) (lv : v.length=1)
    (h : survives P (u++v)) (first : repeated P n v) : repeated P (n+1) v := by
  intro d eq
  subst v
  have k := first d rfl
  obtain ⟨prev,after⟩ := (survives_next lv).mp h
  rw [List.replicate_succ']
  exact (survives_next rfl).mpr ⟨k,(link u _ (by simp [lu]) (safe_last prev) (safe_last k) d).mp after⟩

variable [Fintype D] {μ : Law D} {m : ℕ} {A G H : List D → Prop}

theorem inside (μ : Law D)
    (hyp : ∀ u v, u.length=n → v.length=m → A (u++v) → G u ∧ H v) :
    mass μ (n+m) A ≤ mass μ n G * mass μ m H := by
  unfold mass at *
  rw [combine]
  change _ ≤ mass μ n G * mass μ m H
  rw [←prod]
  apply mono
  intro u lu
  apply mono
  intro v lv
  by_cases h : A (u++v)
  · rw [yes h,yes (hyp u v lu lv h)]
  · rw [no h]; unfold bit; split <;> simp

theorem implication_mass (μ : Law D) (h : ∀ u, H u → G u) :
    mass μ n (fun u => G u → H u) = 1 - (mass μ n G - mass μ n H) := by
  unfold mass
  rw [←minus,←constant μ n 1,←minus]
  apply same
  intro u _
  by_cases a : H u
  · simp [bit,a,h u a]
  · by_cases b : G u <;> simp [bit,a,b]

theorem survive_less (μ : Law D) (n : ℕ) (P : List D → Prop) :
    mass μ (n+1) (survives P) ≤ mass μ n (survives P) := by
  have h := inside (G:=survives P) (H:=fun _ => True) (A:=survives P) (n:=n) (m:=1)
    μ (fun _ _ _ l g => ⟨((survives_next l).mp g).1,trivial⟩)
  simpa [mass,bit,constant] using h

/-- q = iid survival, p = probability a single repeated draw survives.
    q (1-p) ≤ 1-q, independently of the horizon or draw alphabet. -/
theorem reuse (μ : Law D) (link : synced P) (start : P []) (n : ℕ) :
    mass μ n (survives P) * (2 - mass μ 1 (repeated P n)) ≤ 1 := by
  induction n with
  | zero =>
    have h : ∀ v : List D, repeated P 0 v := by
      intro v d _
      simp [survives,start]
    simp only [mass,h,yes trivial,constant]
    have r := (bounds μ 0 (survives P)).2
    unfold mass at r
    linarith
  | succ n ih =>
    have increase := inside (G:=survives P)
      (H:=fun v => repeated P n v → repeated P (n+1) v)
      (A:=survives P) (n:=n) (m:=1) μ
      (fun _ _ a b g => ⟨((survives_next b).mp g).1,bad_update link a b g⟩)
    rw [implication_mass μ (fun _ => repeated_imp)] at increase
    have less := mul_le_mul_of_nonneg_right (survive_less μ n P)
      (sub_nonneg.mpr (bounds μ 1 (repeated P (n+1))).2)
    linarith only [less,increase,ih]

#print axioms repeated_imp
#print axioms bad_update
#print axioms inside
#print axioms implication_mass
#print axioms survive_less
#print axioms reuse
end
end Dimension
