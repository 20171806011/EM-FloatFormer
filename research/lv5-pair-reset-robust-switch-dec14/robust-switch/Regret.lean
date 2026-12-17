import Budget

/- Exact ambiguous-bit value and advance duty under hidden resets.
   A law-specific comparator never supplies a mode flag to the policy. -/
namespace RobustSwitch
set_option maxHeartbeats 2200000

def aware (q : Law) (u T : Rat) :=
  if q.B ≤ 0 then score q u 0 else score q u T

theorem mono_low {q : Law} {s t : Rat} (u : Rat)
    (h : q.B ≤ 0) (hst : s ≤ t) : score q u t ≤ score q u s := by
  have h1 := Rat.mul_nonneg (a:=-q.B) (b:=t-s) (by grind) (by grind)
  unfold score; grind

theorem mono_high {q : Law} {s t : Rat} (u : Rat)
    (h : 0 ≤ q.B) (hst : s ≤ t) : score q u s ≤ score q u t := by
  have h1 := Rat.mul_nonneg (a:=q.B) (b:=t-s) h (by grind)
  unfold score; grind

theorem known_exact {q : Law} {u T : Rat} (hc : Cone q) (hu : Range u T) (v : Rat) :
    Online (fun r => r=q) (budget q u T) (fun _ => v) ↔ v ≤ aware q u T := by
  have h : Aligned (fun r => r=q) (budget q u T) u T := by
    rintro _ rfl; exact ⟨hc,rfl⟩
  rw [exact_switch h hu]
  have hT := hu.2.2.1
  constructor
  · rintro ⟨s,h0,h1,hs⟩
    have hv := hs q rfl
    unfold aware; split
    · rename_i hh
      exact Rat.le_trans hv (mono_low u hh h0)
    · exact Rat.le_trans hv (mono_high u (by grind) h1)
  · intro hv
    unfold aware at hv
    split at hv
    · refine ⟨0,by grind,hT,?_⟩
      rintro _ rfl; exact hv
    · refine ⟨T,hT,by grind,?_⟩
      rintro _ rfl; exact hv

/-- A supporting pair can also certify an endpoint optimum. -/
theorem robust_value {K : Law → Prop} {c u T s w : Rat} {low high : Law}
    (hk : Aligned K c u T) (hu : Range u T) (hs0 : 0 ≤ s) (hs1 : s ≤ T)
    (hm : K low) (hp : K high) (hl : low.B ≤ 0) (hh : 0 ≤ high.B)
    (floor : ∀ q, K q → w ≤ score q u s)
    (left : s=0 ∨ score high u s = w) (right : s=T ∨ score low u s = w)
    (tight : score low u s = w ∨ score high u s = w) (v : Rat) :
    Online K c (fun _ => v) ↔ v ≤ w := by
  rw [exact_switch hk hu]
  constructor
  · rintro ⟨t,ht,ht',h⟩
    by_cases hlt : t < s
    · have heq : score high u s = w := by grind
      have hv := Rat.le_trans (h high hp) (mono_high u hh (Rat.le_of_lt hlt))
      exact heq ▸ hv
    · by_cases hgt : s < t
      · have heq : score low u s = w := by grind
        have hv := Rat.le_trans (h low hm) (mono_low u hl (Rat.le_of_lt hgt))
        exact heq ▸ hv
      · have hst : s = t := by grind
        rcases tight with eq|eq
        · have hv := h low hm; rw [←hst,eq] at hv; exact hv
        · have hv := h high hp; rw [←hst,eq] at hv; exact hv
  · intro hv
    refine ⟨s,hs0,hs1,?_⟩
    intro q hq
    exact Rat.le_trans hv (floor q hq)

def duty (T a b : Rat) := T*b/(a+b)

theorem balance {T a b : Rat} (h : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ duty T a b ∧ duty T a b ≤ T ∧ a*duty T a b = b*(T-duty T a b) := by
  have hp : 0 < a+b := by grind
  have he : duty T a b * (a+b) = T*b := by
    unfold duty; rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have hh := Rat.mul_nonneg h (Rat.le_of_lt hb)
  have ht := Rat.mul_nonneg h (Rat.le_of_lt ha)
  refine ⟨?_,?_,by grind⟩
  · apply Classical.byContradiction; intro h0
    have h1 := Rat.mul_pos (a:=-duty T a b) (b:=a+b) (by grind) hp
    grind
  · apply Classical.byContradiction; intro h0
    have h1 := Rat.mul_pos (a:=duty T a b-T) (b:=a+b) (by grind) hp
    grind

theorem regret_upper {q : Law} {T s a b r : Rat} (u : Rat)
    (lo : -a ≤ q.B) (hi : q.B ≤ b) (hs : 0 ≤ s) (hs' : s ≤ T)
    (h1 : a*s ≤ r) (h2 : b*(T-s) ≤ r) :
    aware q u T - r ≤ score q u s := by
  have hn := Rat.mul_nonneg (a:=q.B+a) (b:=s) (by grind) hs
  have hp := Rat.mul_nonneg (a:=b-q.B) (b:=T-s) (by grind) (by grind)
  unfold aware score
  split <;> grind

/-- Exact worst-case regret relative to a single-law optimal ambiguous-bit
    policy at the same cost; the admissible set need not be a segment. -/
theorem sharp_regret {K : Law → Prop} {c u T a b : Rat} {low high : Law}
    (hk : Aligned K c u T) (hu : Range u T)
    (hm : K low) (hp : K high) (hl : low.B = -a) (hh : high.B = b)
    (ha : 0 < a) (hb : 0 < b)
    (bounds : ∀ q, K q → -a ≤ q.B ∧ q.B ≤ b) (r : Rat) :
    Online K c (fun q => aware q u T - r) ↔ a*duty T a b ≤ r := by
  rw [exact_switch hk hu]
  obtain ⟨h0,h1,hboth⟩ := balance hu.2.2.1 ha hb
  constructor
  · rintro ⟨s,_,_,hs⟩
    have l := hs low hm
    have k := hs high hp
    unfold aware score at l k
    rw [hl] at l
    rw [hh] at k
    have hs1 : a*s ≤ r := by split at l <;> grind
    have hs2 : b*(T-s) ≤ r := by split at k <;> grind
    by_cases h : s ≤ duty T a b
    · have hh' := Rat.mul_nonneg (a:=b) (b:=duty T a b-s) (by grind) (by grind)
      grind
    · have hh' := Rat.mul_nonneg (a:=a) (b:=s-duty T a b) (by grind) (by grind)
      grind
  · intro hv
    refine ⟨duty T a b,h0,h1,?_⟩
    intro q hq
    exact regret_upper u (bounds q hq).1 (bounds q hq).2 h0 h1 hv (by grind)

end RobustSwitch
