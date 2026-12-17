import Init
/- Finite rational spine for held-out calibration, pricing and no-leak composition. -/
namespace Calibration
set_option maxHeartbeats 3000000

def total {T : Type} (f : T → Rat) : List T → Rat
  | [] => 0
  | x::xs => f x + total f xs

theorem total_add {T : Type} (f g : T → Rat) (xs : List T) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total] <;> grind
  | cons x xs ih => simp only [total, ih]; grind

theorem total_sub {T : Type} (f g : T → Rat) (xs : List T) :
    total (fun x => f x - g x) xs = total f xs - total g xs := by
  induction xs with
  | nil => simp only [total] <;> grind
  | cons x xs ih => simp only [total,ih]; grind

theorem total_scale {T : Type} (a : Rat) (f : T → Rat) (xs : List T) :
    total (fun x => a*f x) xs = a * total f xs := by
  induction xs with
  | nil => simp only [total] <;> grind
  | cons x xs ih => simp only [total,ih]; grind

theorem total_mono {T : Type} (f g : T → Rat) (xs : List T)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => simp only [total] <;> grind
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    simp only [total]; grind

theorem total_zero {T : Type} (xs : List T) :
    total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; grind

theorem total_nonneg {T : Type} (f : T → Rat) (xs : List T)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total f xs := by
  simpa only [total_zero] using total_mono (fun _ => 0) f xs h

theorem sum_zero_each {T : Type} (f : T → Rat) (xs : List T) (h : total f xs = 0)
    (hn : ∀ x ∈ xs, 0 ≤ f x) :
    ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [total,List.mem_cons] at *
    have hx := hn x (Or.inl rfl)
    have htail : ∀ y ∈ xs, 0 ≤ f y := fun y hy => hn y (Or.inr hy)
    have hz := total_nonneg f xs htail
    have hx0 : f x = 0 := by grind
    have hs0 : total f xs = 0 := by grind
    intro y hy
    rcases hy with hy|hy
    · simpa [hy] using hx0
    · exact ih hs0 htail y hy

theorem full_support_no_escape {T : Type} (q gap : T → Rat) (cs : List T)
    (hp : ∀ c ∈ cs, 0 < q c)
    (hn : ∀ c ∈ cs, 0 ≤ gap c)
    (he : total (fun c => q c * gap c) cs = 0) :
    ∀ c ∈ cs, gap c = 0 := by
  have good := sum_zero_each _ _ he (fun c hc =>
    Rat.mul_nonneg (show 0 ≤ q c by have := hp c hc; grind) (hn c hc))
  intro c hc
  have hz := good c hc
  by_cases hh : gap c = 0
  · exact hh
  · have h := Rat.mul_pos (hp c hc) (show 0 < gap c by have := hn c hc; grind)
    grind

theorem overlap_point (p q g h k : Rat) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : k ≤ g+h) :
    min p q*k ≤ p*g+q*h := by
  rw [Rat.min_def]; split
  · have hm := Rat.mul_le_mul_of_nonneg_left hk hp
    have h₂ := Rat.mul_le_mul_of_nonneg_right (show p ≤ q by grind) hh
    grind
  · have hm := Rat.mul_le_mul_of_nonneg_left hk hq
    have h₂ := Rat.mul_le_mul_of_nonneg_right (show q ≤ p by grind) hg
    grind

theorem overlap_cer {T : Type} (p q g h : T → Rat) (cs : List T) (k : Rat)
    (hp : ∀ c ∈ cs, 0 ≤ p c ∧ 0 ≤ q c)
    (hg : ∀ c ∈ cs, 0 ≤ g c ∧ 0 ≤ h c ∧ k ≤ g c+h c) :
    k*total (fun c => min (p c) (q c)) cs ≤
      total (fun c => p c*g c) cs + total (fun c => q c*h c) cs := by
  rw [← total_scale, ← total_add]
  apply total_mono
  intro c hc
  have hh := overlap_point _ _ _ _ _ (hp c hc).1 (hp c hc).2
    (hg c hc).1 (hg c hc).2.1 (hg c hc).2.2
  rw [Rat.mul_comm]
  exact hh

/-- Binary deployment sign prior matches the fair objective under either
    physical orientation; its correlation is multiplied, not its risk. -/
theorem parity_transport (a b t : Rat) :
    ((1+t)*a + (1-t)*(1-b) + (1-t)*(1-a) + (1+t)*b)/4 =
      1/2 - t*(1-a-b)/2 := by grind

theorem parity_fair (a b t : Rat) :
    ((1+t)*a + (1-t)*(1-b) + (1+t)*b + (1-t)*(1-a))/4 =
      1/2 - t*(1-a-b)/2 := by grind

theorem budget_transport (a b t : Rat) :
    ((1+t)*a + (1-t)*b + (1-t)*a + (1+t)*b)/4 = (a+b)/2 := by grind

theorem budget_per_truth (a t : Rat) :
    ((1+t)*a + (1-t)*a)/2 = a := by grind

theorem unit_moment_posterior (u v pu pv : Rat) :
    (u+v)*(pu+pv) = u*pu+v*pv+u*pv+v*pu := by grind

theorem symmetrization_bound (a b c d gap : Rat) (h₁ : gap+c ≤ a) (h₂ : gap+d ≤ b) :
    gap + (c+d)/2 ≤ max a b := by
  rw [Rat.max_def]
  split <;> grind

end Calibration
