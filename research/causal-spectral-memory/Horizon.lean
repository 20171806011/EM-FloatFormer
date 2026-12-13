import Trace

noncomputable section
namespace Spectral
variable {X U Y M A : Type} [PseudoMetricSpace Y]
variable {F : X → U → X} {g : X → Y} {N : ℕ} {a r s : ℝ}

/-- One extra layer is strictly smaller than the preceding finite maximum. -/
structure Certificate (F : X → U → X) (g : X → Y) (N : ℕ) (a : ℝ) : Prop where
  gain : 1 < a
  test : ∀ x y b, 0 ≤ b → Short F g N x y b → ∀ w : List U, w.length = N+1 →
    a^(N+1) * dist (g (advance F x w)) (g (advance F y w)) ≤ b

def Tube (F : X → U → X) (g : X → Y) (N : ℕ) (a : ℝ) (x y : X) (r : ℝ) : Prop :=
  ∀ w : List U, w.length ≤ N →
    a^w.length * dist (g (advance F x w)) (g (advance F y w)) ≤ r

theorem short_to_tube {x y : X} (ha : 1 ≤ a) (h : Short F g N x y r) :
    Tube F g N a x y (a^N*r) := by
  intro w hw
  exact mul_le_mul (pow_le_pow_right₀ ha hw) (h w hw) dist_nonneg
    (pow_nonneg (by linarith : 0 ≤ a) _)

theorem tube_to_short {x y : X} (ha : 1 ≤ a) (h : Tube F g N a x y r) :
    Short F g N x y r := by
  intro w hw
  exact (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ ha)).trans (h w hw)

theorem tube_now {x y : X} (h : Tube F g N a x y r) : dist (g x) (g y) ≤ r := by
  simpa [advance] using h [] (Nat.zero_le N)

theorem tube_le {x y : X} (h : Tube F g N a x y r) (hrs : r ≤ s) :
    Tube F g N a x y s :=
  fun w hw => (h w hw).trans hrs

theorem tube_add {x y z : X} (ha : 0 ≤ a) (h : Tube F g N a x y r)
    (k : Tube F g N a y z s) : Tube F g N a x z (r+s) := by
  intro w hw
  apply le_trans (mul_le_mul_of_nonneg_left
    (dist_triangle _ (g (advance F y w)) _) (pow_nonneg ha _))
  rw [mul_add]
  exact add_le_add (h w hw) (k w hw)

theorem tube_step (cert : Certificate F g N a) {x y : X} (h : Tube F g N a x y r)
    (u : U) : Tube F g N a (F x u) (F y u) (r/a) := by
  have ha : 0 < a := zero_lt_one.trans cert.gain
  intro w hw
  apply (le_div_iff₀ ha).mpr
  change a^w.length * dist (g (advance F x (u::w))) (g (advance F y (u::w))) * a ≤ r
  rw [mul_right_comm, ← pow_succ, ← List.length_cons]
  by_cases hk : (u::w).length ≤ N
  · exact h _ hk
  · have he : (u::w).length = N+1 := by simp only [List.length_cons] at *; omega
    rw [he]
    exact cert.test x y _ (dist_nonneg.trans (tube_now h))
      (tube_to_short cert.gain.le h) (u::w) he

theorem short_step (cert : Certificate F g N a) {x y : X}
    (h : Short F g N x y r) (u : U) : Short F g N (F x u) (F y u) r := by
  intro w hw
  by_cases hk : (u::w).length ≤ N
  · exact h (u::w) hk
  · have he : (u::w).length = N+1 := by simp only [List.length_cons] at *; omega
    have hr : 0 ≤ r := dist_nonneg.trans (h [] (Nat.zero_le N))
    exact (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ cert.gain.le)).trans
      (cert.test x y r hr h (u::w) he)

theorem finite_lookahead (cert : Certificate F g N a) (x y : X) (r : ℝ) :
    Close F g x y r ↔ Short F g N x y r := by
  refine ⟨fun h w _ => h w, ?_⟩
  intro h w
  induction w generalizing x y with
  | nil => exact h [] (Nat.zero_le N)
  | cons u w ih => exact ih _ _ (short_step cert h u)

/-- Covers are taken on an invariant domain, for example reachable states. -/
structure Net (F : X → U → X) (g : X → Y) (N : ℕ) (M : Type) (e : ℝ) where
  center : M → X
  code : X → M
  hit : ∀ x, Short F g N x (center (code x)) e

variable {e : ℝ}

def deploy (net : Net F g N M e) (x₀ : X) (plan : X → A) : Machine U M A where
  start := net.code x₀
  step m u := net.code (F (net.center m) u)
  plan m := plan (net.center m)

theorem tracking (cert : Certificate F g N a) (net : Net F g N M e)
    (x₀ : X) (plan : X → A) (hr : 0 ≤ r)
    (budget : r/a + a^N*e ≤ r) (w : List U) :
    Tube F g N a (advance F x₀ w)
      (net.center (state (deploy net x₀ plan) w)) r := by
  have ha : 0 < a := zero_lt_one.trans cert.gain
  induction w using List.reverseRecOn with
  | nil =>
    exact tube_le (short_to_tube cert.gain.le (net.hit x₀))
      ((le_add_of_nonneg_left (div_nonneg hr ha.le)).trans budget)
  | append_singleton w u ih =>
    unfold state at *
    rw [advance_append, advance_append]
    exact tube_le (tube_add ha.le (tube_step cert ih u)
      (short_to_tube cert.gain.le (net.hit _))) budget

theorem realize (E : Experiment X Y A) (cert : Certificate F E.target N a)
    (net : Net F E.target N M e) (x₀ : X) (hr : 0 ≤ r)
    (budget : r/a + a^N*e ≤ r) :
    Succeeds F x₀ E.regret (deploy net x₀ E.select) (E.hi*r^2) := by
  intro w
  have h := tube_now (tracking cert net x₀ E.select hr budget w)
  exact (E.attain _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg h 2) E.upper_nonneg)

theorem net_scale (ha : 1 < a) (N : ℕ) (r : ℝ) :
    r/a + a^N*((r - r/a)/a^N) = r := by
  have hp : 0 < a := zero_lt_one.trans ha
  rw [mul_div_cancel₀ _ (pow_pos hp N).ne']
  ring

end Spectral

#print axioms Spectral.short_to_tube
#print axioms Spectral.tube_to_short
#print axioms Spectral.tube_now
#print axioms Spectral.tube_le
#print axioms Spectral.tube_add
#print axioms Spectral.tube_step
#print axioms Spectral.short_step
#print axioms Spectral.finite_lookahead
#print axioms Spectral.tracking
#print axioms Spectral.realize
#print axioms Spectral.net_scale
