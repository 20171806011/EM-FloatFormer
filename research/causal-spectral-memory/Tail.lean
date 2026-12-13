import Horizon

noncomputable section
namespace Spectral
variable {X I Y A M : Type} [PseudoMetricSpace Y]
variable {F : X → I → X} {g : X → Y} {N : ℕ} {e u : ℝ}

/-- Absolute forgetting at a chosen depth, without a relative finite-word certificate. -/
def Tail (F : X → I → X) (g : X → Y) (N : ℕ) (u : ℝ) :=
  ∀ x y (s : List I), s.length = N → dist (g (advance F x s)) (g (advance F y s)) ≤ u

theorem accumulated (tail : Tail F g N u) (net : Net F g N M e) (x₀ : X)
    (plan : X → A) (he : 0 ≤ e) (hu : 0 ≤ u) (w s : List I) (hs : s.length ≤ N) :
    dist (g (advance F (advance F x₀ w) s))
      (g (advance F (net.center (state (deploy net x₀ plan) w)) s)) ≤
    u + ((N:ℝ) - s.length + 1)*e := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    have hn : (s.length:ℝ) ≤ N := by exact_mod_cast hs
    exact (net.hit x₀ s hs).trans (by nlinarith)
  | append_singleton w i ih =>
    by_cases hk : s.length = N
    · rw [hk]
      exact (tail _ _ s hk).trans (by linarith)
    · have hl : (i::s).length ≤ N := by simp only [List.length_cons]; omega
      have h := ih (i::s) hl
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,advance_cons,advance_cons] at h
      let m := state (deploy net x₀ plan) w
      have hb := net.hit (F (net.center m) i) s hs
      have hj := (dist_triangle _ _ _).trans (add_le_add h hb)
      unfold state
      rw [advance_append,advance_append]
      exact hj.trans (by linarith)

theorem tail_tracking (tail : Tail F g N u) (net : Net F g N M e) (x₀ : X)
    (plan : X → A) (he : 0 ≤ e) (hu : 0 ≤ u) (w : List I) :
    dist (g (advance F x₀ w)) (g (net.center (state (deploy net x₀ plan) w))) ≤
    u + ((N:ℝ)+1)*e := by
  simpa only [List.length_nil,Nat.cast_zero,sub_zero,advance_nil] using
    accumulated tail net x₀ plan he hu w [] (Nat.zero_le N)

theorem tail_realize (E : Experiment X Y A) (tail : Tail F E.target N u)
    (net : Net F E.target N M e) (x₀ : X) (he : 0 ≤ e) (hu : 0 ≤ u) :
    Succeeds F x₀ E.regret (deploy net x₀ E.select) (E.hi*(u+((N:ℝ)+1)*e)^2) := by
  intro w
  have h := tail_tracking tail net x₀ E.select he hu w
  exact (E.attain _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg h 2) E.upper_nonneg)

end Spectral

#print axioms Spectral.accumulated
#print axioms Spectral.tail_tracking
#print axioms Spectral.tail_realize
