import Flood
noncomputable section
namespace Tilt

abbrev Profile := ℕ → ℕ → ℝ → ℝ

-- The same weighted count w=r+2*s is used in both lower tests. A post
-- attempt only on the low proposal charges two units on half the branches.
def Node (u : ℝ) (G : Profile) (n w : ℕ) (x y : ℝ) :=
  G (n+1) w (avg x y) ≤ avg (G n w x) (G n w y) ∨
    (G (n+1) w (avg x y) ≤ aim ((1+u)/2) (G n (w-1) x) (G n (w-1) y) ∧
     (2 ≤ w → G (n+1) w (avg x y) ≤
      avg (G n w x) (aim u (G n (w-2) x) (G n (w-2) y))))

structure Certificate (u : ℝ) (G : Profile) : Prop where
  idle : ∀ n x, onUnit x → G n 0 x ≤ x
  full : ∀ n w, Stable u (G n w)
  node : ∀ n w x y, 0<w → w≤2*n → onUnit x → onUnit y → y ≤ x → Node u G n w x y

variable {u : ℝ} {G : Profile} {n : ℕ}

theorem value_swap (u : ℝ) (r s : ℕ) (L R : Event n) :
    value u r s (.split L R) = value u r s (.split R L) := by
  rw [value,value,avg_flip]
  unfold choosePre
  rw [max_comm (aim _ _ _)]

theorem node_bound (a : 0 ≤ u) (b : u ≤ 1) (r s : ℕ) (h : 0 < r+s)
    (L R : Event n) (d : Node u G n (r+2*s) (mass L) (mass R))
    (l : ∀ r s, G n (r+2*s) (mass L) ≤ value u r s L)
    (m : ∀ r s, G n (r+2*s) (mass R) ≤ value u r s R) :
    G (n+1) (r+2*s) (avg (mass L) (mass R)) ≤ value u r s (.split L R) := by
  rcases d with wait|⟨pre,post⟩
  · exact wait.trans ((avg_mono (l r s) (m r s)).trans (wait_bound _ _ _ _ _))
  by_cases hr : 0<r
  · rw [show r+2*s-1=r-1+2*s by omega] at pre
    have p := pre_bound u r s L R hr
    exact pre.trans ((aim_mono (by linarith) (by linarith) (l (r-1) s) (m (r-1) s)).trans
      ((le_max_left _ _).trans p))
  specialize post (by omega)
  rw [show r+2*s-2=r+2*(s-1) by omega] at post
  exact post.trans ((avg_mono (l r s) (aim_mono a b (l r (s-1)) (m r (s-1)))).trans
    (post_bound u r s L R (by omega)).1)

theorem lower_from_certificate (a : 0 ≤ u) (b : u ≤ 1) (e : Certificate u G)
    (A : Event n) (r s : ℕ) : G n (r+2*s) (mass A) ≤ value u r s A := by
  induction A generalizing r s with
  | leaf x => exact filled a b _ (e.full _ _) (.leaf x) r s (by omega)
  | @split t L R l m =>
    by_cases g : t+1 ≤ r+s
    · exact filled a b _ (e.full _ _) (.split L R) _ _ g
    by_cases z : r+s=0
    · obtain ⟨rfl,rfl⟩ := (show r=0 ∧ s=0 by omega)
      rw [idle]
      exact e.idle _ _ (mass_unit _)
    rw [mass]
    rcases le_total (mass R) (mass L) with q|q
    · exact node_bound a b r s (by omega) L R
        (e.node t _ _ _ (by omega) (by omega) (mass_unit _) (mass_unit _) q) l m
    rw [value_swap,avg_flip]
    exact node_bound a b r s (by omega) R L
      (e.node t _ _ _ (by omega) (by omega) (mass_unit _) (mass_unit _) q) m l

-- Algebraic bridge: same-parameter trial beats parent by at least h.
-- Both pre children lose at most h; post loses at most 2h on only one branch.
theorem trial_cost {x X Y x₁ y₁ x₂ y₂ h v : ℝ} (a : 0 ≤ u) (b : u ≤ 1)
    (margin : v+h ≤ aim ((1+u)/2) X Y)
    (retained : X ≤ x) (pl : X-h ≤ x₁) (pr : Y-h ≤ y₁)
    (ql : X-2*h ≤ x₂) (qr : Y-2*h ≤ y₂) :
    v ≤ aim ((1+u)/2) x₁ y₁ ∧ v ≤ avg x (aim u x₂ y₂) := by
  have f := aim_mono (p:=(1+u)/2) (by linarith) (by linarith) pl pr
  have d := avg_mono retained (aim_mono a b ql qr)
  unfold aim avg at *
  constructor <;> linarith only [margin,f,d]

theorem waiting_cost {x y h w v : ℝ}
    (time : v+h ≤ w) (curvature : w-avg x y ≤ h) : v ≤ avg x y := by
  linarith

theorem small_split_room (e : ℝ) (a : 0 < e) (b : e < 1/4) :
    (1+e/3)^2*(1-e)^2 < 1 := by
  have h : 0 < (1+e/3)*(1-e) := mul_pos (by linarith) (by linarith)
  have w : (1+e/3)*(1-e) < 1 := by nlinarith
  rw [← mul_pow]
  nlinarith

theorem large_split_room (e : ℝ) (a : 0 < e) (b : e < 1/4) :
    1 < (1-e/8)*(1+e/3) := by
  nlinarith

end Tilt
end

#print axioms Tilt.value_swap
#print axioms Tilt.node_bound
#print axioms Tilt.lower_from_certificate
#print axioms Tilt.trial_cost
#print axioms Tilt.waiting_cost
#print axioms Tilt.small_split_room
#print axioms Tilt.large_split_room
