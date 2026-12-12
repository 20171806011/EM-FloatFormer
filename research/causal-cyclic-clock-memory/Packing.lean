import Alignment
noncomputable section
namespace Marginal
variable {d w v s t a b r y : ℝ} {p : ℕ}

theorem spaced (hd : 0 < d) (f : Full p t d r s w) (g : Full p t d r a v)
    (over : s ≤ a) (touch : a < s+w) : s=a ∧ w=v := by
  have vw := g.maximal s w f.toPatch over touch
  have h := mult_trans (nested f.depth g.depth vw hd) g.loc
  have z := coarse_room (show aligned t a w from h) f.loc
    ⟨1,by simp⟩ f.size.2.1 touch
  have eq : s=a := by linarith
  have v0 := g.size.2.1
  exact ⟨eq,le_antisymm vw (f.maximal _ _ g.toPatch eq.ge (by linarith))⟩

theorem not_thin (f : Full p t d r s w) (hp : 0 < p) (hr : 0 < r)
    (e : r^p*s ≤ 1) (free : w ≠ d) : r^p*s^(p+1) ≤ (8*w)^p := by
  have w0 := f.size.2.1
  have z : dyad d (2*w) := by
    obtain ⟨n,h⟩ := f.depth
    cases n with
    | zero => exact False.elim (free (by simpa using h))
    | succ n => exact ⟨n,by rw [h,pow_succ]; ring⟩
  obtain ⟨k,h⟩ := f.loc
  let i := (k+1)/2
  let a := t-(i:ℝ)*(2*w)
  have j : (k:ℝ) ≤ 2*i := by exact_mod_cast (show k ≤ 2*i by unfold i; omega)
  have l : 2*(i:ℝ) ≤ k+1 := by exact_mod_cast (show 2*i ≤ k+1 by unfold i; omega)
  have left : s-w ≤ a := by unfold a; nlinarith
  have right : a ≤ s := by unfold a; nlinarith
  apply parent_width hp hr f.size e left
  intro q
  have b := f.maximal a (2*w) ⟨z,⟨i,by unfold a; ring⟩,q⟩ right (by linarith)
  linarith

theorem rank_gap (hp : 0 < p) (hr : 0 < r)
    (f : Full p t d r s w) (e : r^p*s ≤ 1) (b1 : 1 ≤ s+w)
    (free : w ≠ d) (h : s+w ≤ a) :
    r ≤ 16*p*(phi p s - phi p a) := by
  have w0 := f.size.2.1
  have s0 := f.size.1
  have b0 : 0 < s+w := by positivity
  have small := (not_too_old f.size hp e b1).1
  have bound : r*s ≤ 8*w*phi p s := by
    have u := phi_pos p s
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    rw [mul_pow,mul_pow]
    calc
      _ = r^p*s^(p+1)*phi p s^p := by
        rw [pow_succ]; linear_combination -(r^p*s^p)*(phi_law hp s0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (not_thin f hp hr e free) (by positivity)
  have l := phi_law hp s0
  have m := phi_law hp b0
  have g := phi_anti hp s0 (le_add_of_nonneg_right w0.le)
  have h' := power_error (phi_pos _ _).le g p
  have q : w*phi p s ≤ p*(phi p s-phi p (s+w))*(s+w) := by
    have aux := mul_le_mul_of_nonneg_left h' (show 0 ≤ s*(s+w) by positivity)
    linear_combination aux + (p*(phi p s-phi p (s+w))*(s+w)-
      (s+w)*phi p s)*l + (s*phi p s)*m
  have dec := phi_anti hp b0 h
  have up := mul_le_mul (sub_le_sub_left dec (phi p s))
    (show s+w ≤ 2*s by linarith) b0.le (sub_nonneg.mpr (dec.trans g))
  apply le_of_mul_le_mul_right _ s0
  linarith [mul_le_mul_of_nonneg_left up (show 0 ≤ (p:ℝ) by positivity)]

end Marginal
#print axioms Marginal.spaced
#print axioms Marginal.not_thin
#print axioms Marginal.rank_gap
