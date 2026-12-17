import Rows

/-! The integer tangent inequality gives the separating linear functional
    without differentiation, including nonintegral (a+k)/k. -/
noncomputable section
namespace LagROC

theorem monotone_step (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    ((n:ℝ)+1)*(z^n-1) ≤ n*(z^(n+1)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have p := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (pow_nonneg hz n)) (sq_nonneg (z-1))
    rw [pow_succ] at ih
    rw [pow_succ z (n+1), pow_succ z n]
    linarith

theorem monotone_power {z : ℝ} (hz : 0 ≤ z) {s k : ℕ} (hk : 0 < k) (hs : k ≤ s) :
    (s:ℝ)*(z^k-1) ≤ k*(z^s-1) := by
  induction s, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ n le ih =>
    have h := monotone_step z hz n
    have pos : (0:ℝ) < n := by exact_mod_cast (hk.trans_le le)
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ pos
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℝ) by positivity),
      mul_le_mul_of_nonneg_left ih (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem tangent {z c w : ℝ} (pz : prob z) (hc : 0 < c) {s n k : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (hs : n ≤ s) (hw : 0 ≤ w)
    (slope : w*s*c^s = k*c^k) :
    1-c^k+w*c^s ≤ 1-z^k+w*z^n := by
  have main : 1-c^k+w*c^s ≤ 1-z^k+w*z^s := by
    have h := monotone_power (div_nonneg pz.1 hc.le) hk (hn.trans hs)
    have kpos : (0:ℝ) < k := by exact_mod_cast hk
    have mul := mul_le_mul_of_nonneg_left h (mul_nonneg hw (pow_nonneg hc.le s))
    rw [show w * c^s * (s * ((z/c)^k-1)) = (w * s * c^s)*((z/c)^k-1) by ring,
        slope] at mul
    rw [div_pow, div_pow] at mul
    field_simp at mul
    linarith
  exact main.trans (by linarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pz.1 pz.2 hs) hw])

theorem no_probe (f g H h : Map) {a k : ℕ} {x w R : ℝ}
    (px : prob x) (ha : Even a) (hk : 1 ≤ k)
    (hw : prob w) (hy : R ≤ w/2)
    (hs : F h (late f g H a k x) ≤ 1)
    (test : ∀ z, prob z → R ≤ 1-z^k+w*z^(a+k)) :
    R ≤ 1-F h (late f g H a k x)+w*F h (early f g H a k x) := by
  obtain ⟨q,pq,hq⟩ := fixed (comp H f)
  rcases lt_or_ge (comp f H).b 0 with neg|pos
  · exact hy.trans (negative f g H h hq pq ha hk neg hs hw)
  have bnd := (bounded (comp f H)).2
  have p := reduce f g H h a k (x:=x) hq
  rw [p.1, p.2]
  have h1 := h.good _ (f.good _ pq)
  have h2 := h.good _ (g.good _ pq)
  have h3 := h.good _ (g.good _ px)
  apply le_trans _ (envelope h1 h2 h3 (pow_nonneg pos (a+k))
    (pow_le_pow_of_le_one pos bnd (show k ≤ a+k by omega)) hw)
  exact le_min (test _ ⟨pos,bnd⟩) (by linarith [hw.1])

theorem attain {z : ℝ} (p : prob z) (a k : ℕ) :
    ∃ f g H : Map, early f g H a k 0 = z^(a+k) ∧ late f g H a k 0 = z^k := by
  let f : Map := ⟨0,z,by
    intro x h
    rw [zero_add]
    exact ⟨mul_nonneg p.1 h.1, (mul_le_of_le_one_right p.1 h.2).trans p.2⟩⟩
  let g : Map := ⟨1,0,fun _ _ => by norm_num [prob]⟩
  let H : Map := ⟨0,1,fun _ h => by simpa using h⟩
  have q : F (comp f H) 0 = 0 := by simp [comp,F,f,H]
  refine ⟨f,g,H,?_⟩
  unfold early late
  rw [powered _ q,powered _ q]
  simp [comp,F,f,g,H]

#print axioms monotone_step
#print axioms monotone_power
#print axioms tangent
#print axioms no_probe
#print axioms attain
end LagROC
