import Roots
noncomputable section
namespace Marginal

variable {p : ℕ} {x u a b c h g r τ : ℝ}

theorem glide_mono (hp : 0 < p) (ha : 0 ≤ a) (hx : 0 < x) (xu : x ≤ u) :
    glide p a x ≤ glide p a u :=
  phi_anti hp (add_pos_of_pos_of_nonneg (inv_pos p (hx.trans_le xu)) ha)
    (add_le_add_left (inv_anti p hx xu) _)

theorem glide_small (hp : 0 < p) (ha : 0 ≤ a) (hu : 0 < u) :
    glide p a u ≤ u :=
  (phi_anti hp (inv_pos p hu) (le_add_of_nonneg_right ha)).trans_eq (phi_inv hp hu)

theorem glide_factor (hp : 0 < p) (ha : 0 ≤ a) (hu : 0 < u) :
    glide p a u = u * phi p (1+a*u^p) := by
  have w := mul_pos hu (phi_pos p (1+a*u^p))
  have z : invAge p (u * phi p (1+a*u^p)) = invAge p u + a := by
    rw [invAge,mul_pow,← one_div_mul_one_div]
    change invAge p u * invAge p (phi p (1+a*u^p)) = _
    rw [inv_phi hp (by positivity),invAge]
    field_simp
  exact (congrArg (phi p) z.symm).trans (phi_inv hp w)

/-- One-step slack, including a lower witness that may lie below x. -/
theorem attenuation (hp : 0 < p) (ha : 1 ≤ a) (hx : 0 < x)
    (hu : 0 < u) (u1 : u ≤ 1) (hr : 0 ≤ r)
    (budget : 2*p*r ≤ τ) (err : u-x ≤ τ) :
    glide p a u - glide p a x + r*u^p ≤ τ := by
  have a0 : 0 ≤ a := by linarith
  let g := phi p (1+a*u^p)
  have g0 := phi_pos p (1+a*u^p)
  have g1 : g ≤ 1 := phi_cap hp (le_add_of_nonneg_right (by positivity))
  have q : 0 ≤ τ := le_trans (by positivity) budget
  have d : glide p a u - glide p a x ≤ g*τ := by
    rcases le_total x u with z|z
    · have v : g ≤ phi p (1+a*x^p) := phi_anti hp (by positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx.le z _) a0) _)
      rw [glide_factor hp a0 hu,glide_factor hp a0 hx]
      change u*g-x*_ ≤ _
      have gp : 0 ≤ g := g0.le
      nlinarith [mul_le_mul_of_nonneg_left err gp,mul_le_mul_of_nonneg_left v hx.le]
    exact (sub_nonpos.mpr (glide_mono hp a0 hu z)).trans (mul_nonneg g0.le q)
  have m : g^p*(1+a*u^p)=1 := by rw [mul_comm]; exact phi_law hp (by positivity)
  have loss := neutral_loss hu.le u1 g0.le g1 ha m
  change u^p ≤ 2*p*(1-g) at loss
  nlinarith [mul_le_mul_of_nonneg_left loss hr,
    mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr g1)]

theorem slower_error (hp : 0 < p) (hb : 0 ≤ b)
    (ba : b ≤ a) (hu : 0 < u) (hr : 0 ≤ r) (limit : (a-b)*u ≤ r) :
    glide p b u - glide p a u ≤ r*u^p := by
  let s := invAge p u + b
  have s0 : 0 < s := add_pos_of_pos_of_nonneg (inv_pos _ hu) hb
  have st : s ≤ invAge p u+a := by unfold s; linarith
  obtain ⟨low,z⟩ := age_shift hp s0 (phi_pos _ _) (phi_pos _ _) st
    (phi_law hp s0) (phi_law hp (s0.trans_le st))
  have v := glide_small hp hb hu
  change phi p s ≤ u at v
  have x : s*(phi p s-phi p (invAge p u+a)) ≤ r := by
    rw [show invAge p u+a-s=a-b by unfold s; ring] at z
    exact z.trans ((mul_le_mul_of_nonneg_left v (sub_nonneg.mpr ba)).trans limit)
  have m : 1 ≤ s*u^p := by
    unfold s invAge
    rw [add_mul,one_div,inv_mul_cancel₀ (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  apply le_of_mul_le_mul_left _ s0
  exact x.trans (by nlinarith)

theorem glide_guard (hp : 0 < p) (ha : 1 ≤ a) (hx : 0 < x)
    (hu : 0 < u) (u1 : u ≤ 1) (hr : 0 ≤ r) (budget : 2*p*r ≤ τ)
    (err : u-x ≤ τ) (hb : 0 ≤ b) (ba : b ≤ a) (limit : (a-b)*u ≤ r) :
    glide p b u - glide p a x ≤ τ := by
  linarith [attenuation hp ha hx hu u1 hr budget err,slower_error hp hb ba hu hr limit]

def ladder (x u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => u*ladder x u n+x^(n+1)

theorem ladder_id (x u : ℝ) (n : ℕ) :
    (u-x)*ladder x u n = u^(n+1)-x^(n+1) := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [ladder,pow_succ _ (n+1),pow_succ _ (n+1)]
    linear_combination u*ih

theorem ladder_positive (hx : 0 < x) (hu : 0 < u) (n : ℕ) :
    0 < ladder x u n := by
  induction n with
  | zero => simp [ladder]
  | succ n ih => rw [ladder]; positivity

theorem ladder_ratio (hx : 0 < x) (hu : 0 < u) (_ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (i : x ≤ h*a) (j : u ≤ h*b) (n : ℕ) :
    ladder x u n ≤ h^n * ladder a b n := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [ladder,ladder,pow_succ h]
    have q := pow_le_pow_left₀ hx.le i (n+1)
    rw [mul_pow,pow_succ h] at q
    linarith [mul_le_mul j ih (ladder_positive hx hu _).le (by positivity)]

theorem load_pow (hp : 0 < p) (hc : 0 < c) (hx : 0 < x) :
    (loadAt p c x)^p = x^p/2+c := by
  have e := phi_law hp (by positivity : 0 < 1/(x^p/2+c))
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity : x^p/2+c ≠ 0),one_mul] at e
  exact e

theorem load_bounds (hp : 0 < p) (hc : 1/4 ≤ c) (cc : c ≤ 1/2)
    (hx : 0 < x) (xu : x ≤ u) (u1 : u ≤ 1) :
    loadAt p c x ≤ loadAt p c u ∧ loadAt p c u ≤ 1 ∧
    loadAt p c u - loadAt p c x ≤ 2*(u-x)/3 := by
  have c0 : 0 < c := by linarith
  have hu := hx.trans_le xu
  let a := loadAt p c x
  let b := loadAt p c u
  have ha : 0 < a := phi_pos _ _
  have hb : 0 < b := phi_pos _ _
  have ea : a^p = x^p/2+c := load_pow hp c0 hx
  have eb : b^p = u^p/2+c := load_pow hp c0 hu
  have d := pow_le_pow_left₀ hx.le xu p
  have e : u^p ≤ 1 := by simpa using pow_le_pow_left₀ hu.le u1 p
  have ab : a ≤ b := le_of_pow_le_pow_left₀ hp.ne' hb.le (by linarith)
  refine ⟨ab,le_of_pow_le_pow_left₀ hp.ne' zero_le_one (by rw [one_pow]; linarith),?_⟩
  let h := u/b
  have hh : 0 < h := by unfold h; positivity
  have j : u = h*b := by unfold h; field_simp
  have i : x ≤ h*a := by
    apply le_of_mul_le_mul_right _ hb
    rw [mul_right_comm h a b,← j]
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    rw [mul_pow,mul_pow,ea,eb]
    nlinarith
  let n := p-1
  have n1 : n+1=p := by unfold n; omega
  have h4 : h^n ≤ 4/3 := by
    rcases le_total h 1 with k|k
    · have w : h^n ≤ 1 := by simpa using pow_le_pow_left₀ hh.le k n
      linarith
    apply (pow_le_pow_right₀ k (show n ≤ p by omega)).trans
    apply le_of_mul_le_mul_right _ (show 0 < b^p by positivity)
    have zz : h^p*b^p = u^p := by rw [← mul_pow,← j]
    linarith
  have pos := ladder_positive ha hb n
  have k := (ladder_ratio hx hu ha hb hh i j.le n).trans
    (mul_le_mul_of_nonneg_right h4 pos.le)
  have v := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr xu)
  rw [ladder_id,n1] at v
  have w := ladder_id a b n
  rw [n1,ea,eb] at w
  apply le_of_mul_le_mul_right _ pos
  change (b-a)*_ ≤ _
  linarith

end Marginal
#print axioms Marginal.glide_mono
#print axioms Marginal.glide_small
#print axioms Marginal.glide_factor
#print axioms Marginal.attenuation
#print axioms Marginal.slower_error
#print axioms Marginal.glide_guard
#print axioms Marginal.ladder_id
#print axioms Marginal.ladder_positive
#print axioms Marginal.ladder_ratio
#print axioms Marginal.load_pow
#print axioms Marginal.load_bounds
