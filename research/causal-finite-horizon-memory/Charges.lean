import ExpRows
noncomputable section
namespace Marginal.Horizon
open Real

structure Budget (K : Tuning) (δ : ℝ) : Prop where
  better : K.δ ≤ δ
  inside : δ ≤ border K
  long : 8 ≤ countAt K

variable {K : Tuning} {δ u v x y g θ : ℝ}

def tilt (K : Tuning) (δ : ℝ) := δ/K.δ^2
def reserve (K : Tuning) (δ : ℝ) := 4*mesh K*(tilt K δ)^2
def offer (K : Tuning) (δ : ℝ) := 2*exp (-(δ^2/(8*K.δ^2)))
def tick (K : Tuning) (δ : ℝ) := offer K δ/(countAt K-4)
def low (K : Tuning) (δ : ℝ) := potential (tilt K δ) (reserve K δ) δ

theorem ticket_pos (K : Tuning) (δ : ℝ) : 0 < offer K δ :=
  mul_pos (by norm_num) (exp_pos _)
theorem tick_pos (b : Budget K δ) : 0 < tick K δ :=
  div_pos (ticket_pos _ _) (by linarith [b.long])
theorem tilt_pos (b : Budget K δ) : 0 < tilt K δ :=
  div_pos (K.pos.trans_le b.better) (pow_pos K.pos _)
theorem reserve_nn (K : Tuning) (δ : ℝ) : 0 ≤ reserve K δ :=
  mul_nonneg (mul_nonneg (by norm_num) (mesh_pos K).le) (sq_nonneg _)
theorem tilt_id (K : Tuning) (δ : ℝ) : K.δ^2*tilt K δ=δ := by
  have z := K.pos
  unfold tilt
  field_simp
theorem small_tilt (b : Budget K δ) : mesh K*tilt K δ ≤ 1/64 := by
  apply le_of_mul_le_mul_right _ (show 0 < K.δ^2 from pow_pos K.pos _)
  rw [mul_assoc,mul_comm (tilt K δ),tilt_id]
  linarith [area K,mul_le_mul_of_nonneg_left b.inside (mesh_pos K).le]

theorem tiny_reserve (b : Budget K δ) : reserve K δ ≤ tilt K δ/16 := by
  unfold reserve
  linarith [mul_le_mul_of_nonneg_right (small_tilt b) (tilt_pos b).le]

theorem reserve_spend (_b : Budget K δ) : reserve K δ*border K ≤ tilt K δ*δ/16 := by
  have h := mul_le_mul_of_nonneg_right (area K) (sq_nonneg (tilt K δ))
  have t : K.δ^2*(tilt K δ)^2 = tilt K δ*δ := by
    rw [sq (tilt K δ),← mul_assoc,tilt_id,mul_comm]
  unfold reserve
  linarith

theorem signs_ok (b : Budget K δ) {z : ℝ} (h : |z| ≤ 2*tilt K δ) :
    |z| *mesh K ≤ 1 ∧ z^2*mesh K ≤ reserve K δ := by
  have t := mul_le_mul_of_nonneg_right h (mesh_pos K).le
  have f := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at f
  unfold reserve
  constructor
  · linarith [small_tilt b]
  linarith [mul_le_mul_of_nonneg_right f (mesh_pos K).le]

theorem low_detect (b : Budget K δ) (hu : 0 ≤ u) (h : low K δ u x < 1) : |u-x| ≤ δ := by
  have t := tilt_pos b
  have j := mul_nonneg (reserve_nn K δ) hu
  let d := reserve K δ*u-tilt K δ*δ
  let y := tilt K δ*(u-x)
  change exp (d+y) + exp (d-y) < 1 at h
  have l : d+y < 0 := by linarith [add_one_le_exp (d+y),exp_pos (d-y)]
  have r : d-y < 0 := by linarith [add_one_le_exp (d-y),exp_pos (d+y)]
  unfold d y at l r
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ t <;> linarith

theorem low_admit (b : Budget K δ) (hu : u ≤ border K) (e : |u-x| ≤ 19*δ/24) :
    low K δ u x ≤ offer K δ := by
  have hd := K.pos.trans_le b.better
  have p := tilt_pos b
  have a := (mul_le_mul_of_nonneg_left hu (reserve_nn K δ)).trans (reserve_spend b)
  obtain ⟨l,k⟩ := abs_le.mp e
  have z : δ^2/(8*K.δ^2) = tilt K δ * δ/8 := by
    have b0 := K.pos; unfold tilt; field_simp
  rw [offer,z,two_mul,low,potential]
  apply add_le_add <;> rw [exp_le_exp] <;>
    linarith [mul_le_mul_of_nonneg_left l p.le,mul_le_mul_of_nonneg_left k p.le,mul_pos p hd]

theorem low_mix (b : Budget K δ) (l : 0 ≤ θ) (k : θ ≤ 1) (e : g+mesh K ≤ u)
    (v0 : v = g+θ*mesh K) (bound : |v-y| ≤ |u-x|) :
    (1-θ)*low K δ g y + θ*low K δ (g+mesh K) y ≤ low K δ u x := by
  let a := reserve K δ
  let z := tilt K δ
  have t : 0 < z := tilt_pos b
  have r : 0 ≤ a := reserve_nn K δ
  have f : a ≤ z/16 := tiny_reserve b
  obtain ⟨p,q⟩ := signs_ok b (show |a+z| ≤ 2*z by rw [abs_le]; constructor <;> linarith)
  obtain ⟨d,c⟩ := signs_ok b (show |a-z| ≤ 2*z by rw [abs_le]; constructor <;> linarith)
  have left := mix_exp (mesh_pos K) l k e v0 p q (-z*δ-z*y)
  have right := mix_exp (mesh_pos K) l k e v0 d c (-z*δ+z*y)
  change (1-θ)*potential z a δ g y + θ*potential z a δ (g+mesh K) y ≤ potential z a δ u x
  apply le_trans _ (pot_mono (r:=a) (l:=z) (δ:=δ) bound)
  change (1-θ)*potential z a δ g y + θ*potential z a δ (g+mesh K) y ≤ _
  have pos (w : ℝ) : -z*δ-z*y+(a+z)*w=a*w-z*δ+z*(w-y) := by ring
  have neg (w : ℝ) : -z*δ+z*y+(a-z)*w=a*w-z*δ-z*(w-y) := by ring
  change _ ≤ exp (_+reserve K δ*(u-v)) at left right
  rw [pos g,pos (g+mesh K),show -z*δ-z*y+(a+z)*v+reserve K δ*(u-v)=
    a*u-z*δ+z*(v-y) by change _+a*(u-v)=_; ring] at left
  rw [neg g,neg (g+mesh K),show -z*δ+z*y+(a-z)*v+reserve K δ*(u-v)=
    a*u-z*δ-z*(v-y) by change _+a*(u-v)=_; ring] at right
  unfold potential
  linarith only [left,right]

end Marginal.Horizon
#print axioms Marginal.Horizon.ticket_pos
#print axioms Marginal.Horizon.tick_pos
#print axioms Marginal.Horizon.tilt_pos
#print axioms Marginal.Horizon.reserve_nn
#print axioms Marginal.Horizon.tilt_id
#print axioms Marginal.Horizon.small_tilt
#print axioms Marginal.Horizon.tiny_reserve
#print axioms Marginal.Horizon.reserve_spend
#print axioms Marginal.Horizon.signs_ok
#print axioms Marginal.Horizon.low_detect
#print axioms Marginal.Horizon.low_admit
#print axioms Marginal.Horizon.low_mix
