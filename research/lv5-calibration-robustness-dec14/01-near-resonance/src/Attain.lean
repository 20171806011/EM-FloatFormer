import Geometry

noncomputable section
namespace Near

theorem face_A {d e y z a b : ℝ}
    (hd : 373/1000 ≤ d) (hd' : d ≤ 377/1000)
    (he : 373/1000 ≤ e) (he' : e ≤ 377/1000)
    (hy : 249/1000 ≤ y) (hy' : y ≤ 251/1000)
    (hz : 249/1000 ≤ z) (hz' : z ≤ 251/1000)
    (ha : 249/1000 ≤ a) (ha' : a ≤ 251/1000)
    (hb : 499/1000 ≤ b) (hb' : b ≤ 501/1000) :
    ∃ u v r : ℝ, 0 < u ∧ 0 < v ∧ 0 < r ∧ u+v+r=1 ∧
      (u+v)*d+r*(1-y)=b ∧ u*d*(1-z)+v*d*z+r*e*(1-y)=a := by
  have hgap : 0 < 1-y-d := by linarith
  have hp := mul_pos (by linarith : 0 < d) (by linarith : 0 < 1-2*z)
  let r := (b-d)/(1-y-d)
  have hr : r*(1-y-d)=b-d := div_mul_cancel₀ _ hgap.ne'
  have hl : 322/1000 ≤ r := (le_div_iff₀ hgap).mpr (by linarith)
  have hh : r ≤ 345/1000 := (div_le_iff₀ hgap).mpr (by linarith)
  have hl' : 0 < r := by linarith
  have hh' : 0 < 1-r := by linarith
  have hlw : (1-r)*(d*z)+r*(e*(1-y)) < a := by
    have h1 := mul_le_mul (by linarith : 1-r ≤ 678/1000)
      (mul_le_mul hd' hz' (by linarith) (by norm_num))
      (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have h2 := mul_le_mul hh (mul_le_mul he' (by linarith : 1-y ≤ 751/1000)
      (by linarith) (by norm_num)) (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith only [h1,h2,ha]
  have hhi : a < (1-r)*(d*(1-z))+r*(e*(1-y)) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hd (by linarith : 749/1000 ≤ 1-z)
      (by norm_num) (by linarith)) hh'.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul he (by linarith : 749/1000 ≤ 1-y)
      (by norm_num) (by linarith)) hl'.le
    linarith only [h1,h2,ha']
  let u := (a-(1-r)*(d*z)-r*(e*(1-y)))/(d*(1-2*z))
  have hu : u*(d*(1-2*z))=a-(1-r)*(d*z)-r*(e*(1-y)) := div_mul_cancel₀ _ hp.ne'
  have hu0 : 0 < u := div_pos (by linarith only [hlw]) hp
  have hu1 : u < 1-r := (div_lt_iff₀ hp).mpr (by linarith only [hhi])
  refine ⟨u,1-r-u,r,hu0,sub_pos.mpr hu1,hl',?_,?_,?_⟩ <;> linarith only [hr,hu]

theorem face_B {d e y z a b : ℝ}
    (hd : 373/1000 ≤ d) (hd' : d ≤ 377/1000)
    (he : 373/1000 ≤ e) (he' : e ≤ 377/1000)
    (hy : 249/1000 ≤ y) (hy' : y ≤ 251/1000)
    (hz : 249/1000 ≤ z) (hz' : z ≤ 251/1000)
    (ha : 249/1000 ≤ a) (ha' : a ≤ 251/1000)
    (hb : 499/1000 ≤ b) (hb' : b ≤ 501/1000) :
    ∃ u r s : ℝ, 0 < u ∧ 0 < r ∧ 0 < s ∧ u+r+s=1 ∧
      u*d+r*(1-y)+s*y=b ∧ u*d*(1-z)+r*e*(1-y)+s*e*y=a := by
  have p : 0 < 1-2*y := by linarith
  have hp := mul_pos (by linarith : 0 < d) (by linarith : 0 < 1-z-e)
  let u := (a-e*b)/(d*(1-z-e))
  have hu : u*(d*(1-z-e))=a-e*b := div_mul_cancel₀ _ hp.ne'
  have hl : 42/100 ≤ u := by
    apply (le_div_iff₀ hp).mpr
    have h1 := mul_le_mul hd' (by linarith : 1-z-e ≤ 378/1000) (by linarith) (by norm_num)
    have h2 := mul_le_mul he' hb' (by linarith) (by norm_num)
    linarith only [h1,h2,ha]
  have hh : u ≤ 47/100 := by
    apply (div_le_iff₀ hp).mpr
    have h1 := mul_le_mul hd (by linarith : 372/1000 ≤ 1-z-e) (by norm_num) (by linarith)
    have h2 := mul_le_mul he hb (by norm_num) (by linarith)
    linarith only [h1,h2,ha']
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < 1-u := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hd' hu0.le
  have h₂ := mul_le_mul_of_nonneg_left hy' hu1.le
  have h₃ := mul_le_mul hl hd (by norm_num) hu0.le
  have h₄ := mul_le_mul (by linarith : 53/100 ≤ 1-u)
    (by linarith : 749/1000 ≤ 1-y) (by norm_num) hu1.le
  let r := (b-u*d-(1-u)*y)/(1-2*y)
  have hr : r*(1-2*y)=b-u*d-(1-u)*y := div_mul_cancel₀ _ p.ne'
  have hr0 : 0 < r := div_pos (by linarith only [h₁,h₂,hb,hh]) p
  have hr1 : r < 1-u := (div_lt_iff₀ p).mpr (by linarith only [h₃,h₄,hb'])
  have hr' := congrArg (fun z => e*z) hr
  refine ⟨u,r,1-u-r,hu0,hr0,sub_pos.mpr hr1,?_,?_,?_⟩ <;> linarith only [hu,hr,hr']

theorem from_masses_A {u v r d e y z a b j h k : ℝ}
    (hb : (u+v)*d+r*(1-y)=b) (ha : u*d*(1-z)+v*d*z+r*e*(1-y)=a)
    (hm : u+v+r=1) (hk : k*(1-y-d)=(h-j)*e*(1-y)) :
    u*d*(1-z)*j+v*d*z*j+r*e*(1-y)*h = plane j k (-k*d) a b := by
  rw [plane,←ha,←hb]
  linarith only [congrArg (fun t => r*t) hk,congrArg (fun t => k*d*t) hm]

theorem from_masses_B {u r s d e y z a b j h k : ℝ}
    (hb : u*d+r*(1-y)+s*y=b) (ha : u*d*(1-z)+r*e*(1-y)+s*e*y=a)
    (hk : k*(1-z-e)=(j-h)*(1-z)) :
    u*d*(1-z)*j+r*e*(1-y)*h+s*e*y*h = plane (h+k) (-k*e) 0 a b := by
  rw [plane,←ha,←hb]
  linarith only [congrArg (fun t => u*d*t) hk]

end Near

