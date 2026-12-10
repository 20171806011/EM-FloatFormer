import WalshRisk

namespace ThreeInterfaces
noncomputable section

abbrev V := ℝ×ℝ

def n2 (u : V) : ℝ := u.1^2 + u.2^2
def dot (u v : V) : ℝ := u.1*v.1+u.2*v.2
def neg (u : V) : V := (-u.1,-u.2)
def sc (c : ℝ) (u : V) : V := (c*u.1,c*u.2)
def ortho (u : V) : V := (u.2,-u.1)
def report (u θ : V) (η m : ℝ) : Prop := |m-dot u θ|≤η

theorem n2_sc (c : ℝ) (u : V) : n2 (sc c u)=c^2*n2 u := by
  unfold n2 sc
  dsimp
  ring

theorem dot_sc (c : ℝ) (u v : V) : dot u (sc c v)=c*dot u v := by
  unfold dot sc
  dsimp
  ring

theorem dot_neg_read (u v : V) : dot u (neg v)=-dot u v := by
  unfold dot neg
  dsimp
  ring

theorem n2_neg (u : V) : n2 (neg u)=n2 u := by
  simp [n2,neg]

theorem symmetric_zero_report (u θ : V) (η : ℝ) :
    report u (neg θ) η 0 ↔ report u θ η 0 := by
  simp [report,dot_neg_read]

theorem one_unit_probe_ambiguous (u : V) (R η : ℝ) (hu : n2 u=1) (he : 0≤η) :
    ∃ θ : V, n2 θ=R^2 ∧ report u θ η 0 ∧ report u (neg θ) η 0 := by
  let θ := sc R (ortho u)
  have N : n2 (ortho u)=1 := by unfold n2 ortho at *; dsimp at *; linarith
  have Z : dot u (ortho u)=0 := by unfold dot ortho; dsimp; ring
  have H : report u θ η 0 := by simp [report,θ,dot_sc,Z,he]
  refine ⟨θ,?_ ,H,(symmetric_zero_report u θ η).2 H⟩
  simp [θ,n2_sc,N]

theorem bisector_nonnegative_case (a b : V) (ha : n2 a=1) (hb : n2 b=1) (hab : 0≤dot a b) :
    ∃ v : V, n2 v=1 ∧ 2*(dot a v)^2≤1 ∧ 2*(dot b v)^2≤1 := by
  let D := 2+2*dot a b
  let g := Real.sqrt D
  let v0 : V := (a.2+b.2,-(a.1+b.1))
  have hd : 0<D := by dsimp [D]; linarith
  have hg : 0<g := Real.sqrt_pos.2 hd
  have hg2 : g^2=D := Real.sq_sqrt hd.le
  have hnorm : n2 v0=D := by
    unfold n2 dot at *
    dsimp [v0,D,dot]
    nlinarith
  have hneg : dot b v0=-(dot a v0) := by unfold dot; dsimp [v0]; ring
  have hl : (dot a v0)^2+(dot a b)^2=n2 a*n2 b := by
    unfold dot n2
    dsimp [v0]
    ring
  rw [ha,hb,mul_one] at hl
  have H : 2*(dot a v0)^2≤D := by
    dsimp [D]
    nlinarith [sq_nonneg (dot a b)]
  have G : (1/g)^2=1/D := by rw [div_pow,one_pow,hg2]
  let v := sc (1/g) v0
  have HA : 2*(dot a v)^2≤1 := by
    dsimp [v]
    rw [dot_sc,mul_pow,G]
    calc
      _ = (2*(dot a v0)^2)/D := by ring
      _ ≤ 1 := (div_le_iff₀ hd).2 (by simpa using H)
  have HB : 2*(dot b v)^2≤1 := by
    dsimp [v] at *
    rw [dot_sc,hneg,mul_neg,neg_sq]
    simpa [dot_sc] using HA
  refine ⟨v,?_ ,HA,HB⟩
  rw [show v=sc (1/g) v0 from rfl,n2_sc,G,hnorm,one_div_mul_cancel hd.ne']

theorem two_unit_vectors_small_projections (a b : V) (ha : n2 a=1) (hb : n2 b=1) :
    ∃ v : V, n2 v=1 ∧ 2*(dot a v)^2≤1 ∧ 2*(dot b v)^2≤1 := by
  by_cases hab : 0≤dot a b
  · exact bisector_nonnegative_case a b ha hb hab
  · have hs : dot a (neg b)=-(dot a b) := dot_neg_read a b
    obtain ⟨v,hv,hx,hy⟩ := bisector_nonnegative_case a (neg b) ha
      (by rw [n2_neg,hb]) (by rw [hs]; linarith)
    have He : dot (neg b) v=-(dot b v) := by unfold dot neg; dsimp; ring
    rw [He,neg_sq] at hy
    exact ⟨v,hv,hx,hy⟩

theorem two_unit_probe_common_zero_path (a b : V) (R η : ℝ)
    (ha : n2 a=1) (hb : n2 b=1) (he : 0≤η) :
    ∃ θ : V, n2 θ=min (R^2) (2*η^2) ∧
      (report a θ η 0 ∧ report b θ η 0) ∧ (report a (neg θ) η 0 ∧ report b (neg θ) η 0) := by
  obtain ⟨v,hv,hav,hbv⟩ := two_unit_vectors_small_projections a b ha hb
  let q := min (R^2) (2*η^2)
  have hq : 0≤q := le_min (by positivity) (by positivity)
  let r := Real.sqrt q
  have hrr : r^2=q := Real.sq_sqrt hq
  let θ := sc r v
  have HN : n2 θ=q := by simp [θ,n2_sc,hrr,hv]
  have H (w : V) (hw : 2*(dot w v)^2≤1) : report w θ η 0 := by
    have E : (dot w θ)^2≤η^2 := by
      dsimp [θ]
      rw [dot_sc,mul_pow,hrr]
      have h := mul_le_mul_of_nonneg_left hw hq
      have h' : q≤2*η^2 := min_le_right _ _
      nlinarith
    have h := abs_le_of_sq_le_sq E he
    simpa [report] using h
  exact ⟨θ,HN,⟨H a hav,H b hbv⟩,
    ⟨(symmetric_zero_report a θ η).2 (H a hav),(symmetric_zero_report b θ η).2 (H b hbv)⟩⟩

def unitX : V := (1,0)
def unitY : V := (0,1)

def chooseOrthogonal (R η m n : ℝ) : V :=
    if 2*η^2≤R^2 then (m,n) else (0,0)

theorem orthogonal_two_probe_upper (a b R η m n : ℝ) (θ : V) (hR : n2 θ≤R^2)
    (he : 0≤η) (hx : report unitX θ η m) (hy : report unitY θ η n) :
    meanRisk (goal a b θ.1 θ.2) (goal a b (chooseOrthogonal R η m n).1
      (chooseOrthogonal R η m n).2) ≤ min (R^2) (2*η^2) := by
  rw [polynomial_reader_exact_risk]
  unfold chooseOrthogonal
  split
  · next h =>
      rw [min_eq_right h]
      dsimp
      have ex : |θ.1-m|≤η := by simpa [report,dot,unitX,abs_sub_comm] using hx
      have ey : |θ.2-n|≤η := by simpa [report,dot,unitY,abs_sub_comm] using hy
      have ex' : (θ.1-m)^2≤η^2 := sq_le_sq.2 (by simpa [abs_of_nonneg he] using ex)
      have ey' : (θ.2-n)^2≤η^2 := sq_le_sq.2 (by simpa [abs_of_nonneg he] using ey)
      linarith
  · next h =>
      rw [min_eq_left (le_of_lt (lt_of_not_ge h))]
      simpa [n2] using hR

theorem adaptive_two_real_feedback_lower (a b R η : ℝ) (first : V) (second : ℝ→V)
    (choose : ℝ→ℝ→Reader) (hf : n2 first=1) (hs : n2 (second 0)=1) (he : 0≤η) :
    ∃ θ : V, n2 θ≤R^2 ∧ n2 (neg θ)≤R^2 ∧
      (report first θ η 0 ∧ report (second 0) θ η 0) ∧
      (report first (neg θ) η 0 ∧ report (second 0) (neg θ) η 0) ∧
      min (R^2) (2*η^2)≤max (meanRisk (goal a b θ.1 θ.2) (choose 0 0))
        (meanRisk (goal a b (-θ.1) (-θ.2)) (choose 0 0)) := by
  obtain ⟨θ,hθ,hp,hm⟩ := two_unit_probe_common_zero_path first (second 0) R η hf hs he
  refine ⟨θ,by rw [hθ]; exact min_le_left _ _,by rw [n2_neg,hθ]; exact min_le_left _ _,hp,hm,?_⟩
  rw [←hθ]
  exact opposite_couplings_worst a b θ.1 θ.2 (choose 0 0)

theorem one_real_feedback_lower (a b R η : ℝ) (first : V) (choose : ℝ→Reader)
    (hf : n2 first=1) (he : 0≤η) :
    ∃ θ : V, n2 θ=R^2 ∧ n2 (neg θ)=R^2 ∧ report first θ η 0 ∧
      report first (neg θ) η 0 ∧
      R^2≤max (meanRisk (goal a b θ.1 θ.2) (choose 0))
        (meanRisk (goal a b (-θ.1) (-θ.2)) (choose 0)) := by
  obtain ⟨θ,hθ,hp,hm⟩ := one_unit_probe_ambiguous first R η hf he
  refine ⟨θ,hθ,(n2_neg θ).trans hθ,hp,hm,?_⟩
  rw [←hθ]
  exact opposite_couplings_worst a b θ.1 θ.2 (choose 0)

#print axioms n2_sc
#print axioms dot_sc
#print axioms dot_neg_read
#print axioms n2_neg
#print axioms symmetric_zero_report
#print axioms one_unit_probe_ambiguous
#print axioms bisector_nonnegative_case
#print axioms two_unit_vectors_small_projections
#print axioms two_unit_probe_common_zero_path
#print axioms orthogonal_two_probe_upper
#print axioms adaptive_two_real_feedback_lower
#print axioms one_real_feedback_lower

end
end ThreeInterfaces
