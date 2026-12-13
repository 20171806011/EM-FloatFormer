import TwoBank

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Survey

/-- An offline exact scalar measurement is any linear functional of
the hidden direction. The next query may use the whole real transcript. -/
inductive Survey (J : Type) [Fintype J] : ℕ → Type
  | done : Survey J 0
  | step {n : ℕ} (v : Plane J) (next : ℝ → Survey J n) : Survey J (n+1)

variable {J : Type} [Fintype J]
variable {n d : ℕ}

def audit (x : Plane J) : {n : ℕ} → Survey J n → List ℝ
  | _,.done => []
  | _,.step v next => ⟪x,v⟫_ℝ::audit x (next ⟪x,v⟫_ℝ)

def playbook (x : Plane J) : {n : ℕ} → Survey J n → (Fin n → Plane J)
  | _,.done => Fin.elim0
  | _,.step v next => Fin.cons v (playbook x (next ⟪x,v⟫_ℝ))

theorem audit_equal (x y : Plane J) (S : Survey J n)
    (h : ∀ i,⟪y,playbook x S i⟫_ℝ=⟪x,playbook x S i⟫_ℝ) :
    audit y S=audit x S := by
  induction S with
  | done => rfl
  | step v next ih =>
    have he : ⟪y,v⟫_ℝ=⟪x,v⟫_ℝ := h 0
    rw [audit,audit,he]
    refine congrArg (List.cons _) (ih _ ?_)
    intro i
    simpa only [playbook,Fin.cons_succ] using h i.succ

def scalarProgram (p : Fin n → Plane (Fin d)) : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ∑ j,v j*p i j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]

theorem silent_direction (p : Fin n → Plane (Fin d)) (hn : n<d) :
    ∃ u : Facing (Fin d),∀ i,⟪u.v,p i⟫_ℝ=0 := by
  have hk : LinearMap.ker (scalarProgram p)≠⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [Module.finrank_pi,Fintype.card_fin] using hn)
  obtain ⟨v,hv,he⟩ := (Submodule.ne_bot_iff _).mp hk
  let x : Plane (Fin d) := WithLp.toLp 2 v
  have hx : x≠0 := fun h => he (congrArg (fun y : Plane (Fin d) => y.ofLp) h)
  have hu : ‖unitVector x‖=1 := by
    rw [unitVector,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  refine ⟨⟨_,hu⟩,fun i => ?_⟩
  change ⟪unitVector x,p i⟫_ℝ=0
  have hb : ⟪x,p i⟫_ℝ=0 := by
    rw [plane_product]
    exact congrFun (LinearMap.mem_ker.mp hv) i
  rw [unitVector,real_inner_smul_left,hb,mul_zero]

end Survey

section JointMeter

variable {J : Type} [Fintype J]

def jointMeter (a : Direction) (b : PanelCmd J) (i : Channel J) (t : Facing J) :=
  ∑ z : Bool,∑ y : Bool,sg z*sg y*(64*bladeMoment t a b i z y (fun _ S => sg S))

def basisCmd (j : J) : PanelCmd J :=
  ⟨0,EuclideanSpace.basisFun J ℝ j,by rw [OrthonormalBasis.norm_eq_one];norm_num⟩

theorem joint_is_scalar (a : Direction) (b : PanelCmd J) (i : Channel J) :
    ∃ v : Plane J,∀ t : Facing J,jointMeter a b i t=⟪t.v,v⟫_ℝ := by
  refine ⟨(3*a.x) • adjFan b.v (EuclideanSpace.basisFun (Channel J) ℝ i),fun t => ?_⟩
  rw [jointMeter,vector_mixed,real_inner_smul_right,adj_eval,EuclideanSpace.basisFun_inner]

theorem joint_coord (t : Facing J) (j : J) :
    jointMeter axis (basisCmd j) none t=3*t.v j := by
  rw [jointMeter,vector_mixed]
  change 3*1*⟪t.v,EuclideanSpace.basisFun J ℝ j⟫_ℝ=_
  rw [EuclideanSpace.inner_basisFun_real,mul_one]

theorem exact_coordinates {t u : Facing J} :
    (∀ j,jointMeter axis (basisCmd j) none t=jointMeter axis (basisCmd j) none u) ↔ t.v=u.v := by
  simp only [joint_coord]
  constructor
  · intro h
    exact PiLp.ext fun j => by linarith only [h j]
  intro h j
  rw [h]

theorem hemisphere_coordinates {t u : Facing (Option J)} (ht : 0≤t.v none) (hu : 0≤u.v none) :
    (∀ j : J,jointMeter axis (basisCmd (some j)) none t=
      jointMeter axis (basisCmd (some j)) none u) ↔ t.v=u.v := by
  simp only [joint_coord]
  constructor
  · intro h
    have he : restPlane t.v=restPlane u.v := by
      apply PiLp.ext
      intro j
      change t.v (some j)=u.v (some j)
      linarith only [h j]
    have ha := rest_sq t.v
    have hb := rest_sq u.v
    rw [he,t.norm] at ha
    rw [u.norm] at hb
    have hn : t.v none=u.v none := (sq_eq_sq₀ ht hu).mp (by linarith only [ha,hb])
    exact (lift_rest t.v).symm.trans (by rw [hn,he,lift_rest])
  intro h j
  rw [h]

theorem history_vector_equality {t u : Facing J} :
    (∃ T : VectorTest J,bladeCost t T=0 ∧ bladeCost u T=0) ↔ t.v=u.v := by
  constructor
  · rintro ⟨T,ht,hu⟩
    have he := (shared_optimum t u).1 T
    rw [ht,hu,max_self] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith only [he,norm_nonneg (t.v-u.v)]))
  intro h
  exact ⟨vectorCenterTest t.v,by simp [center_cost],by simp [center_cost,h]⟩

end JointMeter

section AdaptiveSphere

variable {J : Type} [Fintype J]
variable {d n : ℕ}

def antipode (u : Facing J) : Facing J := ⟨-u.v,by rw [norm_neg,u.norm]⟩

theorem opposite_gain (u : Facing J) (T : VectorTest J) :
    9≤max (bladeCost u T) (bladeCost (antipode u) T) := by
  have he := (shared_optimum u (antipode u)).1 T
  have hh : ‖u.v-(antipode u).v‖=2 := by
    rw [antipode,sub_neg_eq_add,←two_smul ℝ u.v,norm_smul,Real.norm_eq_abs,u.norm]
    norm_num
  rw [hh] at he
  linarith only [he]

theorem sphere_query_lower (S : Survey (Fin d) n) (hn : n<d) :
    ∃ t u : Facing (Fin d),audit t.v S=audit u.v S ∧
      ∀ T : VectorTest (Fin d),9≤max (bladeCost t T) (bladeCost u T) := by
  obtain ⟨t,ht⟩ := silent_direction (playbook 0 S) hn
  refine ⟨t,antipode t,?_,opposite_gain t⟩
  have ha := audit_equal 0 t.v S (fun i => by rw [ht,inner_zero_left])
  have hb := audit_equal 0 (antipode t).v S (fun i => by
    rw [antipode,inner_neg_left,ht,inner_zero_left,neg_zero])
  exact ha.trans hb.symm

def capPoint (u : Facing J) : Facing (Option J) :=
  ⟨liftPlane (3/5) ((4/5:ℝ) • u.v),by
    rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,lift_sq,norm_smul,Real.norm_eq_abs,u.norm]
    norm_num⟩

def poleCenter (J : Type) [Fintype J] := liftPlane (3/5) (0 : Plane J)

theorem pole_inner {u : Facing J} {v : Plane (Option J)}
    (h : ⟪u.v,restPlane v⟫_ℝ=0) : ⟪(capPoint u).v,v⟫_ℝ=⟪poleCenter J,v⟫_ℝ := by
  have he := congrArg (fun y => ⟪(capPoint u).v,y⟫_ℝ) (lift_rest v)
  have hf := congrArg (fun y => ⟪poleCenter J,y⟫_ℝ) (lift_rest v)
  rw [←he,←hf]
  simp only [capPoint,poleCenter,lift_inner,real_inner_smul_left,h,inner_zero_left,
    mul_zero,add_zero]

theorem cap_distance (u : Facing J) :
    ‖(capPoint u).v-(capPoint (antipode u)).v‖^2=64/25 := by
  rw [norm_sub_sq_real,Facing.norm,Facing.norm]
  simp only [capPoint,antipode,lift_inner,real_inner_smul_left,real_inner_smul_right,
    inner_neg_right,real_inner_self_eq_norm_sq,u.norm]
  norm_num

theorem cap_query_lower (S : Survey (Option (Fin d)) n) (hn : n<d) :
    ∃ t u : Facing (Option (Fin d)),t.v none=3/5 ∧ u.v none=3/5 ∧
      audit t.v S=audit u.v S ∧ ∀ T : VectorTest (Option (Fin d)),
        144/25≤max (bladeCost t T) (bladeCost u T) := by
  let x := poleCenter (Fin d)
  obtain ⟨u,hu⟩ := silent_direction (fun i => restPlane (playbook x S i)) hn
  have ha := audit_equal x (capPoint u).v S (fun i => pole_inner (hu i))
  have hb := audit_equal x (capPoint (antipode u)).v S (fun i =>
    pole_inner (u:=antipode u) (by rw [antipode,inner_neg_left,hu,neg_zero]))
  refine ⟨capPoint u,capPoint (antipode u),rfl,rfl,ha.trans hb.symm,fun T => ?_⟩
  have he := (shared_optimum (capPoint u) (capPoint (antipode u))).1 T
  rw [cap_distance] at he
  linarith only [he]

end AdaptiveSphere

end Feedback

#print axioms Feedback.audit_equal
#print axioms Feedback.silent_direction
#print axioms Feedback.joint_is_scalar
#print axioms Feedback.joint_coord
#print axioms Feedback.exact_coordinates
#print axioms Feedback.hemisphere_coordinates
#print axioms Feedback.history_vector_equality
#print axioms Feedback.opposite_gain
#print axioms Feedback.sphere_query_lower
#print axioms Feedback.pole_inner
#print axioms Feedback.cap_distance
#print axioms Feedback.cap_query_lower
