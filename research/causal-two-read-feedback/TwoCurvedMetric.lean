import TwoAngularCost

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ArcWarp

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

def warp (x : ℝ) := (2*x+x^2)/3

theorem warp_gap (x y : ℝ) : warp y-warp x=(y-x)*(2+x+y)/3 := by
  unfold warp
  ring

theorem warp_dial : dial warp := by
  refine ⟨?_,by unfold warp;fun_prop,by norm_num [warp],by norm_num [warp]⟩
  intro x hx y hy he
  rw [←sub_pos,warp_gap]
  exact div_pos (mul_pos (sub_pos.mpr he) (by linarith only [hx.1,hy.1])) (by norm_num)

theorem warp_uneven : distorted warp (1/4) (1/2) (1/5) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,fun x y hx he hy => Or.inr ?_⟩
  rw [warp_gap,warp_gap]
  have ha : 1/2≤x+y := by linarith only [hx,he]
  have hb : x+y≤1 := by linarith only [he,hy]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ha)]
  linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hb),he]

theorem warp_secant (hx : 0<x) (hu : x≤1/2) :
    2*(warp x-warp 0)<warp (2*x)-warp 0 ∧ warp (2*x)-warp 0<3*(warp x-warp 0) := by
  unfold warp
  constructor
  · linarith only [sq_pos_of_pos hx]
  linarith only [mul_pos hx (show 0<2-x by linarith only [hu])]

theorem warp_strict [Fintype M] (hb : Function.Surjective b) (hm : 2≤Fintype.card M)
    (h : bladeFits true (arcWorld warp b) M K L E) :
    arcValue (1/Fintype.card M)<E := by
  by_contra! ht
  have hp : 0<Fintype.card M := by omega
  have hv : (0:ℝ)<Fintype.card M := by exact_mod_cast hp
  obtain ⟨G,hg,hd,hc⟩ := arc_mesh warp_dial hb (one_step hp) (vector_budget_mono h ht)
  have he : warp 1-warp 0=1/Fintype.card M*Fintype.card M := by
    rw [div_mul_cancel₀ _ hv.ne',warp_dial.2.2.2,warp_dial.2.2.1,sub_zero]
  have hh := one_div_pos.mpr hv
  obtain ⟨x,hx,hu,hd,j,hj⟩ := first_price (hg:=hg) hd hc hm hh he
  have ha := warp_secant hx hu
  rw [hd,hj,mul_comm (2:ℝ) (1/_),mul_comm (3:ℝ) (1/_)] at ha
  have hl : 2<j := by exact_mod_cast (mul_lt_mul_iff_right₀ hh).mp ha.1
  have hr : j<3 := by exact_mod_cast (mul_lt_mul_iff_right₀ hh).mp ha.2
  omega

theorem warp_penalty [Fintype M] [Nonempty M] (hb : Function.Surjective b)
    (ht : bladeFits true (arcWorld warp b) M K L E) :
    arcValue ((251/240)/(Fintype.card M+2/5))≤E := by
  have hm : (1:ℝ)≤Fintype.card M := by exact_mod_cast (Fintype.card_pos (α:=M))
  apply arc_toll warp_dial hb ht
    ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [hm])⟩
  intro D G hg hu hd hc
  have hh := double_bill hu.1 hc (hd.2 rfl) warp_uneven warp_dial.1.monotoneOn hd.1
  norm_num [warp] at hh
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]

end ArcWarp

section ArcCharge

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

theorem arc_scale {v w c t : ℝ} (hv : unitPt v) (hw : 0<w) (hu : w≤1/20)
    (ht : 0≤t) (hy : c≤t^2) (hx : t*v≤99989/100000*w) :
    c*arcValue v≤arcValue w := by
  have ha := sin_gt_sub_cube (half_pos hw)
  have hb := pow_le_pow_left₀ hw.le hu 2
  have hd : t*sin (v/2)≤sin (w/2) := by
    linarith only [ha,hw,mul_le_mul_of_nonneg_right hb hw.le,hx,
      mul_le_mul_of_nonneg_left (sin_le (show 0≤v/2 by linarith only [hv.1])) ht]
  have he := pow_le_pow_left₀ (mul_nonneg ht (sin_half hv)) hd 2
  unfold arcValue
  linarith only [he,mul_le_mul_of_nonneg_right hy (sq_nonneg (sin (v/2)))]

theorem warp_five [Fintype M] (hb : Function.Surjective b) (hm : 25≤Fintype.card M)
    (ht : bladeFits true (arcWorld warp b) M K L E) :
    105/100*arcValue (1/Fintype.card M)≤E := by
  have hp : 0<Fintype.card M := by omega
  have hn := Fintype.card_pos_iff.mp hp
  have hv : (0:ℝ)<Fintype.card M := by exact_mod_cast hp
  have hh : (25:ℝ)≤Fintype.card M := by exact_mod_cast hm
  apply le_trans _ (warp_penalty hb ht)
  apply arc_scale (t:=1025/1000) (one_step hp) (by positivity) _
    (by norm_num) (by norm_num) <;> field_simp <;> linarith only [hh]

theorem warp_nine [Fintype M] (hb : Function.Surjective b) (hm : 300≤Fintype.card M)
    (ht : bladeFits true (arcWorld warp b) M K L E) :
    109/100*arcValue (1/Fintype.card M)≤E := by
  have hp : 0<Fintype.card M := by omega
  have hn := Fintype.card_pos_iff.mp hp
  have hv : (0:ℝ)<Fintype.card M := by exact_mod_cast hp
  have hh : (300:ℝ)≤Fintype.card M := by exact_mod_cast hm
  apply le_trans _ (warp_penalty hb ht)
  apply arc_scale (t:=10441/10000) (one_step hp) (by positivity) _
    (by norm_num) (by norm_num) <;> field_simp <;> linarith only [hh]

end ArcCharge

section ArcFuture

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

def staySmall (f : ℝ → ℝ) :=
  ∀ (x y : Action) (i : Bool),|f (step x.val i)-f (step y.val i)|≤(3/4)*|f x.val-f y.val|

theorem id_small : staySmall id := by
  intro x y i
  simp only [step,id_eq]
  rw [show (x.val+(if i then (1:ℝ) else 0))/2-(y.val+(if i then (1:ℝ) else 0))/2=(x.val-y.val)/2 by ring,abs_div,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  linarith only [abs_nonneg (x.val-y.val)]

theorem warp_one (x y : Action) (i : Bool) (h : y.val≤x.val) :
    |warp (step x.val i)-warp (step y.val i)|≤3/4*|warp x.val-warp y.val| := by
  have hm : step y.val i≤step x.val i := by unfold step;linarith only [h]
  have hh := warp_dial.1.monotoneOn
  rw [abs_of_nonneg (sub_nonneg.mpr (hh (step_in y.property i) (step_in x.property i) hm)),
    abs_of_nonneg (sub_nonneg.mpr (hh y.property x.property h)),warp_gap,warp_gap]
  have hv : (if i then (1:ℝ) else 0)≤1 := by split <;> norm_num
  have hu := mul_nonneg (sub_nonneg.mpr h) (show 0≤1+x.val+y.val-(if i then (1:ℝ) else 0)
    by linarith only [x.property.1,y.property.1,hv])
  unfold step
  linarith only [hu]

theorem warp_small : staySmall warp := by
  intro x y i
  rcases le_total y.val x.val with h|h
  · exact warp_one x y i h
  rw [abs_sub_comm,abs_sub_comm (warp x.val)]
  exact warp_one y x i h

def dialAfter (b : I → Bool) (x : Action) : List I → Action
  | [] => x
  | i::w => pushDigit (dialAfter b x w) (b i)

theorem dial_after (b : I → Bool) (w : List I) :
    dialAfter b zeroCoordinate w=axisAt b w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [dialAfter,ih,axisAt]

theorem dial_stays (h : staySmall f) (b : I → Bool) (x y : Action) (w : List I) :
    |f (dialAfter b x w).val-f (dialAfter b y w).val|≤ |f x.val-f y.val| := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    refine le_trans (h _ _ (b i)) ?_
    linarith only [ih,abs_nonneg (f x.val-f y.val)]

def dialNow (f : ℝ → ℝ) (x y : Action) :=
  ‖(shortPoint (f x.val)).v-(shortPoint (f y.val)).v‖

def dialFuture (f : ℝ → ℝ) (b : I → Bool) (x y : Action) :=
  sSup (Set.range fun w => dialNow f (dialAfter b x w) (dialAfter b y w))

theorem dial_isometry (hf : dial f) (hh : staySmall f) (b : I → Bool) (x y : Action) :
    dialFuture f b x y=dialNow f x y := by
  have hu : IsGreatest
      (Set.range fun w => dialNow f (dialAfter b x w) (dialAfter b y w)) (dialNow f x y) := by
    refine ⟨⟨[],rfl⟩,?_⟩
    rintro _ ⟨w,rfl⟩
    have hv := (arc_le_iff
      (unit_delta (dial_unit hf (dialAfter b x w).property) (dial_unit hf (dialAfter b y w).property))
      (unit_delta (dial_unit hf x.property) (dial_unit hf y.property))).mpr (dial_stays hh b x y w)
    unfold arcValue at hv
    unfold dialNow
    rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),angle_distance,angle_distance]
    linarith only [hv]
  exact hu.csSup_eq

end ArcFuture

section ArcRigid

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

def efficientDial (f : ℝ → ℝ) (b : I → Bool) :=
  ∀ η : ℝ,0<η → ∀ n : ℕ,∃ m : ℕ,n<m ∧ ∃ D : ℝ,unitPt D ∧ D*m≤1+η ∧
    ∃ K L : Type,bladeFits true (arcWorld f b) (Fin m) K L (arcValue D)

theorem efficient_axis (hf : dial f) (hb : Function.Surjective b) (he : efficientDial f b)
    {a c R : ℝ} (hr : distorted f a c R) : False := by
  have hu : 0<R := hr.2.2.2.2.1
  have hx : 0<f c-f a := sub_pos.mpr (hf.1
    ⟨hr.1.le,by linarith only [hr.2.1,hr.2.2.2.1]⟩
    ⟨hr.1.le.trans hr.2.1.le,by linarith only [hr.2.2.2.1]⟩ hr.2.1)
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(1+R*(f c-f a)/2)/(f c-f a))
  obtain ⟨m,hm,D,ht,hs,K,L,hk⟩ := he (R*(f c-f a)/4) (by positivity) n
  obtain ⟨G,hg,hd,hc⟩ := arc_mesh hf hb ht hk
  have hq := double_bill ht.1 hc (hd.2 rfl) hr hf.1.monotoneOn hd.1
  rw [hf.2.2.1,hf.2.2.2,sub_zero,Fintype.card_fin] at hq
  have ht' : (n:ℝ)<m := by exact_mod_cast hm
  have hp : (0:ℝ)<m := (Nat.cast_nonneg _).trans_lt ht'
  have hh := (div_le_iff₀' hx).mp (hn.trans ht').le
  have hv := (div_le_iff₀ hp).mp (width_extra hu hp hh hq)
  linarith only [hv,hs,mul_pos hu hx]

theorem equal_dials (hs : ∀ x,unitPt x → f x=p x) :
    arcWorld f b=arcWorld p b := by
  funext w
  change shortPoint (f (axisAt b w).val)=shortPoint (p (axisAt b w).val)
  rw [hs _ (axisAt b w).property]

theorem cheap_identity (b : I → Bool) : efficientDial id b := by
  intro η he n
  let m := n+1
  have hm : 0<m := by omega
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  refine ⟨m,by omega,1/m,one_step hm,?_,Fin (2*m),Fin 4,?_⟩
  · rw [div_mul_cancel₀ _ hp.ne']
    linarith only [he]
  have ht := arc_identity (M:=Fin m) (K:=Fin (2*m)) (L:=Fin 4) b (by simp) (by simp)
  rw [Fintype.card_fin] at ht
  exact ht

theorem rigid_arc (hf : dial f) (hb : Function.Surjective b) (hs : smoothScale f p) :
    efficientDial f b ↔ ∀ x,unitPt x → f x=x := by
  constructor
  · intro he x hx
    have hh : ∀ x,unitPt x → p x=p 0 := by
      apply closed_flat hs
      intro y hy
      by_contra hn
      obtain ⟨a,c,R,hr⟩ := curve_has_distortion hs hy hn
      exact efficient_axis hf hb he hr
    have hu := affine_direction hs hh atOne
    rw [hf.2.2.1,hf.2.2.2,sub_zero,mul_one] at hu
    have hv := affine_direction hs hh hx
    rwa [hf.2.2.1,sub_zero,←hu,one_mul] at hv
  intro h
  unfold efficientDial
  rw [equal_dials (p:=id) h]
  exact cheap_identity b

end ArcRigid

section ArcTwo

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

theorem small_grid (hg : CutsIn G) (h : routeDomain true G 2)
    (hx : x∈G) : x=1/2 := by
  have he := hg _ hx
  have hh := h.2 rfl x hx
  have ht : twice x=0 ∨ twice x=x :=
    hh.imp_right (fun hu => Finset.card_le_one_iff.mp (by have := h.1;omega : G.card≤1) hu hx)
  unfold twice at ht
  split at ht <;> rcases ht with ht|ht <;> linarith only [ht,he.1,he.2]

theorem right_half {hg : CutsIn G} (h : routeDomain true G 2) (hf : dial f)
    (hc : metricMesh f hg D) : 1-f (1/2)≤D := by
  by_cases hh : G.Nonempty
  · obtain ⟨x,hx⟩ := hh
    let j : Cell G := ⟨x,Finset.mem_insert_of_mem hx⟩
    have hu := boundary_mem hg j
    have he : boundary hg j=1 := by
      rcases Finset.mem_insert.mp hu.1 with he|he
      · exact he
      exact (hu.2.ne ((small_grid hg h hx).trans (small_grid hg h he).symm)).elim
    have hv := hc j
    rw [he,hf.2.2.2,show j.val=1/2 from small_grid hg h hx] at hv
    exact hv
  let j : Cell G := ⟨0,Finset.mem_insert_self _ _⟩
  have hu := (Finset.mem_insert.mp (boundary_mem hg j).1).resolve_right
    (fun h => hh ⟨_,h⟩)
  have hv := hc j
  rw [hu,hf.2.2.2,show j.val=0 from rfl,hf.2.2.1] at hv
  linarith only [hv,(dial_unit hf (x:=1/2) ⟨by norm_num,by norm_num⟩).1]

theorem warp_two_floor (hb : Function.Surjective b)
    (h : bladeFits true (arcWorld warp b) (Fin 2) K L E) : arcValue (7/12)≤E := by
  apply arc_toll warp_dial hb h ⟨by norm_num,by norm_num⟩
  intro D G hg _ hd hc
  rw [Fintype.card_fin] at hd
  have hh := right_half hd warp_dial hc
  norm_num [warp] at hh
  exact hh

theorem half_grid_in : CutsIn {(1/2:ℝ)} := by
  intro x hx
  rw [Finset.mem_singleton] at hx
  rw [hx]
  exact ⟨by norm_num,by norm_num⟩

theorem half_grid_moves : routeDomain true {(1/2:ℝ)} 2 := by
  refine ⟨by simp,fun _ x hx => Or.inl ?_⟩
  rw [Finset.mem_singleton] at hx
  norm_num [hx,twice]

theorem half_grid_mesh : metricMesh warp half_grid_in (7/12) := by
  intro j
  have he := boundary_mem half_grid_in j
  have hu : boundary half_grid_in j=1 ∨ boundary half_grid_in j=1/2 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using he.1
  have hh : j.val=0 ∨ j.val=1/2 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using j.property
  rcases hu with h|h <;> rcases hh with e|e <;> norm_num [warp,h,e]
  have hv := boundary_gap half_grid_in j (1/2) (Finset.mem_singleton_self _)
  rw [e,h] at hv
  exact (hv (by norm_num) (by norm_num)).elim

theorem warp_two_iff [Fintype K] [Fintype L] (hb : Function.Surjective b)
    (hk : 4≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits true (arcWorld warp b) (Fin 2) K L E ↔ arcValue (7/12)≤E := by
  refine ⟨warp_two_floor hb,fun h => vector_budget_mono ?_ h⟩
  apply (dial_exact ⟨by norm_num,by norm_num⟩ warp_dial _ hl).mpr
  · exact arc_span warp_dial (by rw [Fintype.card_fin];exact half_grid_moves) half_grid_mesh b
  rw [Fintype.card_fin]
  exact hk

end ArcTwo

end Feedback

#print axioms Feedback.warp_gap
#print axioms Feedback.warp_dial
#print axioms Feedback.warp_uneven
#print axioms Feedback.warp_secant
#print axioms Feedback.warp_strict
#print axioms Feedback.warp_penalty
#print axioms Feedback.arc_scale
#print axioms Feedback.warp_five
#print axioms Feedback.warp_nine
#print axioms Feedback.id_small
#print axioms Feedback.warp_one
#print axioms Feedback.warp_small
#print axioms Feedback.dial_after
#print axioms Feedback.dial_stays
#print axioms Feedback.dial_isometry
#print axioms Feedback.efficient_axis
#print axioms Feedback.equal_dials
#print axioms Feedback.cheap_identity
#print axioms Feedback.rigid_arc
#print axioms Feedback.small_grid
#print axioms Feedback.right_half
#print axioms Feedback.warp_two_floor
#print axioms Feedback.half_grid_in
#print axioms Feedback.half_grid_moves
#print axioms Feedback.half_grid_mesh
#print axioms Feedback.warp_two_iff
