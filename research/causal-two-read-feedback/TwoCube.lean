import TwoHistoryNet

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Cube

def across (p : Action) := √(1-p.val^2/4)

theorem action_range (x : Action) : 0≤x.val ∧ x.val≤1 := x.property

theorem across_square (p : Action) : across p^2=1-p.val^2/4 := by
  apply Real.sq_sqrt
  nlinarith only [action_range p]

theorem across_half (p : Action) : 1/2≤across p := by
  rw [←sq_le_sq₀ (by norm_num) (show 0≤across p from Real.sqrt_nonneg _),across_square]
  nlinarith only [action_range p]

def slope (p : Action) : Direction :=
  ⟨across p,p.val/2,by rw [across_square];ring⟩

def horizontalAt (u : Action) := 4+u.val
def heightAt (w : Action) (e : Bool) := sg e*(2+w.val)

def cubeFrame (p u w : Action) (e : Bool) : Frame where
  v := slope p
  g := !₂[0,horizontalAt u,0]
  d := !₂[8,0,heightAt w e]
  h := !₂[0,sg e,0]
  muted := rfl
  perp := by
    rw [inner_three]
    change (8:ℝ)*0+0*sg e+heightAt w e*0=0
    ring

variable (p u w : Action) (e : Bool)

theorem horizontal_control : 4≤horizontalAt u ∧ horizontalAt u≤5 := by
  unfold horizontalAt
  constructor <;> linarith only [action_range u]

theorem height_abs : |heightAt w e|=2+w.val := by
  rw [heightAt,abs_mul,sg_abs,one_mul,abs_of_pos (by linarith only [action_range w])]

theorem height_sq : heightAt w e^2=(2+w.val)^2 := by
  rw [←sq_abs,height_abs]

theorem height_control : 2≤|heightAt w e| ∧ |heightAt w e|≤3 := by
  rw [height_abs]
  constructor <;> linarith only [action_range w]

theorem cube_mild : mild (cubeFrame p u w e) := by
  change |(8:ℝ)|≤8 ∧ |(0:ℝ)|≤2 ∧
    |horizontalAt u|+|0|+2*(|0|+|heightAt w e|+|sg e|+|0|)≤24
  rw [sg_abs,abs_of_pos (by linarith only [horizontal_control u] : 0<horizontalAt u)]
  norm_num
  linarith only [horizontal_control u,height_control w e]

theorem cube_spectrum :
    ‖(cubeFrame p u w e).g‖^2=horizontalAt u^2 ∧
    ‖(cubeFrame p u w e).d‖^2=64+(2+w.val)^2 ∧
    ‖(cubeFrame p u w e).h‖^2=1 := by
  simp only [norm_three]
  change (0:ℝ)^2+horizontalAt u^2+0^2=_ ∧
    (8:ℝ)^2+0^2+heightAt w e^2=_ ∧ (0:ℝ)^2+sg e^2+0^2=_
  norm_num [height_sq,sg_sq]

theorem cube_gap : dominates (cubeFrame p u w e) (1/8) := by
  unfold dominates
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,(cube_spectrum p u w e).2.1,
    (cube_spectrum p u w e).2.2]
  linarith only [sq_nonneg (2+w.val)]

theorem cube_value : frameValue (cubeFrame p u w e)=
    1-(horizontalAt u^2+64+(2+w.val)^2)/2048 := by
  rw [frameValue,(cube_spectrum p u w e).1,(cube_spectrum p u w e).2.1,add_assoc]

end Cube

section CubeMetric

variable (p q u v w t : Action) (e f : Bool)

theorem across_diff : (across p-across q)^2≤(p.val-q.val)^2/4 := by
  have he : (across p-across q)*(across p+across q)=
      (q.val-p.val)*(q.val+p.val)/4 := by
    linarith only [across_square p,across_square q]
  have hf : (across p+across q)^2≥1 := by
    nlinarith only [across_half p,across_half q]
  have hi : (q.val+p.val)^2≤4 := by
    nlinarith only [action_range p,action_range q]
  have hs := congrArg (fun z : ℝ => z^2) he
  rw [mul_pow,div_pow,mul_pow] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hf (sq_nonneg (across p-across q)),
    mul_le_mul_of_nonneg_left hi (sq_nonneg (q.val-p.val))]

theorem cube_metric : dist (front (cubeFrame p u w e)) (front (cubeFrame q v t f))^2=
    (u.val-v.val)^2+(heightAt w e-heightAt t f)^2+
    (64+heightAt w e*heightAt t f)*((across p-across q)^2+(p.val-q.val)^2/4) := by
  unfold front
  rw [tensor_sq,norm_sub_sq_real,norm_three,norm_three,norm_three,norm_three,
    inner_three,inner_three]
  change (0^2+horizontalAt u^2+0^2-2*(0*0+horizontalAt u*horizontalAt v+0*0)+
    (0^2+horizontalAt v^2+0^2))+(8^2+0^2+heightAt w e^2)+(8^2+0^2+heightAt t f^2)-
    2*(across p*across q+p.val/2*(q.val/2))*(8*8+0*0+heightAt w e*heightAt t f)=_
  unfold horizontalAt
  have he (a : Action) := congrArg
    (fun z : ℝ => (64+heightAt w e*heightAt t f)*z) (across_square a)
  linarith only [he p,he q]

theorem height_product : 55≤64+heightAt w e*heightAt t f ∧
    64+heightAt w e*heightAt t f≤73 := by
  have he : |heightAt w e*heightAt t f|≤9 := by
    rw [abs_mul]
    exact (mul_le_mul (height_control w e).2 (height_control t f).2 (abs_nonneg _)
      (by norm_num)).trans_eq (by norm_num)
  constructor <;> linarith only [abs_le.mp he]

theorem cube_lower :
    (u.val-v.val)^2+(heightAt w e-heightAt t f)^2+13*(p.val-q.val)^2≤
      dist (front (cubeFrame p u w e)) (front (cubeFrame q v t f))^2 := by
  rw [cube_metric]
  have hh := (height_product w t e f).1
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (p.val-q.val)),
    mul_nonneg (by linarith only [hh] : 0≤64+heightAt w e*heightAt t f)
      (sq_nonneg (across p-across q)),sq_nonneg (p.val-q.val)]

theorem cube_upper :
    dist (front (cubeFrame p u w e)) (front (cubeFrame q v t e))^2≤
      (u.val-v.val)^2+(w.val-t.val)^2+40*(p.val-q.val)^2 := by
  rw [cube_metric]
  have he : (heightAt w e-heightAt t e)^2=(w.val-t.val)^2 := by
    rw [heightAt,heightAt,←mul_sub,mul_pow,sg_sq]
    ring
  rw [he]
  have hh := (height_product w t e e).2
  have hl : 0≤(across p-across q)^2+(p.val-q.val)^2/4 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hh hl,across_diff p q,sq_nonneg (p.val-q.val)]

end CubeMetric

section StaticFee

def staticPlan (a b : Direction) (f : Bool → Bool → Report) : Test := ⟨a,fun _ => b,f⟩
def staticBest (W : Frame) (a b : Direction) (z y : Bool) : Report :=
  (sg z*column W a 0,sg y*beam (returnAt W a z) b)
def staticFee (W : Frame) (a b : Direction) := ‖W.g‖^2+‖W.d‖^2-
  column W a 0^2-beam W.g b^2-beam (column W a) b^2

theorem static_square (W : Frame) (a b : Direction) (z y : Bool) (p : Report) :
    expectationFee W a z b y p=‖W.g‖^2+‖W.d‖^2-column W a 0^2-beam (returnAt W a z) b^2+
      dist (asAnswer p) (asAnswer (staticBest W a b z y))^2 := by
  rw [dist_two]
  change _=‖W.g‖^2+‖W.d‖^2-column W a 0^2-beam (returnAt W a z) b^2+
    ((p.1-sg z*column W a 0)^2+(p.2-sg y*beam (returnAt W a z) b)^2)
  unfold expectationFee
  rw [sub_sq p.1,sub_sq p.2,mul_pow (sg z),mul_pow (sg y),sg_sq,sg_sq]
  ring

theorem static_debit (W : Frame) (a b : Direction) (f : Bool → Bool → Report) :
    frameGap W (staticPlan a b f)=staticFee W a b+
      fair (fun z => fair (fun y => dist (asAnswer (f z y)) (asAnswer (staticBest W a b z y))^2)) := by
  have hh (z : Bool) := expected_charge W (staticPlan a b f) z
  simp only [fair,staticPlan,static_square,returnAt,beam_add,beam_scale] at hh
  have h₀ := hh false
  have h₁ := hh true
  simp only [frameGap,staticFee,staticPlan,fair,show sg false= -1 by rfl,show sg true=1 by rfl]
    at h₀ h₁ ⊢
  linarith only [h₀,h₁]

theorem static_ideal (W : Frame) (a b : Direction) :
    frameGap W (staticPlan a b (staticBest W a b))=staticFee W a b := by
  rw [static_debit]
  simp [fair]

theorem static_le (W : Frame) (a b : Direction) (f : Bool → Bool → Report) :
    staticFee W a b≤frameGap W (staticPlan a b f) := by
  rw [static_debit]
  exact le_add_of_nonneg_right (le_fair fun _ => le_fair fun _ => sq_nonneg _)

theorem cube_static (p u w : Action) (e : Bool) (a b : Direction) :
    staticFee (cubeFrame p u w e) a b=horizontalAt u^2+64+(2+w.val)^2-
      (8*cosAt (slope p) a)^2-(horizontalAt u*b.x)^2-
      (cosAt (slope p) a*(2+w.val)*b.y+sinAt (slope p) a*b.x)^2 := by
  rw [staticFee,(cube_spectrum p u w e).1,(cube_spectrum p u w e).2.1,column,beam_add,
    beam_scale,beam_scale,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,
    smul_eq_mul]
  change horizontalAt u^2+(64+(2+w.val)^2)-(cosAt (slope p) a*8+sinAt (slope p) a*0)^2-
    (horizontalAt u*b.x+0*b.y)^2-
    (cosAt (slope p) a*(0*b.x+heightAt w e*b.y)+sinAt (slope p) a*(sg e*b.x+0*b.y))^2=_
  unfold heightAt
  have hh := congrArg
    (fun z : ℝ => (cosAt (slope p) a*(2+w.val)*b.y+sinAt (slope p) a*b.x)^2*z) (sg_sq e)
  linarith only [hh]

end StaticFee

section NoStatic

variable (p u w : Action) (e f : Bool) (a b : Direction)

theorem cube_static_match : staticFee (cubeFrame p u w e) a b=
    staticFee (cubeFrame p u w f) a b := by rw [cube_static,cube_static]

theorem gain_limit (v : Direction) :
    (cosAt v a*(2+w.val)*b.y+sinAt v a*b.x)^2≤
      horizontalAt u^2*b.y^2+64*sinAt v a^2 := by
  have hc := frame_unit v a
  have hx : (cosAt v a*(2+w.val)*b.y)^2≤9*b.y^2 := by
    have ht : (2+w.val)^2≤9 := by nlinarith only [action_range w]
    have he : cosAt v a^2≤1 := by linarith only [hc,sq_nonneg (sinAt v a)]
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (sq_nonneg _) he).trans ht)
      (sq_nonneg _)
  have hy : (sinAt v a*b.x)^2≤sinAt v a^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [b.norm,sq_nonneg b.y])
  have hh : 16≤horizontalAt u^2 := by nlinarith only [(horizontal_control u).1]
  linarith only [hx,hy,sq_nonneg (cosAt v a*(2+w.val)*b.y-2*sinAt v a*b.x),
    mul_le_mul_of_nonneg_right hh (sq_nonneg b.y),sq_nonneg b.y,sq_nonneg (sinAt v a)]

theorem cube_feedback_advantage (t : Bool → Bool → Report) :
    (2+w.val)^2≤frameGap (cubeFrame p u w e) (staticPlan a b t) := by
  refine le_trans ?_ (static_le _ _ _ _)
  rw [cube_static]
  have hh := congrArg (fun z : ℝ => horizontalAt u^2*z) b.norm
  linarith only [hh,frame_unit (slope p) a,gain_limit u w a b (slope p)]

theorem cube_static_attained :
    frameGap (cubeFrame p u w e)
      (staticPlan (slope p) axis (staticBest (cubeFrame p u w e) (slope p) axis))=
      (2+w.val)^2 := by
  rw [static_ideal,cube_static,frame_cos,frame_sin]
  norm_num [axis]
  ring

theorem cube_marginals :
    column (cubeFrame p u w e) a 0=8*cosAt (slope p) a ∧
    beam (cubeFrame p u w e).g b=horizontalAt u*b.x ∧
    beam (column (cubeFrame p u w e) a) b=
      sg e*(cosAt (slope p) a*(2+w.val)*b.y+sinAt (slope p) a*b.x) := by
  rw [column,beam_add,beam_scale,beam_scale,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,
    smul_eq_mul,smul_eq_mul]
  change cosAt (slope p) a*8+sinAt (slope p) a*0=_ ∧ horizontalAt u*b.x+0*b.y=_ ∧
    cosAt (slope p) a*(0*b.x+heightAt w e*b.y)+sinAt (slope p) a*(sg e*b.x+0*b.y)=_
  unfold heightAt
  constructor
  · ring
  constructor <;> ring

end NoStatic

section Delay

structure Pulse (r : ℕ) where
  bit : Fin (r+1) → Bool
  up : Bool
  down : Bool
  mode : Bool

structure Delay (r : ℕ) where
  p : Fin (r+1) → Action
  u : Action
  w : Action
  e : Bool

variable {r : ℕ}

def zeroCoordinate : Action := ⟨0,le_rfl,zero_le_one⟩
def blankDelay (r : ℕ) : Delay r :=
  ⟨fun _ => zeroCoordinate,zeroCoordinate,zeroCoordinate,true⟩

def pushDigit (x : Action) (a : Bool) : Action := ⟨step x.val a,step_in x.property a⟩

def advanceDelay (s : Bool) (x : Delay r) (a : Pulse r) : Delay r :=
  ⟨fun i => pushDigit (x.p (i+1)) (a.bit i),
    pushDigit x.u a.up,pushDigit x.w a.down,method s a.mode⟩

def delayAt (s : Bool) : List (Pulse r) → Delay r
  | [] => blankDelay r
  | a::w => advanceDelay s (delayAt s w) a

def exposed (x : Delay r) := cubeFrame (x.p 0) x.u x.w x.e

def wheel (r : ℕ) (s : Bool) (w : List (Pulse r)) := exposed (delayAt s w)

def silent (r : ℕ) : Pulse r := ⟨fun _ => false,false,false,true⟩

theorem delay_valid (s : Bool) (w : List (Pulse r)) : enabled s (delayAt s w).e := by
  cases w with
  | nil => exact Or.inr rfl
  | cons a w => exact method_valid s a.mode

theorem wheel_model (s : Bool) (w : List (Pulse r)) :
    mild (wheel r s w) ∧ dominates (wheel r s w) (1/8) :=
  ⟨cube_mild _ _ _ _,cube_gap _ _ _ _⟩

theorem next_action (x : Action) : ∃ (b : Bool) (u : Action),pushDigit u b=x := by
  obtain ⟨b,u,hu,he⟩ := step_onto x.property
  exact ⟨b,⟨u,hu⟩,Subtype.ext he⟩

theorem delay_onto {s : Bool} {x : Delay r} (he : enabled s x.e) :
    ∃ (y : Delay r) (a : Pulse r),y.e=true ∧ advanceDelay s y a=x := by
  obtain ⟨b,u,hu⟩ := next_action x.u
  obtain ⟨c,w,hw⟩ := next_action x.w
  choose d p hp using fun i => next_action (x.p i)
  let y : Delay r := ⟨fun i => p ((finRotate (r+1)).symm i),u,w,true⟩
  let a : Pulse r := ⟨d,b,c,x.e⟩
  refine ⟨y,a,rfl,?_⟩
  have hh : (fun i => pushDigit (y.p (i+1)) (a.bit i))=x.p := by
    funext i
    change pushDigit (p ((finRotate (r+1)).symm (i+1))) (d i)=x.p i
    rw [←finRotate_apply,(finRotate _).symm_apply_apply,hp]
  unfold advanceDelay
  rw [hh]
  change Delay.mk x.p (pushDigit u b) (pushDigit w c) (method s x.e)=x
  rw [hu,hw,valid_method he]

end Delay

section DelaySteps

variable {r : ℕ} {s : Bool}

def nearDelay (x y : Delay r) (δ : ℝ) :=
  x.e=y.e ∧ |x.u.val-y.u.val|≤δ ∧ |x.w.val-y.w.val|≤δ ∧
    ∀ i,|(x.p i).val-(y.p i).val|≤δ

theorem delay_pixel {x : Delay r} (he : enabled s x.e) (n : ℕ) :
    ∃ w,nearDelay x (delayAt s w) (pix n) := by
  induction n generalizing x with
  | zero =>
    let w : List (Pulse r) := [⟨fun _ => false,false,false,x.e⟩]
    have hh (p q : Action) : |p.val-q.val|≤pix 0 := by
      rw [show pix 0=1 by norm_num [pix],abs_le]
      constructor <;> linarith only [action_range p,action_range q]
    exact ⟨w,(valid_method he).symm,hh _ _,hh _ _,fun _ => hh _ _⟩
  | succ n ih =>
    obtain ⟨y,a,hy,rfl⟩ := delay_onto he
    obtain ⟨w,_,hu,hw,hp⟩ := ih (Or.inr hy)
    rw [show pix (n+1)=pix n/2 by unfold pix;rw [pow_succ];ring]
    refine ⟨a::w,rfl,?_,?_,fun i => ?_⟩
    · rw [delayAt]
      exact (step_shrink _ _ _).trans_le (div_le_div_of_nonneg_right hu (by norm_num))
    · rw [delayAt]
      exact (step_shrink _ _ _).trans_le (div_le_div_of_nonneg_right hw (by norm_num))
    rw [delayAt]
    exact (step_shrink _ _ _).trans_le (div_le_div_of_nonneg_right (hp (i+1)) (by norm_num))

open scoped Fin.NatCast in
theorem delayed_p (s : Bool) (x y t : List (Pulse r)) (i : Fin (r+1)) :
    |((delayAt s (t++x)).p i).val-((delayAt s (t++y)).p i).val|=
      |((delayAt s x).p (i+(t.length:Fin (r+1)))).val-((delayAt s y).p (i+(t.length:Fin (r+1)))).val| *pix t.length := by
  induction t generalizing i with
  | nil => simp [pix]
  | cons a t ih =>
    have he : i+(↑(t.length+1) : Fin (r+1))=i+1+(t.length:Fin (r+1)) := by
      rw [Nat.cast_succ,add_comm (t.length:Fin (r+1)),add_assoc]
    simp only [List.length_cons,he,List.cons_append,delayAt,advanceDelay,pushDigit,
      step_shrink,ih,show pix (t.length+1)=pix t.length/2 by unfold pix;rw [pow_succ];ring]
    ring

theorem delayed_u (s : Bool) (x y t : List (Pulse r)) :
    |(delayAt s (t++x)).u.val-(delayAt s (t++y)).u.val|=
      |(delayAt s x).u.val-(delayAt s y).u.val| *pix t.length := by
  induction t with
  | nil => simp [pix]
  | cons a t ih =>
    simp only [List.length_cons,List.cons_append,delayAt,advanceDelay,pushDigit,
      step_shrink,ih,show pix (t.length+1)=pix t.length/2 by unfold pix;rw [pow_succ];ring]
    ring

theorem delayed_w (s : Bool) (x y t : List (Pulse r)) :
    |(delayAt s (t++x)).w.val-(delayAt s (t++y)).w.val|=
      |(delayAt s x).w.val-(delayAt s y).w.val| *pix t.length := by
  induction t with
  | nil => simp [pix]
  | cons a t ih =>
    simp only [List.length_cons,List.cons_append,delayAt,advanceDelay,pushDigit,
      step_shrink,ih,show pix (t.length+1)=pix t.length/2 by unfold pix;rw [pow_succ];ring]
    ring

theorem delayed_e (s : Bool) (x y : List (Pulse r)) {t : List (Pulse r)} (ht : t≠[]) :
    (delayAt s (t++x)).e=(delayAt s (t++y)).e := by
  cases t
  · exact (ht rfl).elim
  rfl

end DelaySteps

section DelayShort

variable {r : ℕ}

theorem height_lower (w t : Action) (e f : Bool) :
    (w.val-t.val)^2≤(heightAt w e-heightAt t f)^2 := by
  have he := abs_abs_sub_abs_le (heightAt w e) (heightAt t f)
  rw [height_abs,height_abs,add_sub_add_left_eq_sub] at he
  exact sq_le_sq.mpr he

theorem exposed_lower (x y : Delay r) :
    (x.u.val-y.u.val)^2+(x.w.val-y.w.val)^2+
      13*((x.p 0).val-(y.p 0).val)^2≤dist (front (exposed x)) (front (exposed y))^2 :=
  (add_le_add_left (add_le_add_right (height_lower x.w y.w x.e y.e) _) _).trans
    (cube_lower _ _ _ _ _ _ _ _)

theorem exposed_upper (x y : Delay r) (he : x.e=y.e) :
    dist (front (exposed x)) (front (exposed y))^2≤
      (x.u.val-y.u.val)^2+(x.w.val-y.w.val)^2+
        40*((x.p 0).val-(y.p 0).val)^2 := by
  unfold exposed
  rw [he]
  exact cube_upper _ _ _ _ _ _ _

open scoped Fin.NatCast in
theorem cycle_shrink (s : Bool) (x y t : List (Pulse r))
    (ht : t.length=2*r+1+1) :
    dist (front (wheel r s (t++x))) (front (wheel r s (t++y)))≤
      2*pix t.length*dist (front (wheel r s x)) (front (wheel r s y)) := by
  have h₀ : t≠[] := by intro he;rw [he,List.length_nil] at ht;omega
  have hz : (t.length : Fin (r+1))=0 := by
    apply Fin.ext
    rw [Fin.val_natCast,Fin.val_zero]
    exact Nat.mod_eq_zero_of_dvd ⟨2,by omega⟩
  have hp := delayed_p s x y t 0
  rw [hz,add_zero] at hp
  have hu := delayed_u s x y t
  have hw := delayed_w s x y t
  have hs := exposed_upper _ _ (delayed_e s x y h₀)
  rw [←sq_abs ((delayAt s (t++x)).u.val-_),
    ←sq_abs ((delayAt s (t++x)).w.val-_),
    ←sq_abs (((delayAt s (t++x)).p 0).val-_),
    hu,hw,hp,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs] at hs
  have hv := pix_pos t.length
  rw [←sq_le_sq₀ dist_nonneg (by positivity)]
  unfold wheel
  have hd := mul_le_mul_of_nonneg_right
    (exposed_lower (delayAt s x) (delayAt s y)) (sq_nonneg (pix t.length))
  linarith only [hd,hs,sq_nonneg (((delayAt s x).u.val-(delayAt s y).u.val)*pix t.length),
    sq_nonneg (((delayAt s x).w.val-(delayAt s y).w.val)*pix t.length),
    sq_nonneg ((((delayAt s x).p 0).val-((delayAt s y).p 0).val)*pix t.length)]

theorem cycle_weight {n : ℕ} (hn : 2≤n) : 2*pix n≤(3/4:ℝ)^n := by
  rw [pix,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),←mul_pow]
  exact (show (2:ℝ)≤(3/4*2)^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hn)

theorem wheel_short (r : ℕ) (s : Bool) : shortRule (wheel r s) (2*r+1) (3/4) := by
  intro x y δ hδ h t ht
  have hd : dist (front (wheel r s x)) (front (wheel r s y))≤δ :=
    h [] (Nat.zero_le _)
  refine (cycle_shrink s x y t ht).trans (mul_le_mul ?_ hd dist_nonneg (by positivity))
  rw [←ht]
  exact cycle_weight (by omega)

end DelayShort

end Feedback

#print axioms Feedback.action_range
#print axioms Feedback.across_square
#print axioms Feedback.across_half
#print axioms Feedback.horizontal_control
#print axioms Feedback.height_abs
#print axioms Feedback.height_sq
#print axioms Feedback.height_control
#print axioms Feedback.cube_mild
#print axioms Feedback.cube_spectrum
#print axioms Feedback.cube_gap
#print axioms Feedback.cube_value
#print axioms Feedback.across_diff
#print axioms Feedback.cube_metric
#print axioms Feedback.height_product
#print axioms Feedback.cube_lower
#print axioms Feedback.cube_upper
#print axioms Feedback.static_square
#print axioms Feedback.static_debit
#print axioms Feedback.static_ideal
#print axioms Feedback.static_le
#print axioms Feedback.cube_static
#print axioms Feedback.cube_static_match
#print axioms Feedback.gain_limit
#print axioms Feedback.cube_feedback_advantage
#print axioms Feedback.cube_static_attained
#print axioms Feedback.cube_marginals
#print axioms Feedback.delay_valid
#print axioms Feedback.wheel_model
#print axioms Feedback.next_action
#print axioms Feedback.delay_onto
#print axioms Feedback.delay_pixel
#print axioms Feedback.delayed_p
#print axioms Feedback.delayed_u
#print axioms Feedback.delayed_w
#print axioms Feedback.delayed_e
#print axioms Feedback.height_lower
#print axioms Feedback.exposed_lower
#print axioms Feedback.exposed_upper
#print axioms Feedback.cycle_shrink
#print axioms Feedback.cycle_weight
#print axioms Feedback.wheel_short
