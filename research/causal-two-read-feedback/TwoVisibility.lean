import TwoRationalCommands
import TwoSign

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Visibility

def signalY (g w : Action) (e : Bool) := g.val*heightAt w e

def signalFrame (g p u w : Action) (e : Bool) : Frame where
  v := slope p
  g := !₂[0,horizontalAt u,0]
  d := !₂[8,0,signalY g w e]
  h := !₂[0,g.val*sg e,0]
  muted := rfl
  perp := by
    rw [inner_three]
    change (8:ℝ)*0+0*(g.val*sg e)+signalY g w e*0=0
    ring

def signalState {r : ℕ} (g : Action) (x : Delay r) :=
  signalFrame g (x.p 0) x.u x.w x.e

def observed (r : ℕ) (s : Bool) (g : Action) (w : List (Pulse r)) :=
  signalState g (delayAt s w)

variable (g p u w : Action) (e : Bool)

theorem signal_abs : |signalY g w e|=g.val*(2+w.val) := by
  rw [signalY,abs_mul,abs_of_nonneg g.property.1,height_abs]

theorem signal_bound : |signalY g w e|≤3 := by
  rw [signalY,abs_mul,abs_of_nonneg g.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) g.property.2).trans (height_control _ _).2

theorem signal_mild : mild (signalFrame g p u w e) := by
  change |(8:ℝ)|≤8 ∧ |(0:ℝ)|≤2 ∧
    |horizontalAt u|+|0|+2*(|0|+|signalY g w e|+|g.val*sg e|+|0|)≤24
  rw [abs_mul,sg_abs,abs_of_nonneg g.property.1,
    abs_of_pos (by linarith only [horizontal_control u] : 0<horizontalAt u)]
  norm_num
  linarith only [horizontal_control u,signal_bound g w e,action_range g]

theorem signal_spectrum :
    ‖(signalFrame g p u w e).g‖^2=horizontalAt u^2 ∧
    ‖(signalFrame g p u w e).d‖^2=64+(g.val*(2+w.val))^2 ∧
    ‖(signalFrame g p u w e).h‖^2=g.val^2 := by
  simp only [norm_three]
  change (0:ℝ)^2+horizontalAt u^2+0^2=_ ∧
    (8:ℝ)^2+0^2+signalY g w e^2=_ ∧ (0:ℝ)^2+(g.val*sg e)^2+0^2=_
  rw [←sq_abs (signalY g w e),signal_abs,mul_pow g.val (sg e),sg_sq]
  norm_num

theorem signal_gap : dominates (signalFrame g p u w e) (1/8) := by
  unfold dominates
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,(signal_spectrum g p u w e).2.1,
    (signal_spectrum g p u w e).2.2]
  nlinarith only [sq_nonneg (g.val*(2+w.val)),action_range g]

theorem signal_value : frameValue (signalFrame g p u w e)=
    1-(horizontalAt u^2+64+(g.val*(2+w.val))^2)/2048 := by
  rw [frameValue,(signal_spectrum g p u w e).1,(signal_spectrum g p u w e).2.1,add_assoc]

theorem observed_model {r : ℕ} (s : Bool) (t : List (Pulse r)) :
    mild (observed r s g t) ∧ dominates (observed r s g t) (1/8) :=
  ⟨signal_mild _ _ _ _ _,signal_gap _ _ _ _ _⟩

end Visibility

section NoisyStamp

def credibility (g : Action) := (1+g.val)/2

def stampedProb (g : Action) (e t : Bool) :=
  if e=t then credibility g else 1-credibility g

theorem credibility_bounds (g : Action) :
    1/2≤credibility g ∧ credibility g≤1 := by
  unfold credibility
  constructor <;> linarith only [action_range g]

theorem stamped_fair (g : Action) (e : Bool) :
    stampedProb g e false+stampedProb g e true=1 ∧
    (fair fun u => stampedProb g u e)=1/2 := by
  cases e <;> simp [stampedProb,fair]

theorem hidden_weight (g : Action) (t : Bool) (f : Bool → ℝ) :
    (fair fun u => stampedProb g u t*f u)/(1/2)=
      credibility g*f t+(1-credibility g)*f (!t) := by
  cases t <;> simp [stampedProb,fair]
  ring

variable (g p u w : Action) (e : Bool)

theorem latent_open (a : Direction) (U H R z t : Bool) :
    opening (signalFrame g p u w e) a U H R z=opening (cubeFrame p u w t) a U H R z := by
  rfl

theorem latent_close (b : Direction) (V H R y : Bool) :
    closing (signalFrame g p u w e) b V H R y=
      credibility g*closing (cubeFrame p u w e) b V H R y+
        (1-credibility g)*closing (cubeFrame p u w (!e)) b V H R y := by
  let A := sg y*sg V
  let G := horizontalAt u*b.x+0*b.y
  let L := fun a h => (1+A*(G+2*sg H*(0*b.x+a*b.y)+2*sg R*(h*b.x+0*b.y))/32)/2
  change L (signalY g w e) (g.val*sg e)=
    credibility g*L (heightAt w e) (sg e)+(1-credibility g)*L (heightAt w (!e)) (sg (!e))
  dsimp [L,credibility,signalY,heightAt]
  rw [show sg (!e)= -sg e by cases e <;> norm_num [sg]]
  ring

theorem latent_pair (a b : Direction) (U V H R z y : Bool) :
    opening (signalFrame g p u w e) a U H R z*closing (signalFrame g p u w e) b V H R y=
    (fair fun t => stampedProb g t e*
      (opening (cubeFrame p u w t) a U H R z*closing (cubeFrame p u w t) b V H R y))/(1/2) := by
  rw [hidden_weight,latent_close,←latent_open g p u w e a U H R z e,
    ←latent_open g p u w e a U H R z (!e)]
  ring

end NoisyStamp

section SignalStatic

variable (g p u w : Action) (e f : Bool) (a b : Direction)

theorem signal_marginals :
    column (signalFrame g p u w e) a 0=8*cosAt (slope p) a ∧
    beam (signalFrame g p u w e).g b=horizontalAt u*b.x ∧
    crossAt (signalFrame g p u w e) a b=
      g.val*sg e*(cosAt (slope p) a*(2+w.val)*b.y+sinAt (slope p) a*b.x) := by
  rw [crossAt,column,beam_add,beam_scale,beam_scale,PiLp.add_apply,PiLp.smul_apply,
    PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
  change cosAt (slope p) a*8+sinAt (slope p) a*0=_ ∧ horizontalAt u*b.x+0*b.y=_ ∧
    cosAt (slope p) a*(0*b.x+signalY g w e*b.y)+
      sinAt (slope p) a*(g.val*sg e*b.x+0*b.y)=_
  unfold signalY heightAt
  constructor
  · ring
  constructor <;> ring

theorem signal_match :
    margMatch (signalFrame g p u w e) (signalFrame g p u w f) :=
  ⟨fun a => (signal_marginals g p u w e a axis).1.trans
    (signal_marginals g p u w f a axis).1.symm,fun _ => rfl⟩

theorem signal_opposite :
    crossTable (signalFrame g p u w e)= -crossTable (signalFrame g p u w (!e)) := by
  apply contract_ext
  intro a b
  rw [contract_table,contract_neg,contract_table,(signal_marginals g p u w e a b).2.2,
    (signal_marginals g p u w (!e) a b).2.2,
    show sg (!e)= -sg e by cases e <;> norm_num [sg]]
  ring

theorem signal_fixed_match :
    scoreAt (signalFrame g p u w e) a b=scoreAt (signalFrame g p u w f) a b := by
  rw [score_test (signal_match _ _ _ _ _ _),
    (signal_marginals g p u w e a b).2.2,(signal_marginals g p u w f a b).2.2]
  simp only [mul_pow,sg_sq]

theorem price_of_method (C : ℝ) :
    (∃ T,frameGap (signalFrame g p u w e) T≤C ∧
      frameGap (signalFrame g p u w (!e)) T≤C) ↔ (g.val*(2+w.val))^2≤C := by
  rw [sign_exact (by norm_num : (0:ℝ)≤1/8) (by norm_num)
    (signal_gap g p u w e) (signal_gap g p u w (!e)) (signal_match _ _ _ _ _ _)
    (signal_opposite _ _ _ _ _),signDebt,(signal_spectrum g p u w e).2.1]
  change 64+_-(8^2+0^2)≤C ↔ _
  constructor <;> intro h <;> linarith only [h]

theorem signal_score :
    staticFee (signalFrame g p u w e) a b=horizontalAt u^2+64+(g.val*(2+w.val))^2-
      (8*cosAt (slope p) a)^2-(horizontalAt u*b.x)^2-
      g.val^2*(cosAt (slope p) a*(2+w.val)*b.y+sinAt (slope p) a*b.x)^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := signal_marginals g p u w e a b
  unfold crossAt at h₂
  rw [staticFee,(signal_spectrum _ _ _ _ _).1,(signal_spectrum _ _ _ _ _).2.1,h₀,h₁,h₂,
    mul_pow (g.val*sg e),mul_pow g.val (sg e),sg_sq]
  ring

theorem feedback_gain (r : Bool → Bool → Report) :
    (g.val*(2+w.val))^2≤frameGap (signalFrame g p u w e) (staticPlan a b r) := by
  apply le_trans _ (static_le _ _ _ _)
  rw [signal_score]
  have hh := congrArg (fun z : ℝ => horizontalAt u^2*z) b.norm
  have hg : g.val^2≤1 := by nlinarith only [action_range g]
  have hd := (mul_le_of_le_one_left
    (sq_nonneg (cosAt (slope p) a*(2+w.val)*b.y+sinAt (slope p) a*b.x)) hg).trans
      (gain_limit u w a b (slope p))
  linarith only [hh,frame_unit (slope p) a,hd]

theorem feedback_gain_exact :
    frameGap (signalFrame g p u w e)
      (staticPlan (slope p) axis (staticBest (signalFrame g p u w e) (slope p) axis))=
      (g.val*(2+w.val))^2 := by
  rw [static_ideal,signal_score,frame_cos,frame_sin]
  norm_num [axis]
  ring

end SignalStatic

section SignalMetric

variable (g h p q u v w t : Action) (e f : Bool)

theorem signal_metric : dist (front (signalFrame g p u w e)) (front (signalFrame h q v t f))^2=
    (u.val-v.val)^2+(signalY g w e-signalY h t f)^2+
    (64+signalY g w e*signalY h t f)*((across p-across q)^2+(p.val-q.val)^2/4) := by
  unfold front
  rw [tensor_sq,norm_sub_sq_real,norm_three,norm_three,norm_three,norm_three,
    inner_three,inner_three]
  change (0^2+horizontalAt u^2+0^2-2*(0*0+horizontalAt u*horizontalAt v+0*0)+
    (0^2+horizontalAt v^2+0^2))+(8^2+0^2+signalY g w e^2)+(8^2+0^2+signalY h t f^2)-
    2*(across p*across q+p.val/2*(q.val/2))*(8*8+0*0+signalY g w e*signalY h t f)=_
  unfold horizontalAt
  have he (a : Action) := congrArg
    (fun z : ℝ => (64+signalY g w e*signalY h t f)*z) (across_square a)
  linarith only [he p,he q]

theorem signal_product : 55≤64+signalY g w e*signalY h t f ∧
    64+signalY g w e*signalY h t f≤73 := by
  have he : |signalY g w e*signalY h t f|≤9 := by
    rw [abs_mul]
    exact (mul_le_mul (signal_bound g w e) (signal_bound h t f) (abs_nonneg _)
      (by norm_num)).trans_eq (by norm_num)
  constructor <;> linarith only [abs_le.mp he]

theorem signal_lower :
    (u.val-v.val)^2+(signalY g w e-signalY h t f)^2+13*(p.val-q.val)^2≤
      dist (front (signalFrame g p u w e)) (front (signalFrame h q v t f))^2 := by
  rw [signal_metric]
  have hh := (signal_product g h w t e f).1
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (p.val-q.val)),
    mul_nonneg (by linarith only [hh] : 0≤64+signalY g w e*signalY h t f)
      (sq_nonneg (across p-across q)),sq_nonneg (p.val-q.val)]

theorem signal_upper :
    dist (front (signalFrame g p u w e)) (front (signalFrame h q v t f))^2≤
      (u.val-v.val)^2+(signalY g w e-signalY h t f)^2+40*(p.val-q.val)^2 := by
  rw [signal_metric]
  have hh := (signal_product g h w t e f).2
  have hl : 0≤(across p-across q)^2+(p.val-q.val)^2/4 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hh hl,across_diff p q,sq_nonneg (p.val-q.val)]

end SignalMetric

section SignalDepth

open Classical


def enough (g : Action) (k i : ℕ) := g.val*pix i≤pix k

theorem enough_at (g : Action) (k : ℕ) : enough g k k :=
  mul_le_of_le_one_left (pix_pos k).le g.property.2

theorem enough_exists (g : Action) (k : ℕ) : ∃ i,enough g k i :=
  ⟨k,enough_at g k⟩

def signalDepth (g : Action) (k : ℕ) := Nat.find (enough_exists g k)

def live (s : Bool) (l : ℕ) : Bool := if l=0 then false else s

def proxy (g : Action) (l : ℕ) := if l=0 then zeroCoordinate else g

abbrev StartNames (r : ℕ) (s online : Bool) (k l : ℕ) :=
  Context (live s l) × Tape r online k × Bin k × Bin l

abbrev StepNames (s : Bool) (k l : ℕ) :=
  Context (live s l) × Bool × Bin k × Bin l

theorem depth_bound (g : Action) (k : ℕ) : signalDepth g k≤k :=
  Nat.find_min' (enough_exists g k) (enough_at g k)

theorem depth_close (g : Action) (k : ℕ) : g.val*pix (signalDepth g k)≤pix k :=
  Nat.find_spec (enough_exists g k)

theorem depth_away {g : Action} {k : ℕ} (hl : signalDepth g k≠0) :
    pix k<2*g.val*pix (signalDepth g k) := by
  have h : signalDepth g k-1<signalDepth g k := by omega
  have he : ¬enough g k (signalDepth g k-1) := Nat.find_min (enough_exists g k) h
  have hh : pix (signalDepth g k-1)=2*pix (signalDepth g k) := by
    nth_rw 2 [←Nat.sub_add_cancel (show 1≤signalDepth g k by omega)]
    rw [pix,pix,pow_succ]
    ring
  unfold enough at he
  rw [hh] at he
  linarith only [he]

theorem live_enabled {s : Bool} {l : ℕ} (e : Context (live s l)) :
    enabled s e.val := by
  have he := e.property
  by_cases h : l=0
  · simp only [live,h,ite_true,Bool.false_eq_true,false_or] at he
    exact Or.inr he
  simpa only [enabled,live,ite_eq_right h] using he

theorem start_size (r : ℕ) (s online : Bool) (k l : ℕ) :
    Fintype.card (StartNames r s online k l)=
      (if live s l then 2 else 1)*2^(depthSum r online k+k+l) := by
  simp only [StartNames,Bin,Fintype.card_prod,Fintype.card_fin,tape_size,context_count,
    pow_add]
  ring

theorem step_size (s : Bool) (k l : ℕ) :
    Fintype.card (StepNames s k l)=
      (if live s l then 2 else 1)*2^(k+l+1) := by
  simp only [StepNames,Bin,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    context_count,pow_add]
  ring

end SignalDepth

end Feedback

#print axioms Feedback.signal_abs
#print axioms Feedback.signal_bound
#print axioms Feedback.signal_mild
#print axioms Feedback.signal_spectrum
#print axioms Feedback.signal_gap
#print axioms Feedback.signal_value
#print axioms Feedback.observed_model
#print axioms Feedback.credibility_bounds
#print axioms Feedback.stamped_fair
#print axioms Feedback.hidden_weight
#print axioms Feedback.latent_open
#print axioms Feedback.latent_close
#print axioms Feedback.latent_pair
#print axioms Feedback.signal_marginals
#print axioms Feedback.signal_match
#print axioms Feedback.signal_opposite
#print axioms Feedback.signal_fixed_match
#print axioms Feedback.price_of_method
#print axioms Feedback.signal_score
#print axioms Feedback.feedback_gain
#print axioms Feedback.feedback_gain_exact
#print axioms Feedback.signal_metric
#print axioms Feedback.signal_product
#print axioms Feedback.signal_lower
#print axioms Feedback.signal_upper
#print axioms Feedback.enough_at
#print axioms Feedback.enough_exists
#print axioms Feedback.depth_bound
#print axioms Feedback.depth_close
#print axioms Feedback.depth_away
#print axioms Feedback.live_enabled
#print axioms Feedback.start_size
#print axioms Feedback.step_size
