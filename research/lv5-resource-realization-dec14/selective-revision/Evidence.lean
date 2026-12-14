import Stair
/- Exact finite likelihood algebra. Past observations may not be
   reread; the state can carry an evaluated product moment signature. -/
namespace Revision
set_option maxHeartbeats 1800000
variable {X O Q : Type}

def like (L : O → Vec X) : List O → Vec X
  | [] => fun _ => 1
  | a::w => fun x => L a x * like L w x

def moment (xs : List X) (L : O → Vec X) (p : Vec X) (w : List O) (g : Vec X) :=
  dot xs p (fun x => like L w x*g x)
def norm (xs : List X) (L : O → Vec X) (p : Vec X) (w : List O) :=
  moment xs L p w (fun _ => 1)

def report (xs : List X) (L : O → Vec X) (p : Vec X) (w : List O) (a : O) :=
  norm xs L p (a::w) * (norm xs L p w)⁻¹

def output (xs : List X) (L : O → Vec X) (p : Vec X) (w : List O) (g : Vec X) :=
  moment xs L p w g * (norm xs L p w)⁻¹

def stepLaw (xs : List X) (L : O → Vec X) (p : Vec X) (a : O) : Vec X :=
  fun x => ((norm xs L p [a])⁻¹)*(p x*L a x)

theorem dot_congr (xs : List X) (p u v : Vec X)
    (he : ∀ x, u x=v x) : dot xs p u=dot xs p v := by
  rw [show u=v from funext he]

theorem dot_comm (xs : List X) (p u : Vec X) : dot xs p u=dot xs u p := by
  unfold dot
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i _
  grind

theorem moment_step (xs : List X) (L : O → Vec X) (p : Vec X) (a : O)
    (w : List O) (g : Vec X) :
    moment xs L (stepLaw xs L p a) w g =
      ((norm xs L p [a])⁻¹)*moment xs L p (a::w) g := by
  unfold moment stepLaw
  rw [dot_comm xs _ _,dot_scale,dot_comm]
  apply congrArg
  unfold dot
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i _
  simp only [like]
  grind

theorem normalizer_step (xs : List X) (L : O → Vec X) (p : Vec X) (a : O)
    (w : List O) :
    norm xs L (stepLaw xs L p a) w =
      ((norm xs L p [a])⁻¹)*norm xs L p (a::w) :=
  moment_step xs L p a w (fun _ => 1)

def Key (xs : List X) (L : O → Vec X) (queries : Q → Vec X) (h : Nat)
    (p q : Vec X) :=
  ∀ w : List O, w.length≤h →
    norm xs L p w=norm xs L q w ∧
    ∀ a, moment xs L p w (queries a)=moment xs L q w (queries a)

theorem key_step (xs : List X) (L : O → Vec X) (queries : Q → Vec X)
    (h : Nat) (p q : Vec X) (a : O) (hk : Key xs L queries (h+1) p q) :
    Key xs L queries h (stepLaw xs L p a) (stepLaw xs L q a) := by
  intro w hw
  have hh := hk (a::w) (by simp;omega)
  have hs := (hk [a] (by simp)).1
  constructor
  · rw [normalizer_step,normalizer_step,hs,hh.1]
  · intro j
    rw [moment_step,moment_step,hs,hh.2 j]

theorem key_display (xs : List X) (L : O → Vec X) (queries : Q → Vec X)
    (h : Nat) (p q : Vec X) (hk : Key xs L queries h p q) :
    (∀ w, w.length≤h → ∀ j,
      output xs L p w (queries j)=output xs L q w (queries j)) ∧
    (∀ w, w.length<h → ∀ a, report xs L p w a=report xs L q w a) := by
  constructor
  · intro w hw j
    unfold output
    rw [(hk w hw).1,(hk w hw).2 j]
  · intro w hw a
    unfold report
    rw [(hk w (by omega)).1,(hk (a::w) (by simp;omega)).1]

theorem inverse_split (x y z : Rat) (hz : z≠0) (he : x*z⁻¹=y*z⁻¹) : x=y := by
  have g := congrArg (fun w => w*z) he
  rw [Rat.mul_assoc,Rat.mul_assoc,Rat.inv_mul_cancel _ hz] at g
  simpa using g

theorem forecast_pins_norm (xs : List X) (L : O → Vec X) (h : Nat)
    (p q : Vec X)
    (hh : norm xs L p []=norm xs L q [])
    (hn : ∀ w, w.length≤h → norm xs L p w≠0)
    (he : ∀ w, w.length<h → ∀ a, report xs L p w a=report xs L q w a) :
    ∀ w, w.length≤h → norm xs L p w=norm xs L q w := by
  intro w hw
  induction w with
  | nil => exact hh
  | cons a w ih =>
    have hw' : w.length<h := by simp at hw;omega
    have hprior := ih (by omega)
    have hs := he w hw' a
    unfold report at hs
    rw [←hprior] at hs
    exact inverse_split _ _ _ (hn w (by omega)) hs

theorem displayed_key (xs : List X) (L : O → Vec X) (queries : Q → Vec X)
    (h : Nat) (p q : Vec X)
    (hh : norm xs L p []=norm xs L q [])
    (hn : ∀ w, w.length≤h → norm xs L p w≠0)
    (hr : ∀ w, w.length<h → ∀ a, report xs L p w a=report xs L q w a)
    (he : ∀ w, w.length≤h → ∀ a,
      output xs L p w (queries a)=output xs L q w (queries a)) :
    Key xs L queries h p q := by
  have hm := forecast_pins_norm xs L h p q hh hn hr
  intro w hw
  refine ⟨hm w hw,?_⟩
  intro a
  have ho := he w hw a
  unfold output at ho
  rw [←hm w hw] at ho
  exact inverse_split _ _ _ (hn w hw) ho

theorem twoReport_sum (eta x : Rat) :
    (1+eta*x)/2+(1-eta*x)/2=1 := by grind

theorem twoReport_gap (eta x : Rat) :
    (1+eta*x)/2-(1-eta*x)/2=eta*x := by grind

end Revision
