import Parity
noncomputable section
namespace Transcript

def four (g : World → ℝ) : ℝ :=
  g (combine true true) + g (combine true false) +
  g (combine false true) + g (combine false false)

def adverse (h : World) (x y : ℝ) :=
  max (-dir (h false)*x) (-dir (h true)*y)

def wide (x y : ℝ) := max |x| |y|

theorem four_adverse (x y : ℝ) : four (fun h => adverse h x y)=2*wide x y := by
  simp only [four,adverse,combine,dir,ite_true,ite_false,Bool.false_eq_true,
    neg_neg,neg_mul,one_mul,wide]
  rcases le_total x y with d|d <;> rcases le_total (-x) y with e|e
  · rw [max_eq_right e,max_eq_right d,max_eq_left (neg_le_neg d),
      max_eq_left (by linarith : x ≥ -y),max_eq_right (by
        rw [abs_of_nonneg (by linarith : 0 ≤ y),abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith : 0 ≤ y)]
    ring
  · rw [max_eq_left e,max_eq_right d,max_eq_left (neg_le_neg d),
      max_eq_right (by linarith : x ≤ -y),max_eq_left (by
        rw [abs_of_nonpos (by linarith : x ≤ 0),abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith : x ≤ 0)]
    ring
  · rw [max_eq_right e,max_eq_left d,max_eq_right (neg_le_neg d),
      max_eq_left (by linarith : x ≥ -y),max_eq_left (by
        rw [abs_of_nonneg (by linarith : 0 ≤ x),abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith : 0 ≤ x)]
    ring
  rw [max_eq_left e,max_eq_left d,max_eq_right (neg_le_neg d),
    max_eq_right (by linarith : x ≤ -y),max_eq_right (by
      rw [abs_of_nonpos (by linarith : y ≤ 0),abs_le]; constructor <;> linarith),
    abs_of_nonpos (by linarith : y ≤ 0)]
  ring

theorem adverse_le (h : World) (x y : ℝ) : adverse h x y ≤ wide x y := by
  unfold adverse wide
  apply max_le_max
  · cases h false <;> simp [dir,le_abs_self,neg_le_abs]
  cases h true <;> simp [dir,le_abs_self,neg_le_abs]

theorem four_mono {g f : World → ℝ} (e : ∀ h, g h ≤ f h) : four g ≤ four f := by
  unfold four
  linarith only [e (combine true true),e (combine true false),e (combine false true),
    e (combine false false)]

theorem four_mix (g : World → Bool → Bool → ℝ) :
    four (fun h => mix (g h))=mix (fun a z => four (fun h => g h a z)) := by
  unfold four mix
  ring

theorem full_equal {g : World → ℝ} {q : ℝ} (e : ∀ h, g h ≤ q)
    (b : four g=4*q) (h : World) : g h=q := by
  have f : h=combine (h false) (h true) := by funext j; cases j <;> rfl
  unfold four at b
  rw [f]
  cases h false <;> cases h true <;>
    linarith only [b,e (combine true true),e (combine true false),
      e (combine false true),e (combine false false)]

inductive Door | must | skip | both

def pick : Door → ℝ → ℝ → ℝ → ℝ
  | .must,c,_,_ => c
  | .skip,_,u,v => max u v
  | .both,c,u,v => max c (max u v)

def schedule (d : ℕ → Door) : ℕ → Door
  | 0 => .must
  | n+1 => d (n+1)

def flexible : ℕ → Door := fun _ => .both
def exactAt (j : ℕ) : ℕ → Door := fun t => if t=j then .must else .skip

theorem pick_mono (d : Door) {c u v x y z : ℝ}
    (a : c ≤ x) (b : u ≤ y) (e : v ≤ z) :
    pick d c u v ≤ pick d x y z := by
  cases d
  · exact a
  · exact max_le_max b e
  exact max_le_max a (max_le_max b e)

theorem pick_four (d : Door) {c u v : ℝ} {x y z : World → ℝ}
    (a : 2*c ≤ four x) (b : 2*u ≤ four y) (e : 2*v ≤ four z) :
    2*pick d c u v ≤ four (fun h => pick d (x h) (y h) (z h)) := by
  cases d
  · exact a
  · simp only [pick,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply max_le (b.trans (four_mono (fun _ => le_max_left _ _)))
    exact e.trans (four_mono (fun _ => le_max_right _ _))
  simp only [pick,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply max_le (a.trans (four_mono (fun _ => le_max_left _ _)))
  apply max_le (b.trans (four_mono (fun _ => le_max_of_le_right (le_max_left _ _))))
  exact e.trans (four_mono (fun _ => le_max_of_le_right (le_max_right _ _)))

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)
def risk (w : Ω → ℝ) (g : ℝ → ℝ → ℝ) (d : ℕ → Door) :
    {n : ℕ} → Finset Ω → Plan Ω n → ℝ
  | 0,_,.done => 0
  | t+1,S,.act f k =>
    pick (schedule d t) (g (bias w S (f false)) (bias w S (f true)))
      (mix fun a z => risk w g d (cut S (f false) a) (k false a z))
      (mix fun a z => risk w g d (cut S (f true) a) (k true a z))

theorem risk_high (d : ℕ → Door) (P : Plan Ω n) (h : World) :
    risk w (adverse h) d s P ≤ risk w wide d s P := by
  induction P generalizing s with
  | done => simp [risk]
  | act f k ih =>
    rw [risk,risk]
    apply pick_mono _ (adverse_le _ _ _)
    · exact mix_le fun a z => ih false a z _
    exact mix_le fun a z => ih true a z _

theorem risk_low (d : ℕ → Door) (P : Plan Ω n) :
    2*risk w wide d s P ≤ four (fun h => risk w (adverse h) d s P) := by
  induction P generalizing s with
  | done => simp [risk,four]
  | act f k ih =>
    have low (q : Bool) :
        2*mix (fun a z => risk w wide d (cut s (f q) a) (k q a z)) ≤
          four (fun h => mix fun a z => risk w (adverse h) d (cut s (f q) a) (k q a z)) := by
      rw [four_mix]
      unfold mix
      have e (a z : Bool) := ih q a z (cut s (f q) a)
      linarith only [e true true,e true false,e false true,e false false]
    simp only [risk]
    exact pick_four _ (four_adverse _ _).symm.le (low false) (low true)

theorem risk_charge (P : Plan Ω n) : charge w s P ≤ risk w wide flexible s P := by
  induction P generalizing s with
  | done => simp [charge,risk]
  | @act m f k ih =>
    rw [charge,risk]
    cases m with
    | zero =>
      have z (a b : Bool) : charge w (cut s (f false) a) (k false a b)=0 := by
        cases k false a b; simp [charge]
      simp only [schedule,pick,mix,z,add_zero,zero_div,max_eq_left (abs_nonneg (bias w s (f false)))]
      exact le_max_left _ _
    | succ m =>
      apply max_le_max (le_max_left _ _)
      exact le_max_of_le_left (mix_le fun a z => ih false a z _)

end Transcript
end

#print axioms Transcript.four_adverse
#print axioms Transcript.adverse_le
#print axioms Transcript.four_mono
#print axioms Transcript.four_mix
#print axioms Transcript.full_equal
#print axioms Transcript.pick_mono
#print axioms Transcript.pick_four
#print axioms Transcript.risk_high
#print axioms Transcript.risk_low
#print axioms Transcript.risk_charge
