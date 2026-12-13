import Stop
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace Transcript
open Real

def xlogx (x : ℝ) := x*log x
def localInfo (a b : ℝ) := xlogx (a+b)-xlogx a-xlogx b

theorem log_tangent (a b : ℝ) (p : 0<a) (q : 0<b) :
    b*(log a-log b) ≤ a-b := by
  have t := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at t
  have v : b*(a/b)=a := by field_simp
  linarith only [mul_le_mul_of_nonneg_left t q.le,v]

theorem binary_lower (a b : ℝ) (h : 0 ≤ b) (g : b ≤ a) :
    2*b*log 2 ≤ localInfo a b := by
  by_cases z : b=0
  · simp [z,localInfo,xlogx]
  have p : 0 < b := lt_of_le_of_ne h (Ne.symm z)
  have q := p.trans_le g
  have m : 0 < a+b := by positivity
  have x := log_tangent a (a+b) q m
  have y := log_tangent (2*a) (a+b) (by positivity) m
  rw [log_mul (by norm_num) q.ne'] at y
  have t : b*log 2 ≤ a*(log (a+b)-log a) := by
    apply le_of_mul_le_mul_left _ m
    linarith only [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr g),
      mul_le_mul_of_nonneg_left y h]
  have u := log_le_log (show 0 < 2*b by positivity) (show 2*b ≤ a+b by linarith)
  rw [log_mul (by norm_num) p.ne'] at u
  unfold localInfo xlogx
  linarith only [t,mul_le_mul_of_nonneg_left u h]

theorem binary_gap (a b : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) :
    (a+b-|a-b|)*log 2 ≤ localInfo a b := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have t := binary_lower b a p h
    unfold localInfo at *
    rw [add_comm b a] at t
    linarith only [t]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [binary_lower a b q h]

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

-- Nats, unnormalized.  revealed is the action-word entropy given the
-- complete public sign word, times initial mass, on the all-zero query path.
def sourceInfo := xlogx (mass w s)-mass (fun i => xlogx (w i)) s

def revealed (w : Ω → ℝ) : {n : ℕ} → Finset Ω → Plan Ω n → ℝ
  | 0,_,.done => 0
  | _+1,t,.act f k =>
    localInfo (mass w (cut t (f false) true)) (mass w (cut t (f false) false))+
      mix fun a z => revealed w (cut t (f false) a) (k false a z)

theorem mass_pos (p : ∀ i, 0 ≤ w i) : 0 ≤ mass w s := by
  exact Finset.sum_nonneg fun i _ => p i

theorem source_pos (p : ∀ i, 0 ≤ w i) : 0 ≤ sourceInfo w s := by
  have q (i : Ω) (h : i ∈ s) : xlogx (w i) ≤ w i*log (mass w s) := by
    by_cases a : w i=0
    · simp [a,xlogx]
    have v := lt_of_le_of_ne (p i) (Ne.symm a)
    have d : w i ≤ mass w s := Finset.single_le_sum (fun j _ => p j) h
    exact mul_le_mul_of_nonneg_left (log_le_log v d) (p i)
  have g := Finset.sum_le_sum q
  rw [← Finset.sum_mul] at g
  exact sub_nonneg.mpr g

theorem info_split (f : Ω → Bool) :
    sourceInfo w s = localInfo (mass w (cut s f true)) (mass w (cut s f false))+
      (sourceInfo w (cut s f true)+sourceInfo w (cut s f false)) := by
  unfold sourceInfo localInfo
  rw [split_mass]
  linarith only [split_mass (fun i => xlogx (w i)) s f]

theorem reveal_ceiling (p : ∀ i, 0 ≤ w i) (P : Plan Ω n) :
    revealed w s P ≤ sourceInfo w s := by
  induction P generalizing s with
  | done => exact source_pos w s p
  | act f k ih =>
    rw [revealed,info_split w s (f false)]
    unfold mix
    have h (a z : Bool) := ih false a z (cut s (f false) a)
    linarith only [h true true,h true false,h false true,h false false]

theorem reveal_floor (p : ∀ i, 0 ≤ w i) (P : Plan Ω n) :
    (n*mass w s-variation w s P)*log 2 ≤ revealed w s P := by
  induction P generalizing s with
  | done => simp [variation,revealed]
  | @act m f k ih =>
    rw [revealed,variation,bias,Nat.cast_succ]
    have h (a z : Bool) := ih false a z (cut s (f false) a)
    have g := binary_gap _ _ (mass_pos w (cut s (f false) true) p)
      (mass_pos w (cut s (f false) false) p)
    rw [← split_mass w s (f false)]
    unfold mix
    linarith only [g,h true true,h true false,h false true,h false false]

theorem revealed_lower (p : ∀ i, 0 ≤ w i) (P : Plan Ω n) {r D : ℝ}
    (v : 0 < mass w s) (b : good w s P D)
    (c : revealed w s P ≤ r*mass w s*log 2) :
    n-r ≤ 4*n*D := by
  apply entropy_bridge w s P b v
  apply le_of_mul_le_mul_right _ (show 0 < log 2 from log_pos (by norm_num))
  linarith only [reveal_floor w s p P,c]

theorem shannon_lower (p : ∀ i, 0 ≤ w i) (P : Plan Ω n) {r D : ℝ}
    (v : 0 < mass w s) (b : good w s P D)
    (c : sourceInfo w s ≤ r*mass w s*log 2) :
    n-r ≤ 4*n*D := by
  exact revealed_lower w s p P v b ((reveal_ceiling w s p P).trans c)

end Transcript
end

#print axioms Transcript.log_tangent
#print axioms Transcript.binary_lower
#print axioms Transcript.binary_gap
#print axioms Transcript.mass_pos
#print axioms Transcript.source_pos
#print axioms Transcript.info_split
#print axioms Transcript.reveal_ceiling
#print axioms Transcript.reveal_floor
#print axioms Transcript.revealed_lower
#print axioms Transcript.shannon_lower
