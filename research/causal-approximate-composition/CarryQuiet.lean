import CarryMirror
import CarrySingle

open Finset
open scoped Classical
noncomputable section
namespace Carry

def threeWay (x y : ℝ) (u : 0 < x) (v : 0 < y) (w : x+y < 1) :
    Law (Option Bool) where
  p z := match z with
    | none => x
    | some true => y
    | some false => 1-x-y
  nn z := by rcases z with _|(_|_) <;> dsimp <;> linarith
  total := by rw [Fintype.sum_option,Fintype.sum_bool]; dsimp; ring

theorem three_pos {x y : ℝ} {u : 0 < x} {v : 0 < y} {w : x+y < 1}
    (i : Option Bool) : 0 < (threeWay x y u v w).p i := by
  rcases i with _|(_|_) <;> dsimp [threeWay] <;> linarith

variable {c : ℝ}

def commonRead (p : 0 < c) (h : c ≤ 1/2) :=
  threeWay (c/4) (1/2) (by linarith) (by norm_num) (by linarith)

def modeRead (p : 0 < c) (h : c ≤ 1/2) (e : Bool) :=
  if e then threeWay (c/4) (c/4) (by linarith) (by linarith) (by linarith)
  else threeWay (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num)

def tagged (q : Law (Option Bool)) : Law (Unit × Option Bool) :=
  push q (fun r => ((),r))

theorem tagged_at (q : Law (Option Bool)) (r : Option Bool) :
    (tagged q).p ((),r) = q.p r := by
  rcases r with _|(_|_) <;> simp [tagged,push,mix,pureLaw]

def quiet (p : 0 < c) (h : c ≤ 1/2) : Seam Bool Unit (Option Bool) Unit Unit Unit where
  law e := tagged (modeRead p h e)
  old _ _ _ _ := 0
  old_nn _ _ _ _ := le_rfl
  view _ := ()
  write _ _ := True
  read _ _ := True
  extra _ _ _ _ := 0
  extra_nn _ _ _ _ := le_rfl

def quietDecoder (p : 0 < c) (h : c ≤ 1/2) : Channel Unit (Option Bool) :=
  fun _ => commonRead p h

def quietPair (p : 0 < c) (h : c ≤ 1/2) := repaired (quiet p h) dropAll (quietDecoder p h)

theorem quiet_hard (p : 0 < c) (h : c ≤ 1/2) :
    Hard (quiet p h) dropAll (quietDecoder p h) (quiet p h).old := by
  refine ⟨fun _ _ _ => trivial, fun _ s _ => ⟨trivial,fun e x _ _ _ => ⟨?_,?_⟩⟩⟩
  · change 0 < (tagged (modeRead p h e)).p ((),s)
    rw [tagged_at]
    cases e <;> apply three_pos <;> linarith
  · intro _
    norm_num [incurred,quiet]

theorem quiet_output (p : 0 < c) (h : c ≤ 1/2) (e : Bool) :
    (quietPair p h e).left = tagged (commonRead p h) := by
  apply test_ext
  intro f
  simp only [quietPair,repaired,quiet,Expand,mix_test,tagged,push_test,follow,dropAll,
    pure_mix,quietDecoder,val_const]

theorem quiet_bill (p : 0 < c) (h : c ≤ 1/2) (e : Bool) (u v : ℝ) :
    tail (quietPair p h e) u v =
      pp (u*c/4 - v*(modeRead p h e).p none) +
      (pp (u/2 - v*(modeRead p h e).p (some true)) +
        pp (u*(1/2-c/4) - v*(modeRead p h e).p (some false))) := by
  have r : (quietPair p h e).right = tagged (modeRead p h e) := rfl
  rw [tail,quiet_output,r,Fintype.sum_prod_type,Fintype.sum_unique]
  change (∑ i, pp (u*(tagged _).p ((),i) - v*(tagged _).p ((),i))) = _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [tagged_at,commonRead,threeWay]
  rw [show u*(c/4) = u*c/4 by ring,
      show 1-c/4-1/2 = (1/2-c/4 : ℝ) by ring,show u*(1/2) = u/2 by ring]

theorem quiet_cuts (p : 0 < c) (h : c ≤ 1/2) : opposite (quietPair p h) c := by
  have e : 0 ≤ c*c := mul_nonneg p.le p.le
  have m : c*c ≤ (1/2)*c := mul_le_mul_of_nonneg_right h p.le
  have g := mul_nonneg (show 0 ≤ (1/2-c/4 : ℝ) by linarith)
    (show 0 ≤ 1-2*c by linarith)
  simp only [opposite,quiet_bill,modeRead,threeWay,ite_true,Bool.false_eq_true,ite_false,
    pp,max_def]
  refine ⟨?_,?_,?_,?_⟩ <;> split_ifs <;> linarith

theorem two_modes (p : 0 < c) (h : c ≤ 1/2) {d : ℝ} (n : 0 ≤ d) :
    Hard (quiet p h) dropAll (quietDecoder p h) (quiet p h).old ∧
    (∀ e, ContextBound (fun _ : Unit => quietPair p h e) (mirror p) d ↔ c/4 ≤ d) ∧
    (ContextBound (quietPair p h) (mirror p) d ↔ c/(2*(1+c)) ≤ d) := by
  have g (e : Bool) : Shared (quietPair p h e) := hard_shared (quiet_hard p h) e
  exact ⟨quiet_hard p h,fun e => isolated_modes g p (by linarith) (quiet_cuts p h) e n,
    joined_modes g p (by linarith) (quiet_cuts p h) n⟩

theorem two_is_sharp (k : ℝ) (nk : 0 ≤ k) (small : k < 2) :
    ∃ c : ℝ, ∃ p : 0 < c, ∃ h : c ≤ 1/2,
      Hard (quiet p h) dropAll (quietDecoder p h) (quiet p h).old ∧
      (∀ e, ContextBound (fun _ : Unit => quietPair p h e) (mirror p) (c/4)) ∧
      ¬ BinaryBound (quietPair p h) (mirror p) (k*(c/4)) := by
  obtain ⟨c,p,h,t⟩ := approaches_two k small
  have u : 0 ≤ c/4 := by linarith
  refine ⟨c,p,h,quiet_hard p h,fun e => ((two_modes p h u).2.1 e).mpr le_rfl,?_⟩
  have g (e : Bool) : Shared (quietPair p h e) := hard_shared (quiet_hard p h) e
  rw [← margin_equivalence (mul_nonneg nk u) g (mirror_shared p),
    (two_modes p h (mul_nonneg nk u)).2.2]
  exact t.not_ge

end Carry

#print axioms Carry.three_pos
#print axioms Carry.tagged_at
#print axioms Carry.quiet_hard
#print axioms Carry.quiet_output
#print axioms Carry.quiet_bill
#print axioms Carry.quiet_cuts
#print axioms Carry.two_modes
#print axioms Carry.two_is_sharp
