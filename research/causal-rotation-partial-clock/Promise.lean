import Decision
import Obstruction

/-! The five-word promise as a restriction of exactly the real rotation
and real postselection. False in Five denotes x. True in Rotation denotes x.
This module handles that change of convention explicitly. -/
noncomputable section
namespace PhaseCost.Five
open PhaseCost.Rotation

def letter (b : Bool) : Input := ⟨b.toNat, by cases b <;> norm_num⟩
def stream (w : ℕ) (i : ℕ) := letter (w.testBit (13-i))
def pos (w : ℕ) := plant (stream w) 14 / (14:ℂ)

theorem power_identity (w n : ℕ) :
    (plant (stream w) n).re * (5:ℝ)^n = 5*(point w n).1 ∧
    (plant (stream w) n).im * (5:ℝ)^n = 5*(point w n).2 := by
  induction n with
  | zero => simp [plant,point]
  | succ n ih =>
    rw [plant,point,pow_succ]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,R,stream,letter]
    push_cast
    constructor
    · linear_combination 3 * ih.1 - 4 * ih.2
    · linear_combination 4 * ih.1 + 3 * ih.2

theorem endpoint (w : ℕ) (a : Bool) :
    proj (!a) (pos w) = (coord w a : ℝ) / (den:ℝ) := by
  have h := power_identity w 14
  unfold pos
  rw [← Complex.ofReal_ofNat 14]
  cases a <;> simp only [coord,proj,Bool.not_false,Bool.not_true, ite_true, ite_false,
    Bool.false_eq_true,Complex.div_ofReal_re,Complex.div_ofReal_im,den] <;>
    push_cast <;> norm_num at * <;> linarith

theorem squared (a b : ℤ) (k : ℕ) :
    |(a:ℝ)/den - (b:ℝ)/den| ≤ 2*noise 14^k ↔
      (14:ℤ)^k * (a-b)^2 ≤ 4*den^2 := by
  have sig : 0 < noise 14 := by unfold noise; positivity
  have D : 0 < (den:ℝ) := by norm_num [den]
  have sq : (noise 14)^2 * 14 = 1 := by simpa using noise_sq (show 0 < 14 by decide)
  have powers : ((noise 14)^k)^2 * 14^k = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, sq, one_pow]
  have c : 0 < (14:ℝ)^k := by positivity
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, ← sub_div, div_pow, mul_pow,
    div_le_iff₀ (by positivity : 0 < (den:ℝ)^2), ← mul_le_mul_iff_right₀ c]
  have arith : (14:ℝ)^k * (2^2 * (noise 14 ^ k)^2 * (den:ℝ)^2) = 4*(den:ℝ)^2 := by
    linear_combination 4*(den:ℝ)^2*powers
  rw [arith]
  norm_cast

theorem overlap_iff (w z : ℕ) (a : Bool) :
    |proj (!a) (pos w-pos z)| ≤ 2*noise 14 ↔ overlap w z a := by
  rw [proj_sub, endpoint, endpoint]
  simpa only [pow_one,overlap] using squared (coord w a) (coord z a) 1

theorem close_iff (w z : ℕ) (q : Bool) :
    |proj (!q) (pos w-pos z)| ≤ 2*(noise 14)^3 ↔ close w z q := by
  rw [proj_sub, endpoint, endpoint]
  exact squared (coord w q) (coord z q) 3

variable {S : Type} {state : ℕ → S} {answer : S → Policy} {probe : S → Bool → Bool}

def test (x : ℕ → Input) (p : Policy) :=
  ∀ w ∈ words, stream w = x → experiment 14 x p

theorem legal (ok : ∀ w ∈ words, Accurate (noise 14) (answer (state w)) (pos w)) :
    Valid state (fun s q => !(answer s).probe (!q)) := by
  intro w hw z hz q eq h
  have z_ok := ok z hz
  rw [← eq] at z_ok
  apply (close_iff w z q).mp
  apply common_receipt (ok w hw) z_ok
  have shared := (overlap_iff w z _).mpr h
  simpa using shared

def fiber (state : ℕ → S) (s : S) (w : ℕ) := w ∈ words ∧ state w = s

def policies (state : ℕ → S) (probe : S → Bool → Bool) (s : S) :=
  decoder (noise 14) pos (fiber state s) (fun q => !probe s (!q))

theorem realize (ok : Valid state probe) (w : ℕ) (hw : w ∈ words) :
    Accurate (noise 14) (policies state probe (state w)) (pos w) := by
  apply decoder_correct _ w ⟨hw,rfl⟩
  rintro i ⟨hi,ei⟩ j ⟨hj,ej⟩ q gap
  rw [← ei] at gap
  have ov := (overlap_iff i j _).mp gap
  have target := ok i hi j hj (!q) (ei.trans ej.symm) ov
  simpa using (close_iff i j _).mpr target

theorem terminal_iff (s : ℕ → S) :
    (∃ a : S → Policy, ∀ w ∈ words, Accurate (noise 14) (a (s w)) (pos w)) ↔
      ∃ p, Valid s p := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,legal h⟩
  · rintro ⟨p,h⟩
    exact ⟨policies s p,realize h⟩

def readLetter (u : Input) : Bool := if u.val = 1 then true else false

theorem bit_correct (b : Bool) : readLetter (letter b) = b := by
  cases b <;> norm_num [readLetter,letter]

def machine (p : ℕ) (step : ℕ → S → Bool → S) (init : S)
    (probe : S → Bool → Bool) : Machine Input Policy S :=
  ⟨init,fun r s u => step r s (readLetter u),
   policies (fun w => drive p step init w 14) probe⟩

theorem machine_run (p : ℕ) (step : ℕ → S → Bool → S) (init : S)
    (probe : S → Bool → Bool) (w n : ℕ) :
    run (machine p step init probe) p (stream w) n = drive p step init w n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [run,drive,ih]
    simp only [machine,stream,bit_correct]

theorem fit_table [Fintype S] {p W : ℕ} (h : Fintype.card S ≤ W)
    (step : ℕ → S → Bool → S) (init : S)
    (ok : Valid (fun w => drive p step init w 14) probe) : Fits test 14 p W := by
  refine ⟨S,inferInstance,h,machine p step init probe,?_⟩
  rintro _ w hw rfl
  rw [machine_run]
  exact realize ok w hw

theorem two_possible : Fits test 14 2 2 :=
  fit_table Fintype.card_bool.le parity false two_labels.2

def row3 (_ : ℕ) (s : Fin 3) (b : Bool) : Fin 3 := Fin.ofNat 3 (three s.val b)

theorem three_run (w n : ℕ) :
    (drive 1 row3 0 w n).val = drive 1 (fun _ => three) 0 w n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [drive,drive,← ih]
    exact (show ∀ s : Fin 3, ∀ b : Bool, (row3 0 s b).val = three s.val b
      by decide +kernel) _ _

theorem three_possible : Fits test 14 1 3 := by
  apply fit_table (probe:=fun _ q => q) (Fintype.card_fin 3).le row3 0
  intro w hw z hz q eq h
  apply three_labels.2 w hw z hz q _ h
  unfold winner1
  rw [← three_run, ← three_run]
  exact congrArg Fin.val eq

theorem valid_of_fit {p : ℕ} (m : Machine Input Policy S)
    (ok : ∀ x, test x (m.out (run m p x 14))) :
    Valid (fun w => run m p (stream w) 14) (fun s q => !(m.out s).probe (!q)) :=
  legal (fun w hw => ok (stream w) w hw rfl)

theorem at_least_two {p W : ℕ} (h : Fits test 14 p W) : 2 ≤ W := by
  obtain ⟨S,inst,card,m,ok⟩ := h
  let _ : Fintype S := inst
  have ne := diff (valid_of_fit m ok) 7996 127 (by decide) (by decide)
  by_contra! small
  exact ne (Fintype.card_le_one_iff.mp (show Fintype.card S ≤ 1 by omega) _ _)

/-- Normalize *any* carrier with at most two elements, including arbitrary
unreachable cells. The initial name is encoded as false. -/
theorem no_three_phase {W : ℕ} (h : Fits test 14 3 W) : 3 ≤ W := by
  obtain ⟨S,inst,card,m,ok⟩ := h
  let _ : Fintype S := inst
  let _ : Nonempty S := ⟨m.start⟩
  by_contra! small
  have bound : Fintype.card S ≤ Fintype.card Bool :=
    by rw [Fintype.card_bool]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let enc := fun s => e s ^^ e m.start
  have inj : Function.Injective enc := fun _ _ h => e.injective (Bool.xor_left_inj.mp h)
  let dec := Function.invFun enc
  have inverse : ∀ s, dec (enc s) = s := Function.leftInverse_invFun inj
  let row := fun r s b => enc (m.write r (dec s) (letter b))
  have sim (w n : ℕ) : drive 3 row false w n = enc (run m 3 (stream w) n) := by
    induction n with
    | zero => exact (Bool.xor_self (e m.start)).symm
    | succ i ih =>
      rw [drive,run,ih]
      simp only [row,inverse,stream]
  apply structural row false (fun s q => !(m.out (dec s)).probe (!q))
  intro w hw z hz q eq gap
  dsimp only at eq gap
  rw [sim,sim] at eq
  rw [sim,inverse] at gap
  exact valid_of_fit m ok w hw z hz q (inj eq) gap

theorem promise_exact :
    Optimal test 14 1 3 ∧ Optimal test 14 2 2 ∧ Optimal test 14 3 3 ∧
    Optimal test 14 0 2 := by
  have move {W : ℕ} := @refinement Input Policy test 14 3 1 W (by decide) (by decide)
  exact ⟨⟨three_possible,fun _ h => no_three_phase (move h)⟩,⟨two_possible,fun _ => at_least_two⟩,
    ⟨move three_possible,fun _ => no_three_phase⟩,
    ⟨to_public two_possible,fun _ => at_least_two⟩⟩

theorem promise_terminal (p : ℕ) :
    Late test 14 p 3 ∧ ∀ W, Late test 14 p W → 3 ≤ W :=
  ⟨terminal_only.mpr three_possible,fun W h => promise_exact.1.2 W (terminal_only.mp h)⟩

def parityMask (p : ℕ) := [10,17,35,77,161,416,193,257,257,1025,1025][p-4]?.getD (0:ℕ)
def masked (p r : ℕ) (s b : Bool) := if (parityMask p).testBit r then s ^^ b else s

set_option maxHeartbeats 1500000 in
theorem table_tail : ∀ i : Fin 11,
    Valid (fun w => drive (4+i.val) (masked (4+i.val)) false w 14) (fun _ q => q) := by
  decide +kernel

theorem all_periods (p : ℕ) :
    Optimal test 14 p (if p = 1 ∨ p = 3 then 3 else 2) := by
  by_cases h : p = 1 ∨ p = 3
  · rw [ite_eq_left h]
    rcases h with rfl | rfl
    · exact promise_exact.1
    · exact promise_exact.2.2.1
  rw [ite_eq_right h]
  by_cases hb : 14 ≤ p
  · exact ⟨(fully_public_iff (by decide) hb).mpr promise_exact.2.2.2.1,
      fun _ => at_least_two⟩
  by_cases small : p < 4
  · rcases (show p = 0 ∨ p = 2 by omega) with rfl | rfl
    · exact promise_exact.2.2.2
    · exact promise_exact.2.1
  have k := table_tail ⟨p-4,by omega⟩
  rw [show 4+(⟨p-4,by omega⟩ : Fin 11).val = p from by dsimp; omega] at k
  exact ⟨fit_table Fintype.card_bool.le (masked p) false k,fun _ => at_least_two⟩

#print axioms power_identity
#print axioms endpoint
#print axioms squared
#print axioms overlap_iff
#print axioms close_iff
#print axioms legal
#print axioms realize
#print axioms terminal_iff
#print axioms bit_correct
#print axioms machine_run
#print axioms fit_table
#print axioms two_possible
#print axioms three_run
#print axioms three_possible
#print axioms valid_of_fit
#print axioms at_least_two
#print axioms no_three_phase
#print axioms promise_exact
#print axioms promise_terminal
#print axioms table_tail
#print axioms all_periods

end PhaseCost.Five
