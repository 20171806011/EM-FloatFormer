import SeamPanel

open Finset
open scoped Classical
noncomputable section
namespace Seam

/-- A fair hidden wiring x, with a pilot signal r that disagrees with x a quarter of the time. -/
def skewPlant : Kernel Unit (Bool × Bool) Unit where
  p _ z := if z.1 = z.2 then 3/8 else 1/8
  nn _ _ := by split <;> norm_num
  norm _ := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]
  ok _ := True
  loss _ := 0
  peak _ _ _ := 0
  empty _ _ _ _ := rfl

def skewWriter : Channel Bool Bool where
  p r m := if r then 1/2 else if m then 0 else 1
  nn r m := by cases r <;> cases m <;> norm_num
  rows r := by cases r <;> norm_num [Fintype.sum_bool]

def skewU (p : Bool → ℝ) := p false
def skewV (p : Bool → ℝ) := (2-p false-p true)/2

theorem skew_box (p : Bool → ℝ) :
    Between (floorBit skewPlant skewWriter) (roofBit skewPlant skewWriter) p ↔
      ∀ m, 0 ≤ p m ∧ p m ≤ 1 := by
  have all (m s) : Eligible skewPlant skewWriter m s := by
    intro r _ i x _
    exact ⟨by simp only [skewPlant];split <;> norm_num,fun _ => le_rfl⟩
  simp [Between,floorBit,roofBit,all]

theorem skew_off (p : Bool → ℝ) :
    massDot (skewWriter.p false) p = skewU p ∧ miss (skewWriter.p true) p = skewV p := by
  norm_num [massDot,miss,skewU,skewV,Fintype.sum_bool,skewWriter]
  ring

theorem skew_lower (p : Bool → ℝ) (h : ∀ m, 0 ≤ p m ∧ p m ≤ 1) :
    1/7 ≤ envelope skewPlant () (skewU p) (skewV p) := by
  let u := skewU p
  let v := skewV p
  have rel : 1 ≤ u+2*v := by
    dsimp only [u,v,skewU,skewV]
    linarith [(h true).2]
  have a : deltaBit skewPlant () u v false = 3/8*u-1/8*v := rfl
  have b : deltaBit skewPlant () u v true = 1/8*u-3/8*v := rfl
  change 1/7 ≤ envelope skewPlant () u v
  rw [envelope,Fintype.sum_bool,a,b]
  linarith only [rel,le_abs_self (3/8*u-1/8*v),neg_le_abs (3/8*u-1/8*v),
    neg_le_abs (1/8*u-3/8*v)]

theorem skew_exact (e : ℝ) :
    ContextMargin (freeGate Bool Bool Unit) (decoded skewPlant skewWriter Set.univ)
      {skewPlant} e ↔ 1/7 ≤ e := by
  rw [binary_box _ (fun _ => trivial)]
  constructor
  · rintro ⟨p,b,g⟩
    have h := g ()
    rw [(skew_off p).1,(skew_off p).2] at h
    exact (skew_lower p ((skew_box p).mp b)).trans h
  intro g
  let p := fun b : Bool => if b then (1:ℝ) else 1/7
  refine ⟨p,(skew_box p).mpr (by intro b;cases b <;> norm_num [p]),?_⟩
  intro i
  apply le_trans _ g
  norm_num [p,envelope,Fintype.sum_bool,deltaBit,skewPlant,massDot,miss,skewWriter]

def symmetricTask : Panel Unit Bool := ((),some false)
def constantTask : Panel Unit Bool := ((),none)

theorem symmetric_line (p : Bool → ℝ) :
    bitLines skewPlant skewWriter p symmetricTask = (skewU p + skewV p)/4 := by
  rw [bitLines,(skew_off p).1,(skew_off p).2]
  norm_num [symmetricTask,signedLine,Fintype.sum_bool,markFlag,oddsMark,skewPlant,deltaBit]
  ring

theorem constant_line (p : Bool → ℝ) :
    bitLines skewPlant skewWriter p constantTask = (skewV p - skewU p)/2 := by
  rw [bitLines,(skew_off p).1,(skew_off p).2]
  norm_num [constantTask,signedLine,Fintype.sum_bool,markFlag,skewPlant,deltaBit]
  ring

def composedTask (p : Bool → ℝ) :=
  (6/7)*bitLines skewPlant skewWriter p symmetricTask +
  (1/7)*bitLines skewPlant skewWriter p constantTask

theorem weighted_line (p : Bool → ℝ) : composedTask p = (2-p true)/7 := by
  rw [composedTask,symmetric_line,constant_line]
  unfold skewU skewV
  ring

theorem symmetric_price (e : ℝ) :
    (∃ p, Between (floorBit skewPlant skewWriter) (roofBit skewPlant skewWriter) p ∧
      bitLines skewPlant skewWriter p symmetricTask ≤ e) ↔ 1/8 ≤ e := by
  constructor
  · rintro ⟨p,h,g⟩
    rw [symmetric_line,skewU,skewV] at g
    rw [skew_box] at h
    linarith [(h true).2,(h false).1]
  · intro h
    refine ⟨fun b => if b then 1 else 0,(skew_box _).mpr ?_,?_⟩
    · intro b
      cases b <;> norm_num
    rw [symmetric_line]
    exact le_trans (by norm_num [skewU,skewV]) h

theorem weighted_price (e : ℝ) :
    (∃ p, Between (floorBit skewPlant skewWriter) (roofBit skewPlant skewWriter) p ∧
      composedTask p ≤ e) ↔ 1/7 ≤ e := by
  constructor
  · rintro ⟨p,h,g⟩
    rw [weighted_line] at g
    rw [skew_box] at h
    linarith [(h true).2]
  · intro h
    refine ⟨fun _ => 1,(skew_box _).mpr ?_,?_⟩
    · intro b
      norm_num
    rw [weighted_line]
    exact le_trans (by norm_num) h

/-- A universal decoder must flip a nontrivial biased coin on one code. -/
theorem skew_unique (p : Bool → ℝ)
    (h : Between (floorBit skewPlant skewWriter) (roofBit skewPlant skewWriter) p)
    (g : envelope skewPlant () (massDot (skewWriter.p false) p) (miss (skewWriter.p true) p) ≤ 1/7) :
    p false = 1/7 ∧ p true = 1 := by
  have le := (lines_exact skewPlant skewWriter p h (1/7)).mp (fun _ => g)
  have a := le symmetricTask
  have b := le constantTask
  rw [symmetric_line,skewU,skewV] at a
  rw [constant_line,skewU,skewV] at b
  rw [skew_box] at h
  constructor <;> linarith [(h true).2]

theorem skew_full (G : Channel Bool Bool) :
    0 ≤ bitLines skewPlant (deterministic id) (probOne G) symmetricTask ∧
    0 ≤ (6/7)*bitLines skewPlant (deterministic id) (probOne G) symmetricTask +
        (1/7)*bitLines skewPlant (deterministic id) (probOne G) constantTask := by
  let u := massDot ((deterministic id).p false) (probOne G)
  let v := miss ((deterministic id).p true) (probOne G)
  have nu : 0 ≤ u := sum_nonneg fun i _ => mul_nonneg ((deterministic id).nn _ _) (G.nn _ _)
  have nv : 0 ≤ v := sum_nonneg fun i _ =>
    mul_nonneg ((deterministic id).nn _ _) (sub_nonneg.mpr (probOne_le G i))
  have a : bitLines skewPlant (deterministic id) (probOne G) symmetricTask = (u+v)/4 := by
    unfold bitLines
    change signedLine skewPlant () u v (some false) = _
    norm_num [signedLine,Fintype.sum_bool,markFlag,oddsMark,skewPlant,deltaBit]
    ring
  have b : bitLines skewPlant (deterministic id) (probOne G) constantTask = (v-u)/2 := by
    unfold bitLines
    change signedLine skewPlant () u v none = _
    norm_num [signedLine,Fintype.sum_bool,markFlag,skewPlant,deltaBit]
    ring
  rw [a,b]
  constructor <;> linarith

theorem skew_minimum :
    (∃ p, Between (floorBit skewPlant skewWriter) (roofBit skewPlant skewWriter) p ∧
      bitLines skewPlant skewWriter p symmetricTask ≤ 1/8) ∧
    ¬ ContextMargin (freeGate Bool Bool Unit) (decoded skewPlant skewWriter Set.univ)
      {skewPlant} (1/8) := by
  rw [symmetric_price,skew_exact]
  norm_num

end Seam

#print axioms Seam.skew_box
#print axioms Seam.skew_off
#print axioms Seam.skew_lower
#print axioms Seam.skew_exact
#print axioms Seam.symmetric_line
#print axioms Seam.constant_line
#print axioms Seam.weighted_line
#print axioms Seam.symmetric_price
#print axioms Seam.weighted_price
#print axioms Seam.skew_unique
#print axioms Seam.skew_full
#print axioms Seam.skew_minimum
