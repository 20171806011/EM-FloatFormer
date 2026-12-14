import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The stop experiment: two strictly noisy reads, one feedback command,
and a late binary query. All reports are binary (squared error = Hamming).
The command pair consists of a route and a gain mode. No earlier record
is visible to the second sensor or to the terminal decoder.
-/
noncomputable section
namespace Twin

abbrev Cmd := Bool × Bool
structure Row where
  cmd : Bool → Cmd
  out : Bool → Bool → Bool → Bool

/-- 'false' asks U, 'true' asks V. -/
def bit (q u v : Bool) := if q then v else u

def gain (d : ℝ) (b : Bool) := (1:ℝ)/4 + if b then d/32 else 0

def best (d : ℝ) := (1:ℝ)/4 + max d 0 / 32

def hit (z u : Bool) : ℝ := if z = u then 3/4 else 1/4

def bonus (d : ℝ) (a : Cmd) (u : Bool) := if a.1 = u then gain d a.2 else 0

def second (d : ℝ) (a : Cmd) (u v y : Bool) : ℝ :=
  if y = v then 1/2 + bonus d a u else 1/2 - bonus d a u

def joint (d : ℝ) (a : Cmd) (z y u v : Bool) : ℝ :=
  1/4 * hit z u * second d a u v y

def sum₂ (f : Bool → ℝ) := f false + f true

def branch (d : ℝ) (a : Cmd) (z : Bool) := hit z a.1 * gain d a.2

def atom (d : ℝ) (a : Cmd) (z y q t : Bool) : ℝ :=
  sum₂ fun u => sum₂ fun v => if bit q u v = t then 0 else joint d a z y u v

def err (d : ℝ) (a : Cmd) (z y q t : Bool) : ℝ :=
  if q then 1/4 * ((1/2 - branch d a z) + if t = y then 0 else 2 * branch d a z)
  else 1/4 * (1/4 + if t = z then 0 else 1/2)

def risk (d : ℝ) (R : Row) (q : Bool) :=
  sum₂ fun z => sum₂ fun y => atom d (R.cmd z) z y q (R.out z y q)

def benchmark (d : ℝ) (q : Bool) : ℝ := if q then 1/2 - (3/4)*best d else 1/4

def gap (d : ℝ) (a : Cmd) (z : Bool) := 3/4*best d - branch d a z

def cell (d : ℝ) (R : Row) (q z y : Bool) : ℝ :=
  if q then 1/4 * (gap d (R.cmd z) z +
    if R.out z y true = y then 0 else 2 * branch d (R.cmd z) z)
  else if R.out z y false = z then 0 else 1/8

def excess (d : ℝ) (R : Row) (q : Bool) := risk d R q - benchmark d q

def passes (d : ℝ) (R : Row) (e : ℝ) := ∀ q, excess d R q ≤ e

def correct (R : Row) :=
  (∀ z, (R.cmd z).1 = z) ∧ (∀ z y q, R.out z y q = bit q z y)

def mild (d : ℝ) : Prop := -1 ≤ d ∧ d ≤ 1

variable {d e : ℝ} {R : Row}

theorem kernel_bounds (hd : mild d) (a : Cmd) (u v y : Bool) :
    7/32 ≤ second d a u v y ∧ second d a u v y ≤ 25/32 := by
  unfold second bonus gain
  split_ifs <;> constructor <;> linarith only [hd.1,hd.2]

theorem kernel_sum (d : ℝ) (a : Cmd) (u v : Bool) :
    sum₂ (fun z => hit z u) = 1 ∧ sum₂ (second d a u v) = 1 := by
  cases u <;> cases v <;> norm_num [sum₂, hit, second]

theorem receipt_mass (d : ℝ) (a : Cmd) (z y : Bool) :
    (sum₂ fun u => sum₂ fun v => joint d a z y u v) = 1/4 := by
  cases z <;> cases y <;> norm_num [sum₂,joint,hit,second] <;> ring

theorem atom_eq (d : ℝ) (a : Cmd) (z y q t : Bool) :
    atom d a z y q t = err d a z y q t := by
  obtain ⟨r,b⟩ := a
  cases z <;> cases y <;> cases q <;> cases t <;> cases r <;>
    norm_num [atom,err,sum₂,joint,hit,second,branch,bit,bonus] <;> ring

theorem atom_difference (d : ℝ) (R : Row) (q z y : Bool) :
    atom d (R.cmd z) z y q (R.out z y q) - benchmark d q / 4 = cell d R q z y := by
  rw [atom_eq]
  cases q <;> simp only [err, benchmark, cell, gap, Bool.false_eq_true, ite_false, ite_true]
  · split <;> norm_num
  ring

theorem gap_sum (d : ℝ) (R : Row) (q : Bool) :
    excess d R q = sum₂ fun z => sum₂ fun y => cell d R q z y := by
  unfold excess risk sum₂
  simp only [← atom_difference]
  ring

theorem gain_bounds (hd : mild d) (b : Bool) :
    7/32 ≤ gain d b ∧ gain d b ≤ best d := by
  cases b <;> simp only [gain,best,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith only [hd.1, le_max_left d 0, le_max_right d 0]

theorem best_floor (d : ℝ) : 1/4 ≤ best d := by
  unfold best
  linarith only [le_max_right d 0]

theorem branch_nonneg (hd : mild d) (a : Cmd) (z : Bool) : 0 ≤ branch d a z := by
  have h := (gain_bounds hd a.2).1
  unfold branch hit
  split <;> linarith only [h]

theorem gap_nonneg (hd : mild d) (a : Cmd) (z : Bool) : 0 ≤ gap d a z := by
  obtain ⟨h,h'⟩ := gain_bounds hd a.2
  unfold gap branch hit
  split <;> linarith only [h,h']

theorem gap_wrong (hd : mild d) {a : Cmd} {z : Bool} (h : a.1 ≠ z) :
    1/8 ≤ gap d a z := by
  unfold gap branch hit
  rw [ite_eq_right h.symm]
  linarith only [(gain_bounds hd a.2).2, best_floor d]

theorem cell_lower (hd : mild d) (R : Row) (z y : Bool) :
    gap d (R.cmd z) z / 4 ≤ cell d R true z y := by
  simp only [cell, ite_true]
  split <;> linarith only [branch_nonneg hd (R.cmd z) z]

theorem cell_nonneg (hd : mild d) (R : Row) (q z y : Bool) :
    0 ≤ cell d R q z y := by
  cases q
  · simp only [cell,Bool.false_eq_true,ite_false]
    split <;> norm_num
  have h := cell_lower hd R z y
  linarith only [h, gap_nonneg hd (R.cmd z) z]

theorem cell_le (hd : mild d) (R : Row) (q z y : Bool) : cell d R q z y ≤ excess d R q := by
  rw [gap_sum]
  unfold sum₂
  cases z <;> cases y <;> linarith only [cell_nonneg hd R q true true,
    cell_nonneg hd R q true false, cell_nonneg hd R q false true, cell_nonneg hd R q false false]

theorem oracle_lower (hd : mild d) (R : Row) (q : Bool) : 0 ≤ excess d R q :=
  (cell_nonneg hd R q false false).trans (cell_le hd R q false false)

theorem split_gap (hd : mild d) (R : Row) (z : Bool) :
    gap d (R.cmd z) z / 2 ≤ excess d R true := by
  rw [gap_sum]
  unfold sum₂
  cases z <;> linarith only [cell_lower hd R true true, cell_lower hd R true false,
    cell_lower hd R false true, cell_lower hd R false false,
    gap_nonneg hd (R.cmd true) true, gap_nonneg hd (R.cmd false) false]

theorem normalized (hd : mild d) (he : e < 1/16) (hp : passes d R e) : correct R := by
  have hr (z : Bool) : (R.cmd z).1 = z := by
    by_contra h
    linarith only [he,hp true,split_gap hd R z,gap_wrong hd h]
  refine ⟨hr,?_⟩
  intro z y q
  by_contra h
  have hw := (cell_le hd R q z y).trans (hp q)
  cases q
  · change R.out z y false ≠ z at h
    simp only [cell,Bool.false_eq_true,ite_false,ite_eq_right h] at hw
    linarith only [he,hw]
  change R.out z y true ≠ y at h
  simp only [cell,ite_true,ite_eq_right h] at hw
  have hb : 3/4 * (7/32) ≤ branch d (R.cmd z) z := by
    rw [branch,hit,hr z,ite_eq_left rfl]
    linarith only [(gain_bounds hd (R.cmd z).2).1]
  linarith only [hw,hb,gap_nonneg hd (R.cmd z) z,he]

def fee (d : ℝ) (b : Bool) : ℝ := if b then max (-d) 0 else max d 0

theorem gap_exact {a : Cmd} {z : Bool} (h : a.1 = z) (d : ℝ) :
    gap d a z = 3/128 * fee d a.2 := by
  rw [gap,branch,hit,ite_eq_left h.symm,best,gain,fee]
  cases a.2 <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · ring
  rcases le_total d 0 with h'|h'
  · rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
    ring
  rw [max_eq_left h',max_eq_right (neg_nonpos.mpr h')]
  ring

theorem exact_formula (hc : correct R) (d : ℝ) :
    excess d R false = 0 ∧ excess d R true =
    3/256 * (fee d (R.cmd false).2 + fee d (R.cmd true).2) := by
  constructor <;> rw [gap_sum] <;> unfold sum₂ <;>
    simp only [cell,hc.2,bit,Bool.false_eq_true,ite_false,ite_true,gap_exact (hc.1 _)] <;> ring

def completeRow (mode : Bool → Bool) : Row where
  cmd z := (z,mode z)
  out z y q := bit q z y

theorem complete_correct (mode : Bool → Bool) : correct (completeRow mode) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem optimum_benchmark (d : ℝ) :
    ∃ R : Row, ∀ q, excess d R q = 0 := by
  refine ⟨completeRow (fun _ => decide (0≤d)),?_⟩
  have hh := exact_formula (complete_correct (fun _ => decide (0≤d))) d
  intro q
  cases q
  · exact hh.1
  rw [hh.2]
  by_cases h : 0 ≤ d
  · simp [completeRow,fee,h]
  simp [completeRow, fee,h,(lt_of_not_ge h).le]

theorem feedback_strict (hd : mild d) (R : Row)
    (hf : (R.cmd false).1 = (R.cmd true).1) : 1/16 ≤ excess d R true := by
  have h : ∃ z, (R.cmd z).1 ≠ z := by
    by_cases h : (R.cmd false).1 = false
    · exact ⟨true,by rw [←hf,h]; decide⟩
    exact ⟨false,h⟩
  obtain ⟨z,hz⟩ := h
  linarith only [split_gap hd R z, gap_wrong hd hz]

end Twin
