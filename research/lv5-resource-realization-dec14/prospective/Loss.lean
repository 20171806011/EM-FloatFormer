import Cube

/- Quadratic loss over a transcript cell of arbitrary width. All
   sums use the counting measure, not a normalized empirical fit. -/
namespace Cut
set_option maxHeartbeats 3000000
variable {α : Type}

def rs : List α → (α → Rat) → Rat
  | [],_ => 0
  | x::xs,f => f x + rs xs f

theorem rsPlus (xs : List α) (f g : α → Rat) :
    rs xs (fun x => f x + g x) = rs xs f + rs xs g := by
  induction xs with
  | nil => simp [rs] <;> grind
  | cons x xs ih => simp only [rs,ih]; grind

theorem rsMinus (xs : List α) (f g : α → Rat) :
    rs xs (fun x => f x - g x) = rs xs f - rs xs g := by
  induction xs with
  | nil => simp [rs] <;> grind
  | cons x xs ih => simp only [rs,ih]; grind

theorem rsScale (xs : List α) (c : Rat) (f : α → Rat) :
    rs xs (fun x => c * f x) = c * rs xs f := by
  induction xs with
  | nil => simp [rs] <;> grind
  | cons x xs ih => simp only [rs,ih]; grind

theorem rsScaleR (xs : List α) (c : Rat) (f : α → Rat) :
    rs xs (fun x => f x * c) = rs xs f * c := by
  induction xs with
  | nil => simp [rs] <;> grind
  | cons x xs ih => simp only [rs,ih]; grind

theorem rsConst (xs : List α) (c : Rat) :
    rs xs (fun _ => c) = (xs.length:Rat)*c := by
  induction xs with
  | nil => simp [rs] <;> grind
  | cons x xs ih =>
    simp only [rs,ih,List.length_cons,Rat.natCast_add]; grind

theorem rsNat (xs : List α) (f : α → Nat) :
    rs xs (fun x => (f x:Rat)) = (total xs f:Rat) := by
  induction xs <;> simp_all [rs,total,Rat.natCast_add]

theorem rsMono (xs : List α) (f g : α → Rat) (h : ∀ x ∈ xs, f x ≤ g x) :
    rs xs f ≤ rs xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hh := h x (by simp)
    have hx := ih (fun y hy => h y (by simp [hy]))
    simp only [rs]; grind

theorem sqNonneg (x : Rat) : 0 ≤ x*x := by
  rcases (show x ≤ 0 ∨ 0 ≤ x from Rat.le_total) with h|h
  · have : 0 ≤ -x := by grind
    have hh := Rat.mul_nonneg this this
    grind
  · exact Rat.mul_nonneg h h

theorem scalarVar (xs : List α) (f : α → Rat) :
    rs xs (fun x => rs xs (fun y => (f x-f y)*(f x-f y))) =
       2 * (xs.length:Rat) * rs xs (fun x => f x*f x) - 2 * rs xs f * rs xs f := by
  have hi (u : Rat) : rs xs (fun y => (u-f y)*(u-f y)) =
      (xs.length:Rat)*(u*u) + rs xs (fun y => f y*f y) - 2*u*rs xs f := by
    have hx : (fun y => (u-f y)*(u-f y)) = (fun y => u*u + f y*f y - 2*u*f y) := by
      funext y; grind
    rw [hx,rsMinus,rsPlus,rsConst,rsScale]
  simp only [hi]
  rw [rsMinus,rsPlus,rsScale,rsConst,rsScaleR,rsScale]
  grind

abbrev Form := Word → Rat

def cost : List Form → Word → Rat
  | [],_ => 0
  | f::fs,x => f x*f x + cost fs x

def spread : List Form → Word → Word → Rat
  | [],_,_ => 0
  | f::fs,x,y => (f x-f y)*(f x-f y) + spread fs x y

theorem vectorVar (xs : List Word) (fs : List Form) :
    rs xs (fun x => rs xs (spread fs x)) ≤ 2*(xs.length:Rat)*rs xs (cost fs) := by
  induction fs with
  | nil =>
    have e : cost [] = fun _ => 0 := rfl
    have g (x : Word) : spread [] x = fun _ => 0 := rfl
    simp [e,g,rsConst]
  | cons f fs ih =>
    have e : cost (f::fs) = fun x => f x*f x + cost fs x := rfl
    have g (x : Word) : spread (f::fs) x =
        fun y => (f x-f y)*(f x-f y)+spread fs x y := rfl
    simp only [e,g,rsPlus]
    rw [scalarVar]
    have hh := sqNonneg (rs xs f)
    grind

def separates (xs : List Word) (fs : List Form) (c : Rat) :=
    ∀ x ∈ xs, ∀ y ∈ xs, 4*c*c*(dist x y:Rat) ≤ spread fs x y

theorem energy (xs : List Word) (fs : List Form) (c : Rat)
    (hs : separates xs fs c) :
    4*c*c*(sumD xs xs:Rat) ≤ 2*(xs.length:Rat)*rs xs (cost fs) := by
  have hm := rsMono xs (fun x => rs xs (fun y => 4*c*c*(dist x y:Rat)))
     (fun x => rs xs (spread fs x)) (fun x hx => rsMono _ _ _ (hs x hx))
  simp only [rsScale,rsNat] at hm
  exact Rat.le_trans hm (vectorVar xs fs)

structure Cell (w : Nat) (c : Rat) where
  even : List Word
  odd : List Word
  ne : even.Nodup
  no : odd.Nodup
  he : homogeneous even w
  ho : homogeneous odd w
  pe : shades even false
  po : shades odd true
  fs : List Form
  sep : separates (even++odd) fs c

variable {w : Nat} {c : Rat}
def Cell.rows (r : Cell w c) := r.even++r.odd
def Cell.n (r : Cell w c) := r.rows.length
def Cell.loss (r : Cell w c) := rs r.rows (cost r.fs)

theorem cellLower (r : Cell w c) :
    2*c*c*(r.n:Rat) ≤ r.loss+2*c*c ∧ 4*c*c*(r.n:Rat) ≤ r.loss+8*c*c := by
  have hd : r.n*r.n ≤ sumD r.rows r.rows + r.n ∧
      2*(r.n*r.n) ≤ sumD r.rows r.rows + 4*r.n :=
    twoLines r.even r.odd w r.ne r.no r.he r.ho r.pe r.po
  have he : 4*c*c*(sumD r.rows r.rows:Rat) ≤ 2*(r.n:Rat)*r.loss :=
    energy r.rows r.fs c r.sep
  have h1 := Rat.natCast_le_natCast.mpr hd.1
  have h2 := Rat.natCast_le_natCast.mpr hd.2
  simp only [Rat.natCast_add,Rat.natCast_mul] at h1 h2
  have hc := sqNonneg c
  rcases Nat.eq_zero_or_pos r.n with hz|hz
  · have hh : r.rows = [] := List.length_eq_zero_iff.mp hz
    unfold Cell.loss; rw [hh,hz,rs]; grind
  · have ha := Rat.mul_le_mul_of_nonneg_left h1 hc
    have hb := Rat.mul_le_mul_of_nonneg_left h2 hc
    have hn : 0 < (r.n:Rat) := Rat.natCast_pos.mpr hz
    constructor <;> apply Rat.le_of_mul_le_mul_left _ hn <;> grind

def rowsN (cells : List (Cell w c)) := total cells Cell.n
def losses (cells : List (Cell w c)) := rs cells Cell.loss

theorem aggregate (cells : List (Cell w c)) :
    2*c*c*(rowsN cells:Rat) ≤ losses cells + 2*c*c*(cells.length:Rat)
    ∧ 4*c*c*(rowsN cells:Rat) ≤ losses cells + 8*c*c*(cells.length:Rat) := by
  induction cells with
  | nil => simp [rowsN,losses,total,rs] <;> grind
  | cons r cells ih =>
    have hh := cellLower r
    unfold rowsN losses at *
    simp only [total,rs,List.length_cons,Rat.natCast_add]
    grind

theorem causalFloor (cells : List (Cell w c)) (d : Nat)
    (hcap : cells.length * 2^d ≤ rowsN cells) :
    let s := (2^d:Nat)
    2*c*c*(rowsN cells:Rat)*s ≤ losses cells*s + 2*c*c*(rowsN cells:Rat)
    ∧ 4*c*c*(rowsN cells:Rat)*s ≤ losses cells*s + 8*c*c*(rowsN cells:Rat) := by
  have hh := Rat.natCast_le_natCast.mpr hcap
  rw [Rat.natCast_mul] at hh
  have ht := Rat.mul_le_mul_of_nonneg_left hh (sqNonneg c)
  have hn := Rat.natCast_nonneg (a:=2^d)
  have h1 := Rat.mul_le_mul_of_nonneg_right (aggregate cells).1 hn
  have h2 := Rat.mul_le_mul_of_nonneg_right (aggregate cells).2 hn
  dsimp; grind

theorem exactThree (cells : List (Cell w c)) (d : Nat) (hd : 1 ≤ d ∧ d ≤ 3)
    (hcap : cells.length * 2^d ≤ rowsN cells) :
    (d:Rat)*c*c*(rowsN cells:Rat) ≤ losses cells := by
  have h := causalFloor cells d hcap
  have hs : d=1 ∨ d=2 ∨ d=3 := by omega
  rcases hs with he|he|he <;> subst d <;> simp at * <;> grind

end Cut
