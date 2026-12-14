import Trace
import Mathlib.Data.Fintype.Pi

/-!
Block boundary recursion for two analytical delay rings. Binary histories
are latest first. The predicate below is evaluated on ALL finite histories;
the online controller does not have reverse access: it must update one label.
We use blocks of length n+1, so n can be zero.
-/
noncomputable section
namespace Twin
namespace Ring

open Trace
abbrev Word := Hist Unit
abbrev Block (n : ℕ) := Fin (n+1) → Bool

def letter (b : Bool) : Option Unit := if b then some () else none

def mark (w : Word) (i : ℕ) := (w[i]?.getD none).isSome

def sgn (b : Bool) : ℝ := if b then 1 else -1

def combine (now b : Bool) (x : ℝ) :=
  if now then sgn b * (1+x) / 2 else (sgn b + x) / 2

def pulse (now : Bool) (n : ℕ) (w : Word) : ℝ :=
  if n < w.length then
    combine now (mark w (if now then 0 else n)) (pulse now n (w.drop (n+1)))
  else 0
termination_by w.length
decreasing_by simp; omega

def signal (now : Bool) (n : ℕ) (q : ℝ) (w : Word) := q * pulse now n w

theorem combine_bounds (now b : Bool) {x : ℝ} (h : mild x) :
    mild (combine now b x) ∧ fee (combine now b x) b = 0 := by
  cases now <;> cases b <;> norm_num [combine,sgn,mild,fee] <;>
    constructor <;> first
    | constructor <;> linarith only [h.1,h.2]
    | linarith only [h.1,h.2]

theorem pulse_ok (now : Bool) (n : ℕ) (w : Word) :
    mild (pulse now n w) ∧ fee (pulse now n w) (mark w (if now then 0 else n)) = 0 := by
  rw [pulse]
  split
  · exact combine_bounds _ _ (pulse_ok now n (w.drop (n+1))).1
  norm_num [mild,fee]
termination_by w.length
decreasing_by simp; omega

variable {q e : ℝ} {n : ℕ} {now : Bool} {M K L : Type}

theorem scaled (hq : 0 ≤ q) (hle : q ≤ 1) (w : Word) :
    mild (signal now n q w) ∧
    fee (signal now n q w) (mark w (if now then 0 else n)) = 0 := by
  obtain ⟨h,hfee⟩ := pulse_ok now n w
  unfold signal
  constructor
  · constructor
    · linarith only [mul_le_mul_of_nonneg_left h.1 hq,hle]
    linarith only [mul_le_mul_of_nonneg_left h.2 hq,hle]
  cases hb : mark w (if now then 0 else n) <;>
    rw [hb] at hfee <;> simp only [fee,ite_true,ite_false,Bool.false_eq_true] at hfee ⊢
  · exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hq ((le_max_left _ _).trans_eq hfee))
  rw [←mul_neg]
  exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hq ((le_max_left _ _).trans_eq hfee))

def reg (n : ℕ) : SignWriter Unit (Block n) where
  init _ := false
  step f a i := if i.val = 0 then a.isSome else f ⟨i.val-1,by omega⟩
  bit f := f ⟨n,by omega⟩

def one : SignWriter Unit Bool where
  init := false
  step _ a := a.isSome
  bit x := x

theorem reg_mark (n : ℕ) (w : Word) (i : Fin (n+1)) : (reg n).run w i = mark w i.val := by
  induction w generalizing i with
  | nil => simp [SignWriter.run,reg,mark]
  | cons a w ih =>
    rw [SignWriter.run]
    rcases i with ⟨_|i,hi⟩
    · rfl
    simp only [reg, Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    exact ih ⟨i,by omega⟩

theorem one_mark (w : Word) : one.run w = mark w 0 := by cases w <;> rfl

def word {n : ℕ} (d : Block n) : Word := List.ofFn (fun i => letter (d i))

theorem word_length (d : Block n) : (word d).length = n+1 := by simp [word]

theorem word_mark (d : Block n) (i : Fin (n+1)) : mark (word d) i.val = d i := by
  have hi : i.val < (word d).length := by rw [word_length]; omega
  rw [mark,List.getElem?_eq_getElem hi]
  simp only [word,List.getElem_ofFn, Option.getD_some]
  cases h : d i <;> rfl

def ext (i : Fin (n+1)) : Word := List.replicate (n-i.val) none

theorem at_edge (d : Block n) (i : Fin (n+1)) :
    mark (ext i ++ word d) n = d i := by
  have hc : (ext i).length = n-i.val := by simp [ext]
  have hi : (ext i).length ≤ n := by omega
  unfold mark
  rw [List.getElem?_append_right hi, hc,show n-(n-i.val) = i.val by omega]
  exact word_mark d i

theorem short (w : Word) (h : w.length ≤ n) : pulse now n w = 0 := by
  rw [pulse,ite_eq_right (not_lt.mpr h)]

theorem first_lap (w : Word) (hl : n < w.length) (hu : w.length ≤ 2*n+1) :
    signal now n q w = q * (sgn (mark w (if now then 0 else n))/2) := by
  rw [signal,pulse,ite_eq_left hl,short _ (by simp; omega)]
  cases now <;> simp [combine]

theorem edge (d : Block n) (i : Fin (n+1)) :
    signal false n q (ext i ++ word d) = q*(sgn (d i)/2) := by
  have hlen : (ext i ++ word d).length = n-i.val + (n+1) := by
    rw [List.length_append,word_length]; simp [ext]
  rw [first_lap _ (by omega) (by omega)]
  simp only [Bool.false_eq_true,ite_false,at_edge]

theorem instant (b : Bool) :
    signal true n q (word (fun _ : Fin (n+1) => b)) = q * (sgn b / 2) := by
  rw [first_lap _ (by rw [word_length]; omega) (by rw [word_length]; omega)]
  exact congrArg (fun a => q * (sgn a / 2)) (word_mark (fun _ : Fin (n+1) => b) ⟨0,by omega⟩)

theorem face (h : e < 3/512*q) (b : Bool) : need (q*(sgn b/2)) e b := by
  cases b <;> norm_num [need,sgn] <;> linarith only [h]

theorem lag_exact [Fintype M] [Fintype K] [Fintype L] (n : ℕ)
    (hq : 0 ≤ q) (hl : q ≤ 1) (hz : 0 ≤ e) (he : e < 3/512*q) :
    fits (signal false n q) M K L e ↔
      2^(n+1) ≤ Fintype.card M ∧ 4 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L := by
  have hc : Fintype.card (Block n) = 2^(n+1) := by simp [Block]
  rw [←hc]
  refine exact_resources (fun w => (scaled hq hl w).1) (by linarith only [hl,he]) hz (reg n)
    ?_ ?_ (word (n:=n)) ?_
  · intro w
    change fee _ ((reg n).run w ⟨n,by omega⟩) = 0
    rw [reg_mark]
    exact (scaled (now:=false) (n:=n) hq hl w).2
  · intro b
    let i : Fin (n+1) := ⟨n,by omega⟩
    refine ⟨ext i ++ word (fun _ : Fin (n+1) => b),?_⟩
    rw [edge]
    exact face he b
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  have ht : y i = !(x i) := by cases hx : x i <;> cases hy : y i <;> simp_all
  refine ⟨ext i,x i,?_⟩
  rw [edge,edge,ht]
  exact ⟨face he _,face he _⟩

theorem now_exact [Fintype M] [Fintype K] [Fintype L] (n : ℕ)
    (hq : 0 ≤ q) (hl : q ≤ 1) (hz : 0 ≤ e) (he : e < 3/512*q) :
    fits (signal true n q) M K L e ↔
      2 ≤ Fintype.card M ∧ 4 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L := by
  rw [← Fintype.card_bool]
  refine exact_resources (fun w => (scaled hq hl w).1) (by linarith only [hl,he]) hz one
    ?_ ?_ (fun b => word (fun _ : Fin (n+1) => b)) ?_
  · intro w
    change fee _ (one.run w) = 0
    rw [one_mark]
    exact (scaled (now:=true) (n:=n) hq hl w).2
  · intro b
    refine ⟨word (fun _ : Fin (n+1) => b),?_⟩
    rw [instant]
    exact face he _
  intro x y hxy
  have h : y = !x := by cases x <;> cases y <;> simp_all
  refine ⟨[],x,?_⟩
  rw [List.nil_append,List.nil_append,instant,instant,h]
  exact ⟨face he _,face he _⟩

end Ring
end Twin
