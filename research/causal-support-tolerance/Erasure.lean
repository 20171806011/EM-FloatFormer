import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace Erasure
open scoped Classical
open Finset

abbrev Word (d : ℕ) := Fin d → Bool
abbrev Rows (m r : ℕ) := Fin m → Word r
abbrev Story (m r d : ℕ) := Word d × Word m × Rows m r
abbrev Answer (d : ℕ) := Fin d → Option Bool

variable {d r m N k q : ℕ}

def missing (a : Answer d) := univ.filter (fun j => a j = none)
def honest (a : Answer d) (x : Word d) :=
  ∀ i z, a i = some z → x i = z

theorem honest_same {a : Answer d} {x y : Word d}
    (hx : honest a x) (hy : honest a y) {i : Fin d} (hi : i ∉ missing a) :
    x i = y i := by
  cases e : a i with
  | none => exact False.elim (hi (by simp [missing,e]))
  | some z => exact (hx i z e).trans (hy i z e).symm

-- An outside signature together with q auxiliaries separates all rows.
-- Obtained in the text by choosing a basis in the shortened row code.
def LocalLift (g : Word r → Word d) (k q : ℕ) :=
  ∀ E : Finset (Fin d), E.card ≤ k →
    ∃ extra : Word r → Word q, ∀ x y, extra x = extra y →
      (∀ i, i ∉ E → g x i = g y i) → x = y

theorem story_count (d m r : ℕ) :
    Fintype.card (Story m r d) = 2^(d+m+r*m) := by
  simp only [Story,Rows,Word,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,← Nat.pow_mul,← Nat.pow_add,Nat.add_assoc]

-- No common erasure mask across rows or different histories is assumed.
theorem terminal_count {g : Word r → Word d} (lift : LocalLift g k q)
    (enc : Story m r d → Fin N) (base : Fin N → Word d × Word m)
    (report : Fin N → Fin m → Answer d)
    (bound : ∀ n i, (missing (report n i)).card ≤ k)
    (decoder : ∀ s, base (enc s) = (s.1,s.2.1))
    (valid : ∀ s i, honest (report (enc s) i) (g (s.2.2 i))) :
    2^(d+m+r*m) ≤ N * 2^(q*m) := by
  let e := fun n i => lift (missing (report n i)) (bound n i)
  let aux := fun s : Story m r d => fun i => Classical.choose
      (e (enc s) i) (s.2.2 i)
  let combined := fun s : Story m r d => (enc s,aux s)
  have inj : Function.Injective combined := by
    intro s t eq
    have w : enc s = enc t := congrArg Prod.fst eq
    have data : (s.1,s.2.1) = (t.1,t.2.1) := by rw [←decoder,←decoder,w]
    have a : s.1=t.1 := congrArg (fun z : Word d × Word m => z.1) data
    have c : s.2.1=t.2.1 := congrArg (fun z : Word d × Word m => z.2) data
    refine Prod.ext a (Prod.ext c ?_)
    funext i
    apply Classical.choose_spec (e (enc s) i) (s.2.2 i) (t.2.2 i)
    · have z : aux s i = aux t i := congrFun (congrArg Prod.snd eq) i
      dsimp only [aux] at z
      rw [← w] at z
      exact z
    intro j hj
    have ht := valid t i
    rw [←w] at ht
    exact honest_same (valid s i) ht hj
  have c := Fintype.card_le_of_injective combined inj
  rw [story_count] at c
  simpa only [Fintype.card_prod,Fintype.card_fun,Word,Fintype.card_bool,
    Fintype.card_fin,← Nat.pow_mul] using c

theorem terminal_bits {b : ℕ}
    (bound : 2^(d+m+r*m) ≤ (2:ℕ)^b * 2^(q*m)) : d+m+r*m ≤ b+q*m := by
  rw [← Nat.pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at bound
  exact bound

theorem short_enough {s i : ℕ} (pre : i<s)
    (small : s + q*m ≤ d+m+1) : r*m+i+q*m ≤ d+m+r*m := by omega

-- Whole support queries can use a common set of erasures even though
-- distinct row masks are allowed in the converse.
def combine (a c : Word d) := fun j => a j ^^ c j
def eraseAt (E : Finset (Fin d)) (x : Word d) : Answer d :=
  fun i => if i ∈ E then none else some (x i)

theorem exact_mask (E : Finset (Fin d)) (x : Word d) :
    missing (eraseAt E x) = E := by
  ext i; by_cases v : i ∈ E <;> simp [missing,eraseAt,v]

theorem exact_known (E : Finset (Fin d)) (x y : Word d)
    (same : ∀ j, j ∉ E → x j = y j) :
    honest (eraseAt E x) y := by
  intro i z h
  by_cases v : i ∈ E
  · simp [eraseAt,v] at h
  simp [eraseAt,v] at h
  exact (same i v).symm.trans h

-- Sum of arbitrary selected rows, with a query offset, outside one mask.
def addRows : List (Word d) → Word d → Word d
  | [], z => z
  | x::xs, z => combine x (addRows xs z)

theorem report_combination (E : Finset (Fin d))
    {xs ys : List (Word d)}
    (agree : List.Forall₂ (fun x y => ∀ i, i ∉ E → x i = y i) xs ys)
    (off : Word d) :
    honest (eraseAt E (addRows xs off)) (addRows ys off) := by
  apply exact_known
  intro j h
  induction agree with
  | nil => rfl
  | cons a _ ih => simp only [addRows,combine,a j h,ih]

-- Pricing in units of 1/1500. Unknown coordinates, not numerical error.
def loss (abstain : Bool) (others : ℕ) := (if abstain then 1485 else 0)+others

theorem single_priority (abstain : Bool) (others budget : ℕ)
    (n : others ≤ 15) (lo : 15 ≤ budget) (hi : budget < 1485) :
    loss abstain others ≤ budget ↔ abstain = false := by
  cases abstain <;> simp [loss] <;> omega

theorem demanded {a : Answer d} {x y : Word d} {j : Fin d}
    (hx : honest a x) (hy : honest a y) (others budget : ℕ)
    (n : others ≤ 15) (lo : 15 ≤ budget) (hi : budget < 1485)
    (paid : loss (decide (j ∈ missing a)) others ≤ budget) : x j = y j := by
  have z := (single_priority _ _ _ n lo hi).mp paid
  exact honest_same hx hy (by simpa using z)

-- In the actual inventory, if two selected columns span both
-- candidates 15 and 48 then they are precisely those two.
def cols := [24,5,10,11,13,9,14,15,6,7,17,33,49,16,32,48]
def plane (x y : ℕ) := [0,x,y,x ^^^ y]

set_option maxHeartbeats 750000 in
theorem required_pair :
    cols.all (fun x => cols.all (fun y => decide
      ((15 ∈ plane x y ∧ 48 ∈ plane x y) →
        ((x=15 ∧ y=48) ∨ (x=48 ∧ y=15))))) = true := by decide

-- Every possible three-space containing both has at most four selected columns.
def added (g : ℕ) := plane 15 48 ++ (plane 15 48).map (fun x => x ^^^ g)

set_option maxHeartbeats 750000 in
theorem too_few :
    cols.all (fun x => decide
      ((cols.filter (fun y => decide (y ∈ added x))).length ≤ 4)) = true := by decide

-- Finite physical profiles. The effective ranks are supplied by the geometric
-- argument and the independent matrix calculations, not inferred from a trace.
def size (i j h : ℕ) := 2^(3*h+i-(6-h)) * (2^j+(2^(6-h)-1)*8)

theorem two_remaining (j h : ℕ) (lo : 2 ≤ h) (hi : h ≤ 6) :
    7929856 ≤ size 14 j h := by
  have p : 1 ≤ 2^j := Nat.pow_pos (by decide)
  have mono : size 14 0 h ≤ size 14 j h := Nat.mul_le_mul_left _ (Nat.add_le_add_right p _)
  apply le_trans _ mono
  have tab : ∀ u : Fin 7, 2≤u.val → 7929856 ≤ size 14 0 u.val := by decide
  exact tab ⟨h,by omega⟩ lo

theorem third_direction (j h : ℕ) (lo : 3 ≤ h) (hi : h ≤ 6) :
    59768832 ≤ size 14 j h := by
  have p : 1 ≤ 2^j := Nat.pow_pos (by decide)
  have mono : size 14 0 h ≤ size 14 j h := Nat.mul_le_mul_left _ (Nat.add_le_add_right p _)
  apply le_trans _ mono
  have tab : ∀ u : Fin 7, 3≤u.val → 59768832 ≤ size 14 0 u.val := by decide
  exact tab ⟨h,by omega⟩ lo

theorem five_remaining (j h : ℕ) (lo : 4 ≤ h) (hi : h ≤ 6) :
    52428800 ≤ size 11 j h := by
  have p : 1 ≤ 2^j := Nat.pow_pos (by decide)
  have mono : size 11 0 h ≤ size 11 j h := Nat.mul_le_mul_left _ (Nat.add_le_add_right p _)
  apply le_trans _ mono
  have tab : ∀ u : Fin 7, 4≤u.val → 52428800 ≤ size 11 0 u.val := by decide
  exact tab ⟨h,by omega⟩ lo

theorem conditional_obstruction {x y u v j l W : ℕ}
    (hx : 2≤x ∧ x≤6) (hy : 2≤y ∧ y≤6) (hu : u≤6) (hv : v≤6)
    (geometry : 3≤x ∨ 3≤y ∨ (4≤u ∧ 4≤v))
    (p14 : size 14 j x + size 14 j y ≤ 2*W)
    (p11 : size 11 l u + size 11 l v ≤ 2*W) :
    33849344 ≤ W ∧ 2^25 < W := by
  have f := two_remaining j x hx.1 hx.2
  have g := two_remaining j y hy.1 hy.2
  rcases geometry with x3 | y3 | ⟨u4,v4⟩
  · have a := third_direction j x x3 hx.2
    omega
  · have a := third_direction j y y3 hy.2
    omega
  have a := five_remaining l u u4 hu
  have b := five_remaining l v v4 hv
  omega

def hA (t : ℕ) := if t<5 then 6 else if t<7 then 5 else if t<11 then 4 else
  if t<13 then 3 else if t<15 then 2 else 1
def hB (t : ℕ) := if t<5 then 6 else if t<8 then 5 else if t<10 then 4 else
  if t<13 then 3 else if t<15 then 2 else 1
def hC (p : Bool) (t : ℕ) := if t<5 then 6 else if t<8 then 5 else if t<12 then 4 else
  if t=12 then 3 else if t<15 then (if p then 2 else 3) else if t=15 then 2 else 1

def normal (h : ℕ → ℕ) (t : ℕ) := size (min t 16) (t-16) (h t)
def early (t : ℕ) :=
  let i := if t<6 then t else min (t-1) 16
  size i (t-i) (hB i)
def constant (t : ℕ) := (normal hB t+early t)/2
def switched (t : ℕ) := (normal hA t+normal hB t)/2
def fixed (t : ℕ) := (normal (hC false) t+normal (hC true) t)/2

theorem profiles :
    (List.range 20).all (fun t => decide (
      constant t ≤ 14680064 ∧ switched t ≤ 14974976 ∧ fixed t ≤ 52428800 ∧
      normal hB t ≤ 18874368 ∧ normal hA t ≤ 2^25 ∧ early t ≤ 2^25 ∧
      normal hA t % 2 = 0 ∧ normal hB t % 2 = 0 ∧ early t % 2 = 0)) = true ∧
    constant 7 = 14680064 ∧ switched 10 = 14974976 ∧ fixed 11 = 52428800 ∧
    normal hB 7 = 18874368 := by decide

theorem caps :
    14680064 ≤ 2^24 ∧ 14974976 ≤ 2^24 ∧ 18874368 ≤ 2^25 ∧
    52428800 ≤ 2^26 ∧ 2^23 < 9437184 := by decide

theorem receipt_count :
    8*(2048*8 + 63488*64) = 32636928 ∧ 2^24 < (32636928:ℕ) ∧
    32636928 ≤ 2^25 ∧ 16+3+3+3=(25:ℕ) := by decide

def hidden (k : ℕ) := if k<4 then 0 else if k<7 then 1 else if k<10 then 2 else
  if k<13 then 3 else if k<15 then 4 else if k<16 then 5 else 6

theorem unweighted :
    (List.range 17).all (fun j => decide
      ((max (37-3*hidden j) 25 - max (37-3*hidden j) 24) =
       (if 15≤j then 1 else 0))) = true := by decide

end Erasure
end
#print axioms Erasure.honest_same
#print axioms Erasure.story_count
#print axioms Erasure.terminal_count
#print axioms Erasure.terminal_bits
#print axioms Erasure.short_enough
#print axioms Erasure.exact_mask
#print axioms Erasure.exact_known
#print axioms Erasure.report_combination
#print axioms Erasure.single_priority
#print axioms Erasure.demanded
#print axioms Erasure.required_pair
#print axioms Erasure.too_few
#print axioms Erasure.two_remaining
#print axioms Erasure.third_direction
#print axioms Erasure.five_remaining
#print axioms Erasure.conditional_obstruction
#print axioms Erasure.profiles
#print axioms Erasure.caps
#print axioms Erasure.receipt_count
#print axioms Erasure.unweighted
