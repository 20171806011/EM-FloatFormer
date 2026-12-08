import Std

namespace MultiRead

inductive Tree where
  | leaf (a : Bool)
  | read (i : Nat) (lo hi : Tree)

def depth : Tree → Nat
  | .leaf _ => 0
  | .read _ lo hi => max (depth lo) (depth hi) + 1

def eval (x : Nat → Bool) : Tree → Bool
  | .leaf a => a
  | .read i lo hi => if x i then eval x hi else eval x lo

abbrev Literal := Nat × Bool

def accepts (x : Nat → Bool) (p : List Literal) : Bool :=
  p.all (fun l => x l.1 == l.2)

theorem accepts_cons (x : Nat → Bool) (l : Literal) (p : List Literal) :
    accepts x (l :: p) = ((x l.1 == l.2) && accepts x p) := rfl

theorem any_none {α : Type} (xs : List α) : xs.any (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem filter_none {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

def terms : Tree → List (List Literal)
  | .leaf true => [[]]
  | .leaf false => []
  | .read i lo hi =>
    (terms lo).map (fun p => (i,false)::p) ++
    (terms hi).map (fun p => (i,true)::p)

theorem terms_bounded (t : Tree) (p : List Literal) (h : p ∈ terms t) :
    p.length ≤ depth t := by
  induction t generalizing p with
  | leaf a => cases a <;> simp_all [terms, depth]
  | read i lo hi hlo hhi =>
    simp [terms] at h
    rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact Nat.succ_le_succ (Nat.le_trans (hlo q hq) (Nat.le_max_left ..))
    · exact Nat.succ_le_succ (Nat.le_trans (hhi q hq) (Nat.le_max_right ..))

theorem terms_eval (t : Tree) (x : Nat → Bool) :
    (terms t).any (accepts x) = eval x t := by
  induction t with
  | leaf a => cases a <;> rfl
  | read i lo hi hlo hhi =>
    cases h : x i <;>
      simp [terms, eval, accepts_cons, any_none, List.any_append, List.any_map, Function.comp_def, h, ← hlo, ← hhi]

theorem split_additive {α : Type} (a b : List α) (p : α → Bool) :
    ((a ++ b).filter p).length = (a.filter p).length + (b.filter p).length := by
  simp

theorem terms_count (t : Tree) (x : Nat → Bool) :
    ((terms t).filter (accepts x)).length = (if eval x t then 1 else 0) := by
  induction t with
  | leaf a => cases a <;> rfl
  | read i lo hi hlo hhi =>
    rw [terms, split_additive, List.filter_map, List.filter_map]
    cases h : x i <;>
      simp [eval, accepts_cons, filter_none, Function.comp_def, h, ← hlo, ← hhi]

def ball2 (n : Nat) : Nat := 1+n+n*(n-1)/2

theorem ball_examples :
    ball2 7 = 29 ∧ ball2 15 = 121 ∧ ball2 31 = 497 ∧ ball2 63 = 2017 := by
  decide

theorem two_read_example_floors :
    2^4 ≤ ball2 7 ∧ ball2 7 < 2^5 ∧
    2^6 ≤ ball2 15 ∧ ball2 15 < 2^7 ∧
    2^8 ≤ ball2 31 ∧ ball2 31 < 2^9 ∧
    2^10 ≤ ball2 63 ∧ ball2 63 < 2^11 := by
  decide

def nearBasis : Array Nat := #[65815,131627,263245,526478,1052785,2105522,4210900,8421608,16783105,33565442,67128580,134254088,268464400,536916512,1073796160,2147543168,18284545,36372482,72155140,143523848,275841040,548536352,1087635520,2162688128,385941760,721551872,1292108800,2382891008,1896878080,2988449792,3560980480,3900735488]

def covered (a b c : Nat) : Nat :=
  18290559 ||| nearBasis[a]! ||| nearBasis[b]! ||| nearBasis[c]! |||
    (1 <<< (a ^^^ b)) ||| (1 <<< (a ^^^ c)) ||| (1 <<< (b ^^^ c))

def extras : List Nat := [3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]

def stdBasis : List Nat := [1,2,4,8,16]

theorem table_matches_basis :
    (List.range 32).all (fun a =>
      nearBasis[a]! == stdBasis.foldl
        (fun acc x => acc ||| (1 <<< (a ^^^ x))) (1 <<< a)) = true := by
  decide

theorem base_and_extras_match :
    (stdBasis.foldl (fun acc x =>
      stdBasis.foldl (fun acc y => acc ||| (1 <<< (x ^^^ y)))
        (acc ||| (1 <<< x))) 1 = 18290559) ∧
    extras = (List.range 32).filter (fun v => v != 0 && !stdBasis.contains v) := by
  decide

def checkFirst (a : Nat) : Bool :=
  let rest := extras.filter (fun x => a < x)
  rest.all (fun b => rest.all (fun c =>
    if b < c then covered a b c != 4294967295 else true))

set_option maxRecDepth 8192 in
theorem first3 : checkFirst 3 = true := by decide
set_option maxRecDepth 8192 in
theorem first5 : checkFirst 5 = true := by decide
set_option maxRecDepth 8192 in
theorem first6 : checkFirst 6 = true := by decide
set_option maxRecDepth 8192 in
theorem first7 : checkFirst 7 = true := by decide
set_option maxRecDepth 8192 in
theorem first9 : checkFirst 9 = true := by decide
set_option maxRecDepth 8192 in
theorem first10 : checkFirst 10 = true := by decide
set_option maxRecDepth 8192 in
theorem first11 : checkFirst 11 = true := by decide
set_option maxRecDepth 8192 in
theorem first12 : checkFirst 12 = true := by decide
set_option maxRecDepth 8192 in
theorem first13 : checkFirst 13 = true := by decide
set_option maxRecDepth 8192 in
theorem first14 : checkFirst 14 = true := by decide
set_option maxRecDepth 8192 in
theorem first15 : checkFirst 15 = true := by decide
set_option maxRecDepth 8192 in
theorem first17 : checkFirst 17 = true := by decide
set_option maxRecDepth 8192 in
theorem first18 : checkFirst 18 = true := by decide
set_option maxRecDepth 8192 in
theorem first19 : checkFirst 19 = true := by decide
set_option maxRecDepth 8192 in
theorem first20 : checkFirst 20 = true := by decide
set_option maxRecDepth 8192 in
theorem first21 : checkFirst 21 = true := by decide
set_option maxRecDepth 8192 in
theorem first22 : checkFirst 22 = true := by decide
set_option maxRecDepth 8192 in
theorem first23 : checkFirst 23 = true := by decide
set_option maxRecDepth 8192 in
theorem first24 : checkFirst 24 = true := by decide
set_option maxRecDepth 8192 in
theorem first25 : checkFirst 25 = true := by decide
set_option maxRecDepth 8192 in
theorem first26 : checkFirst 26 = true := by decide
set_option maxRecDepth 8192 in
theorem first27 : checkFirst 27 = true := by decide
set_option maxRecDepth 8192 in
theorem first28 : checkFirst 28 = true := by decide
set_option maxRecDepth 8192 in
theorem first29 : checkFirst 29 = true := by decide
set_option maxRecDepth 8192 in
theorem first30 : checkFirst 30 = true := by decide
set_option maxRecDepth 8192 in
theorem first31 : checkFirst 31 = true := by decide

set_option maxRecDepth 8192 in
theorem eight_labels_no_full_cover :
    extras.all checkFirst = true := by
  simp [extras, List.all, first3, first5, first6, first7, first9, first10, first11, first12, first13, first14, first15, first17, first18, first19, first20, first21, first22, first23, first24, first25, first26, first27, first28, first29, first30, first31]

theorem eight_label_witness :
    ((List.range 32).filter (fun i => (covered 3 5 30).testBit i)).length = 29 := by
  decide

#print axioms accepts_cons
#print axioms any_none
#print axioms filter_none
#print axioms terms_bounded
#print axioms terms_eval
#print axioms split_additive
#print axioms terms_count
#print axioms ball_examples
#print axioms two_read_example_floors

#print axioms eight_labels_no_full_cover
#print axioms eight_label_witness

#print axioms table_matches_basis
#print axioms base_and_extras_match

end MultiRead
