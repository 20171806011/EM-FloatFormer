import Std

namespace CacheReadCompute

def affine (a b c x y : Int) := a*x + b*y + c

theorem affine_square_identity (a b c : Int) :
    affine a b c 0 0 + affine a b c 1 1 =
      affine a b c 0 1 + affine a b c 1 0 := by
  simp [affine]
  omega

theorem cannot_output_xor (a b c : Int)
    (h00 : affine a b c 0 0 = 0) (h01 : affine a b c 0 1 = 1)
    (h10 : affine a b c 1 0 = 1) (h11 : affine a b c 1 1 = 0) : False := by
  have h := affine_square_identity a b c
  omega

theorem cannot_threshold_xor (a b c : Int)
    (h00 : affine a b c 0 0 ≤ 0) (h01 : 0 < affine a b c 0 1)
    (h10 : 0 < affine a b c 1 0) (h11 : affine a b c 1 1 ≤ 0) : False := by
  have h := affine_square_identity a b c
  omega

def left (k : Fin 4) : Bool := k.val ≥ 2
def right (k : Fin 4) : Bool := k.val % 2 = 1
def bxor (k : Fin 4) : Bool := left k != right k
def intBit (v : Bool) : Int := if v then 1 else 0
def selected (useLeft : Bool) (k : Fin 4) := if useLeft then left k else right k
def readGuess (useLeft a b : Bool) (k : Fin 4) := if selected useLeft k then b else a

theorem one_read_agrees_at_most_two :
    ∀ u a b : Bool, ∀ i j k : Fin 4,
      i ≠ j → i ≠ k → j ≠ k →
      readGuess u a b i = bxor i →
      readGuess u a b j = bxor j →
      readGuess u a b k = bxor k → False := by decide

def patch (corner : Fin 4) (x y : Int) : Int :=
  match corner.val with
  | 0 => 2-x-y
  | 1 => x-y
  | 2 => y-x
  | _ => x+y

theorem affine_patch_covers_three :
    ∀ missing corner : Fin 4, missing ≠ corner →
      patch missing (intBit (left corner)) (intBit (right corner)) = intBit (bxor corner) := by decide

theorem affine_patch_wrong_at_missing :
    ∀ c : Fin 4,
      patch c (intBit (left c)) (intBit (right c)) ≠ intBit (bxor c) := by decide

theorem two_reads_product_exact :
    ∀ corner : Fin 4,
      intBit (left corner) + intBit (right corner) -
      2 * intBit (left corner) * intBit (right corner) = intBit (bxor corner) := by decide

def rectangle : List (List (Fin 4)) → List (List (Fin 4))
  | [] => [[]]
  | choices :: rest => choices.flatMap fun a => (rectangle rest).map (List.cons a)

theorem flat_choices_length {α β : Type} (choices : List α) (rest : List β)
    (prepend : α → β → β) :
    (choices.flatMap fun a => rest.map (prepend a)).length = choices.length * rest.length := by
  induction choices with
  | nil => simp
  | cons a tail ih =>
    simp [ih, Nat.succ_mul, Nat.add_comm]

theorem rectangle_length_bound (s : Nat) (ls : List (List (Fin 4)))
    (h : ∀ x ∈ ls, x.length ≤ s) :
    (rectangle ls).length ≤ s ^ ls.length := by
  induction ls with
  | nil => simp [rectangle]
  | cons x tail ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hlen := flat_choices_length x (rectangle tail) List.cons
    change ((x.flatMap fun a => (rectangle tail).map (List.cons a)).length) ≤ s ^ (x::tail).length
    rw [hlen, List.length_cons, Nat.pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul hx ht

#print axioms rectangle_length_bound
#print axioms affine_square_identity
#print axioms cannot_output_xor
#print axioms cannot_threshold_xor
#print axioms one_read_agrees_at_most_two
#print axioms affine_patch_covers_three
#print axioms affine_patch_wrong_at_missing
#print axioms two_reads_product_exact
end CacheReadCompute
