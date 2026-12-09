import Std

namespace VirtualFresh

def current {I G : Type} (block : I → G) (old : I → Bool) (fresh : G → Bool) (i : I) :
    Bool := Bool.xor (old i) (fresh (block i))

theorem chosen_reports_all_zero {I G : Type}
    (block : I → G) (pilot : G → I) (old : I → Bool)
    (matchPorts : ∀ g, block (pilot g) = g) :
    ∀ g, current block old (fun b => old (pilot b)) (pilot g) = false := by
  intro g
  simp only [current, matchPorts]
  cases old (pilot g) <;> decide

theorem same_observation_if_unread_group {I G : Type}
    (block : I → G) (old : I → Bool) (r r' : G → Bool) (g : G)
    (h : ∀ j, j ≠ g → r j = r' j) (i : I) (hi : block i ≠ g) :
    current block old r i = current block old r' i := by
  simp only [current, h (block i) hi]

theorem fresh_prediction_cancels (base forecast residue : Bool) :
    Bool.xor (Bool.xor base forecast) residue = Bool.xor base (Bool.xor forecast residue) := by
  cases base <;> cases forecast <;> cases residue <;> decide

theorem paired_read_bit_check (forecast residue knownReceipt : Bool)
    (h : knownReceipt = Bool.xor forecast residue) :
      Bool.xor knownReceipt forecast = residue := by
  rw [h]
  cases forecast <;> cases residue <;> decide

def parity {I : Type} (xs : List I) (v : I → Bool) : Bool :=
  match xs with
  | [] => false
  | x::xs => Bool.xor (v x) (parity xs v)

theorem parity_distributes {I : Type} (xs : List I) (a b : I → Bool) :
    parity xs (fun i => Bool.xor (a i) (b i)) =
      Bool.xor (parity xs a) (parity xs b) := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    simp only [parity, ih]
    cases a i <;> cases b i <;> cases parity tail a <;> cases parity tail b <;> decide

theorem parity_reconstruct {I G : Type} (block : I → G) (q p : List I)
    (x : I → Bool) (z : G → Bool)
    (matched : parity q (fun i => z (block i)) = parity p (fun i => z (block i))) :
    parity q (current block x z) =
      Bool.xor (parity p (current block x z)) (Bool.xor (parity q x) (parity p x)) := by
  change parity q (fun i => Bool.xor (x i) (z (block i))) =
    Bool.xor (parity p (fun i => Bool.xor (x i) (z (block i))))
      (Bool.xor (parity q x) (parity p x))
  rw [parity_distributes, parity_distributes, matched]
  cases parity q x <;> cases parity p x <;>
    cases parity p (fun i => z (block i)) <;> decide

theorem invariant_predictor_involutive {I G : Type} (block : I → G)
    (pred : (I → Bool) → G → Bool)
    (stable : ∀ x z, pred (current block x z) = pred x) (x : I → Bool) :
    current block (current block x (pred x)) (pred (current block x (pred x))) = x := by
  rw [stable]
  funext i
  simp only [current]
  cases x i <;> cases pred x (block i) <;> decide

def xvec {I : Type} (x y : I → Bool) : I → Bool := fun i => Bool.xor (x i) (y i)

theorem translate_injective {I : Type} (a x y : I → Bool)
    (h : xvec x a = xvec y a) : x=y := by
  funext i
  have hi := congrFun h i
  simp only [xvec] at hi
  cases hx : x i <;> cases hy : y i <;> cases ha : a i <;> simp_all

theorem shared_difference_collision {I : Type} (a a' b b' : I → Bool)
    (h : xvec a a' = xvec b b') :
    xvec a b = xvec a' b' := by
  funext i
  have hi := congrFun h i
  simp only [xvec] at hi ⊢
  cases ha : a i <;> cases ha' : a' i <;>
    cases hb : b i <;> cases hb' : b' i <;> simp_all

theorem no_nonzero_shared_difference {I : Type} (a a' b b' : I → Bool)
    (dif : xvec a a' = xvec b b') (ne : a ≠ a')
    (unique : xvec a b = xvec a' b' → a = a' ∧ b = b') : False := by
  exact ne (unique (shared_difference_collision a a' b b' dif)).1

def parityWeights (p d : Int) : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let (e,o) := parityWeights p d n
           ((d-p)*e+p*o, (d-p)*o+p*e)

theorem total_parity_weight (p d : Int) (n : Nat) :
    (parityWeights p d n).1+(parityWeights p d n).2 = d^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold parityWeights
    cases hx : parityWeights p d n with
    | mk e o =>
      simp only [hx, Prod.mk.injEq] at ih
      change ((d-p)*e+p*o)+((d-p)*o+p*e)=d^(n+1)
      rw [Int.pow_succ, ← ih]
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul]
      simp only [Int.mul_comm, Int.mul_left_comm]
      omega

theorem parity_weight_difference (p d : Int) (n : Nat) :
    (parityWeights p d n).1-(parityWeights p d n).2 = (d-2*p)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold parityWeights
    cases hx : parityWeights p d n with
    | mk e o =>
      simp only [hx] at ih
      change ((d-p)*e+p*o)-((d-p)*o+p*e)=(d-2*p)^(n+1)
      rw [Int.pow_succ, ← ih]
      have shift (a b : Int) : a*(b*2) = 2*(a*b) := by
        rw [←Int.mul_assoc]
        exact Int.mul_comm _ _
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      simp only [shift]
      omega

def members (n m : Nat) : List Nat :=
  (List.range n).filter (fun j => (m / (2^j)) % 2 == 1)

def halfSets : List Nat := (List.range 256).filter (fun m => (members 8 m).length == 4)

def translateMask (m shift : Nat) : Nat :=
  ((members 8 m).map (fun j => 2^(j ^^^ shift))).sum

def orbitRepresentative (m : Nat) : Nat :=
  (List.range 8).foldl (fun lo shift => min lo (translateMask m shift)) m

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem half_count : halfSets.length = 70 := by decide
theorem half_self_complement :
    halfSets.all (fun m => (List.range 8).any (fun s => translateMask m s == (255 - m))) = true := by
  decide

theorem half_translation_classes :
    (halfSets.map orbitRepresentative).eraseDups.length = 14 := by
  decide

def sums (xs ys : List Nat) : List Nat :=
  (xs.flatMap (fun x => ys.map (fun y => x ^^^ y))).eraseDups

def spreadGF4 : List (List Nat) :=
  [[0,1,2,3],[0,5,10,15],[0,9,14,7],[0,13,6,11],[0,4,8,12]]

theorem gf4_five_complementary_pilots :
    spreadGF4.all (fun a => spreadGF4.all
      (fun b => (a == b) || ((sums a b).length == 16))) = true := by
  decide

#print axioms chosen_reports_all_zero
#print axioms same_observation_if_unread_group
#print axioms fresh_prediction_cancels
#print axioms paired_read_bit_check
#print axioms parity_distributes
#print axioms parity_reconstruct
#print axioms invariant_predictor_involutive
#print axioms translate_injective
#print axioms shared_difference_collision
#print axioms no_nonzero_shared_difference
#print axioms total_parity_weight
#print axioms parity_weight_difference
#print axioms half_count
#print axioms half_self_complement
#print axioms half_translation_classes
#print axioms gf4_five_complementary_pilots

end VirtualFresh

