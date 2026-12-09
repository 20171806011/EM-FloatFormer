import Std

namespace PartialInnovation

def vx {I : Type} (x y : I → Bool) : I → Bool :=
  fun i => Bool.xor (x i) (y i)

def parity {I : Type} (q : List I) (x : I → Bool) : Bool :=
  match q with
  | [] => false
  | i::qs => Bool.xor (x i) (parity qs x)

theorem parity_xor {I : Type} (q : List I) (x y : I → Bool) :
    parity q (vx x y) = Bool.xor (parity q x) (parity q y) := by
  induction q with
  | nil => rfl
  | cons i qs ih =>
    simp only [parity, vx, ih]
    cases x i <;> cases y i <;> cases parity qs x <;> cases parity qs y <;> decide

theorem xor_twice {I : Type} (x y : I → Bool) : vx (vx x y) y = x := by
  funext i
  simp only [vx]
  cases x i <;> cases y i <;> decide

theorem xor_commute {I : Type} (x y : I → Bool) : vx x y = vx y x := by
  funext i
  simp only [vx]
  cases x i <;> cases y i <;> decide

theorem unchanged_read_when_direction_zero {I : Type} (x w : I → Bool) (i : I)
    (h : w i = false) : x i = vx x w i := by
  simp only [vx,h]
  cases x i <;> decide

theorem flipped_query {I : Type} (q : List I) (x w : I → Bool)
    (h : parity q w = true) : parity q x ≠ parity q (vx x w) := by
  rw [parity_xor, h]
  cases parity q x <;> decide

inductive QueryTree (I : Type)
  | stop (b : Bool)
  | read (i : I) (next : Bool → QueryTree I)

def path {I : Type} (x : I → Bool) : QueryTree I → List I
  | .stop _ => []
  | .read i f => i :: path x (f (x i))

def answer {I : Type} (x : I → Bool) : QueryTree I → Bool
  | .stop b => b
  | .read i f => answer x (f (x i))

theorem identical_path_when_reads_agree {I : Type} (x y : I → Bool) (tree : QueryTree I)
    (eq : ∀ i, i ∈ path x tree → x i = y i) :
    path x tree = path y tree ∧ answer x tree = answer y tree := by
  induction tree with
  | stop a => exact ⟨rfl,rfl⟩
  | read i f ih =>
    have he := eq i (by simp [path])
    have tail := ih (x i) (fun j hj => eq j (by simp [path,hj]))
    simp only [path,answer]
    rw [←he,tail.1,tail.2]
    exact ⟨rfl,rfl⟩

def affine {I : Type} (a : I → Bool) (H : (I → Bool) → Prop) (z : I → Bool) : Prop :=
  H (vx z a)

theorem affine_closed_under_direction {I : Type}
    (a x w : I → Bool) (H : (I → Bool) → Prop)
    (add : ∀ u v, H u → H v → H (vx u v)) (hx : affine a H x) (hw : H w) :
    affine a H (vx x w) := by
  have h : vx (vx x w) a = vx (vx x a) w := by
    funext i
    simp only [vx]
    cases x i <;> cases w i <;> cases a i <;> decide
  unfold affine at hx ⊢
  rw [h]
  exact add _ _ hx hw

theorem affine_leaf_annihilates_unseen {I : Type}
    (a x w : I → Bool) (H : (I → Bool) → Prop)
    (add : ∀ u v, H u → H v → H (vx u v)) (hx : affine a H x) (hw : H w)
    (q : List I) (tree : QueryTree I)
    (correct : ∀ z, affine a H z → answer z tree = parity q z)
    (quiet : ∀ i, i ∈ path x tree → w i = false) :
    parity q w = false := by
  cases p : parity q w
  · rfl
  · have eq := (identical_path_when_reads_agree x (vx x w) tree
      (fun i hi => unchanged_read_when_direction_zero x w i (quiet i hi))).2
    rw [correct x hx, correct (vx x w) (affine_closed_under_direction a x w H add hx hw)] at eq
    exact (flipped_query q x w p eq).elim

def adjoin {I : Type} (K : (I → Bool) → Prop) (h : I → Bool) (u : I → Bool) : Prop :=
  K u ∨ K (vx u h)

theorem one_relation_no_new_observable_iff {I : Type}
    (K observable : (I → Bool) → Prop) (h : I → Bool) :
    (∀ z, observable z → adjoin K h z → K z) ↔
      (∀ k, K k → observable (vx k h) → K (vx k h)) := by
  constructor
  · intro f k hk hv
    refine f (vx k h) hv (Or.inr ?_)
    simpa only [xor_twice] using hk
  · intro f z hz hz'
    rcases hz' with known | hk
    · exact known
    · have hov : observable (vx (vx z h) h) := by
        simpa only [xor_twice] using hz
      simpa only [xor_twice] using f (vx z h) hk hov

theorem audible_constraint_sign_same_on_observed {I : Type}
    (q : List I) (x y : I → Bool)
    (eq : ∀ i, i ∈ q → x i = y i) : parity q x = parity q y := by
  induction q with
  | nil => rfl
  | cons i tail ih =>
    have he := eq i (by simp)
    have tail := ih (fun j hj => eq j (by simp [hj]))
    simp only [parity,he,tail]

theorem translation_pairs_opposite_signs {I : Type} (q : List I) (x w : I → Bool)
    (toggle : parity q w = true) :
    vx (vx x w) w = x ∧ parity q x ≠ parity q (vx x w) := by
  exact ⟨xor_twice x w, flipped_query q x w toggle⟩

theorem two_pow_at_least_one_more (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem address_zero_branch_lower (m k : Nat) (h : k ≤ m) :
    m+1 ≤ k+2^(m-k) := by
  have h0 := two_pow_at_least_one_more (m-k)
  omega

def weight8 (n : Nat) : Nat :=
  ((List.range 8).filter (fun j => (n/(2^j))%2 == 1)).length

def odd (m n : Nat) : Bool := weight8 (m &&& n) % 2 == 1

def half (q : Nat) : List Nat := (List.range 256).filter (fun w => !(odd q w))

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem half_fixture_size : (half 15).length = 128 ∧ (half 240).length = 128 := by
  decide

theorem half_pair_witnesses :
    odd 15 1 = true ∧ odd 240 1 = false ∧
    odd 15 0 = false ∧ odd 240 0 = false := by
  decide

theorem half_mask_distance : weight8 15 = 4 ∧ weight8 (15 ^^^ 240) = 8 := by
  decide

#print axioms parity_xor
#print axioms xor_twice
#print axioms xor_commute
#print axioms unchanged_read_when_direction_zero
#print axioms flipped_query
#print axioms identical_path_when_reads_agree
#print axioms affine_closed_under_direction
#print axioms affine_leaf_annihilates_unseen
#print axioms one_relation_no_new_observable_iff
#print axioms audible_constraint_sign_same_on_observed
#print axioms translation_pairs_opposite_signs
#print axioms two_pow_at_least_one_more
#print axioms address_zero_branch_lower
#print axioms half_fixture_size
#print axioms half_pair_witnesses
#print axioms half_mask_distance

end PartialInnovation

