import Std
namespace SafeTree
universe u

/-- A relative coset-tree certificate. R represents sharing the already
selected parent cells; local codes may be reused in different parents.
The terminal condition is actual singleton resolution. -/
inductive Cert (α : Type u) : List Nat → (α → α → Prop) → Type (u+1)
  | leaf {R} (separate : ∀ a b, R a b → a = b) : Cert α [] R
  | branch {R q qs}
      (child : α → Nat) (code : α → Fin q)
      (sep : ∀ a b, R a b → code a = code b → child a = child b)
      (tail : Cert α qs (fun a b => R a b ∧ child a = child b)) :
      Cert α (q :: qs) R

def path {α : Type u} {qs R} : Cert α qs R → α → List Nat
  | .leaf _, _ => []
  | .branch _ code _ tail, x => (code x).val :: path tail x

def paths : List Nat → List (List Nat)
  | [] => [[]]
  | q :: qs => (List.range q).flatMap (fun j => (paths qs).map (j :: ·))

theorem path_mem {α : Type u} {qs R} (c : Cert α qs R) (x : α) :
    path c x ∈ paths qs := by
  induction c with
  | leaf => simp [path, paths]
  | branch child code sep tail ih =>
    simp only [path, paths, List.mem_flatMap]
    refine ⟨(code x).val, by simp [(code x).isLt], ?_⟩
    exact List.mem_map.mpr ⟨path tail x, ih, rfl⟩

theorem path_inj {α : Type u} {qs R} (c : Cert α qs R) {x y : α}
    (parent : R x y) (h : path c x = path c y) : x = y := by
  induction c with
  | leaf separate => exact separate x y parent
  | branch child code sep tail ih =>
    have hh := List.cons.inj h
    exact ih ⟨parent, sep x y parent (Fin.ext hh.1)⟩ hh.2

private theorem sum_const_map {α : Type u} (xs : List α) (m : Nat) :
    (xs.map (fun _ => m)).sum = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

def cap : List Nat → Nat
  | [] => 1
  | q :: qs => q * cap qs

theorem paths_length (qs : List Nat) : (paths qs).length = cap qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [paths, cap, List.length_flatMap, List.length_map, ih]
    rw [sum_const_map, List.length_range]

/-- Erasure proof of the cardinal injection bound without assuming that a
bounded cover list has no repetitions. -/
theorem nodup_subset_length {α : Type u} [DecidableEq α] (xs ys : List α)
    (nd : xs.Nodup) (inc : ∀ a, a ∈ xs → a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    have hx : x ∈ ys := inc x (by simp)
    have incl : ∀ a, a ∈ xs → a ∈ ys.erase x := by
      intro a ha
      have ne : a ≠ x := fun e => hh.1 (e ▸ ha)
      exact (List.mem_erase_of_ne ne).2 (inc a (by simp [ha]))
    have z := ih (ys.erase x) hh.2 incl
    have hlen := List.length_erase_of_mem hx
    have hp : 0 < ys.length := List.length_pos_of_mem hx
    change xs.length + 1 ≤ ys.length
    rw [hlen] at z
    omega

private theorem map_unique {α : Type u} {β : Type} (xs : List α) (f : α → β)
    (nd : xs.Nodup) (sep : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp h
      exact hh.1 (sep z x eq ▸ hz)
    · exact ih hh.2

/-- The genuine capacity step: local finite choices, which may reuse codes
across parents, bound the total number of distinct represented histories. -/
theorem capacity {α : Type u} [DecidableEq α] {qs}
    (xs : List α) (nd : xs.Nodup) (c : Cert α qs (fun _ _ => True)) :
    xs.length ≤ cap qs := by
  have hi : ∀ a b : α, path c a = path c b → a = b := fun _ _ h => path_inj c True.intro h
  have hu : (xs.map (path c)).Nodup := map_unique xs (path c) nd hi
  have hh := nodup_subset_length (xs.map (path c)) (paths qs) hu (by
    intro a ha
    obtain ⟨x, _, eq⟩ := List.mem_map.mp ha
    rw [← eq]
    exact path_mem c x)
  simpa [paths_length] using hh

noncomputable def weaken {α : Type u} {qs R S} (c : Cert α qs R)
    (imp : ∀ a b, S a b → R a b) : Cert α qs S := by
  induction c generalizing S with
  | leaf separate =>
    exact .leaf (fun a b p => separate a b (imp a b p))
  | branch child code sep tail ih =>
    exact .branch child code (fun a b p h => sep a b (imp a b p) h)
      (ih (fun a b p => ⟨imp a b p.1, p.2⟩))

/-- Using the persisted archive label as the outer parent needs no
probabilistic or linear assumption on the archive. -/
theorem seal_capacity {α : Type u} [DecidableEq α] {B qs}
    (xs : List α) (nd : xs.Nodup) (label : α → Fin B)
    (inside : Cert α qs (fun x y => (label x).val = (label y).val)) :
    xs.length ≤ B * cap qs := by
  have c : Cert α (B :: qs) (fun _ _ => True) :=
    .branch (fun x => (label x).val) label (fun _ _ _ h => congrArg Fin.val h)
      (weaken inside (fun _ _ p => p.2))
  exact capacity xs nd c

/-- Within one already-shared parent fibre, use a common reference. A
physical XOR difference is the same as the XOR of the translated pair. -/
theorem xor_ref_cancel {n} (x y z : BitVec n) :
    (x ^^^ z) ^^^ (y ^^^ z) = x ^^^ y := by
  calc
    (x ^^^ z) ^^^ (y ^^^ z)
       = x ^^^ (z ^^^ (y ^^^ z)) := BitVec.xor_assoc _ _ _
    _ = x ^^^ (y ^^^ (z ^^^ z)) := by
      rw [← BitVec.xor_assoc z y z, BitVec.xor_comm z y, BitVec.xor_assoc]
    _ = x ^^^ y := by simp

/-- The bridge from safety in the current fibre to the separation
obligation in Cert.branch. C and low are finite difference predicates.
The quotient obligation is local on C, not a global code injection. -/
theorem xor_child_sep {n q} {α : Type u}
    (R : α → α → Prop) (payload : α → BitVec n) (reference : α → BitVec n)
    (C low : BitVec n → Prop) (quot : BitVec n → Fin q)
    (child : α → Nat)
    (common : ∀ x y, R x y → reference x = reference y)
    (safe : ∀ x, C (payload x ^^^ reference x))
    (local_quot : ∀ u v, C u → C v → quot u = quot v → low (u ^^^ v))
    (tag : ∀ x y, R x y → low (payload x ^^^ payload y) → child x = child y) :
    ∀ x y, R x y →
      quot (payload x ^^^ reference x) = quot (payload y ^^^ reference y) →
      child x = child y := by
  intro x y p h
  apply tag x y p
  have t := local_quot _ _ (safe x) (safe y) h
  rw [← common x y p, xor_ref_cancel] at t
  exact t

/-- World order concerns blind inputs; targets may vary. -/
theorem accumulated_safe {α : Type u} {n}
    (X : α → BitVec n) (label : α → Nat) (blind : Nat → BitVec n → Prop)
    (target : Nat → α → Nat)
    (chain : ∀ i j, i ≤ j → ∀ v, blind i v → blind j v)
    (safe : ∀ i x y, label x = label y →
      blind i (X x ^^^ X y) → target i x = target i y)
    {i x y} (h : label x = label y) (p : blind i (X x ^^^ X y)) :
    ∀ j, i ≤ j → target j x = target j y := by
  intro j hj
  exact safe j x y h (chain i j hj _ p)

private def row (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩
private def col (i : Fin 4) : Fin 2 := ⟨i.val % 2, by omega⟩

def reused : Cert (Fin 4) [2, 2] (fun _ _ => True) :=
  .branch (fun i => (row i).val) row (fun _ _ _ h => congrArg Fin.val h)
    (.branch (fun i => (col i).val) col (fun _ _ _ h => congrArg Fin.val h)
      (.leaf (fun x y p => by
        apply Fin.ext
        have hr : x.val / 2 = y.val / 2 := p.1.2
        have hc : x.val % 2 = y.val % 2 := p.2
        omega)))

/-- The concrete leaf alphabet 0 is reused across different parents. -/
theorem local_reuse :
    col (0 : Fin 4) = col (2 : Fin 4) ∧
    path reused (0 : Fin 4) ≠ path reused (2 : Fin 4) := by decide

/-- Negative control: no choice of tags or local functions can resolve
four histories with widths 2 then 1. -/
theorem no_collapsed_branch :
    ¬ Nonempty (Cert (Fin 4) [2, 1] (fun _ _ => True)) := by
  rintro ⟨c⟩
  have nd : ([0,1,2,3] : List (Fin 4)).Nodup := by decide
  have h := capacity _ nd c
  have bad : 4 ≤ 2 := h
  omega

#print axioms SafeTree.path_inj
#print axioms SafeTree.nodup_subset_length
#print axioms SafeTree.seal_capacity
#print axioms SafeTree.xor_child_sep
#print axioms SafeTree.accumulated_safe
#print axioms SafeTree.local_reuse
#print axioms SafeTree.no_collapsed_branch
end SafeTree
