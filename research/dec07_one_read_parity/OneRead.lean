import Std

namespace OneRead

abbrev V (n : Nat) := Fin n → Bool

def dot : {n : Nat} → V n → V n → Bool
  | 0, _, _ => false
  | _+1, a, b => (a 0 && b 0) ^^ dot (fun j => a j.succ) (fun j => b j.succ)

def add {n} (a b : V n) : V n := fun i => a i ^^ b i

theorem dot_comm {n} (a b : V n) : dot a b = dot b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, Bool.and_comm (a 0) (b 0), ih (fun j => a j.succ) (fun j => b j.succ)]

theorem dot_add_right {n} (a b c : V n) : dot a (add b c) = (dot a b ^^ dot a c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((a 0 && (b 0 ^^ c 0)) ^^
      dot (fun j => a j.succ) (add (fun j => b j.succ) (fun j => c j.succ)))) =
      (((a 0 && b 0) ^^ dot (fun j => a j.succ) (fun j => b j.succ)) ^^
       ((a 0 && c 0) ^^ dot (fun j => a j.succ) (fun j => c j.succ)))
    rw [ih, Bool.and_xor_distrib_left]
    simp [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem dot_add_left {n} (a b c : V n) : dot (add a b) c = (dot a c ^^ dot b c) := by
  rw [dot_comm (add a b) c, dot_add_right, dot_comm c a, dot_comm c b]

theorem dot_zero_left {n} (a : V n) : dot (fun _ => false) a = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, ih]

def image {n k} (col : Fin n → V k) (t : V k) : V n := fun i => dot (col i) t

def pull {n k} (col : Fin n → V k) (q : V n) : V k := fun j => dot q (fun i => col i j)

theorem dot_pull {n k} (col : Fin n → V k) (q : V n) (t : V k) :
    dot q (image col t) = dot (pull col q) t := by
  induction n with
  | zero => exact (dot_zero_left t).symm
  | succ n ih =>
    let tail : Fin n → V k := fun i => col i.succ
    let qs : V n := fun i => q i.succ
    change ((q 0 && dot (col 0) t) ^^ dot qs (image tail t)) = dot (pull col q) t
    rw [ih tail qs]
    have h : pull col q = add (fun j => q 0 && col 0 j) (pull tail qs) := rfl
    rw [h, dot_add_left]
    cases hq : q 0
    · simp [hq, dot_zero_left]
    · simp [hq]

def normalize {S : Type} (base : S) (f : S → Bool) : S → Bool :=
  fun s => f s ^^ f base

theorem normalized_read {S : Type} (base : S) (r : S → Bool) (dec : Bool → Bool) :
    normalize base (fun s => dec (r s)) =
       if dec false = dec true then (fun _ => false) else normalize base r := by
  funext s
  cases h0 : dec false <;> cases h1 : dec true <;>
     cases hb : r base <;> cases hs : r s <;> simp [normalize, h0, h1, hb, hs]

theorem one_coordinate_decodes {n k} (col : Fin n → V k) (a q : V n) (t : V k)
    (i : Fin n) (hi : pull col q = col i) :
    dot q (add a (image col t)) = (dot q a ^^ a i ^^ (add a (image col t)) i) := by
  rw [dot_add_right, dot_pull, hi]
  simp [add, image, Bool.xor_assoc]

theorem zero_pull_no_read {n k} (col : Fin n → V k) (a q : V n) (t : V k)
    (h : pull col q = (fun _ => false)) :
    dot q (add a (image col t)) = dot q a := by
  rw [dot_add_right, dot_pull, h, dot_zero_left, Bool.xor_false]

theorem pattern_slot_injective {S I Q : Type} (base : S) (p : Q → S → Bool)
    (observ : I → S → Bool)
    (slot : Q → Option I)
    (hr : ∀ q, normalize base (p q) =
        match slot q with | none => fun _ => false | some i => normalize base (observ i))
    (inj : ∀ u v, normalize base (p u) = normalize base (p v) → u = v) :
    ∀ u v, slot u = slot v → u = v := by
  intro u v hs
  apply inj
  rw [hr u, hr v, hs]

def unit {n} (i : Fin n) : V n := fun j => decide (j = i)

theorem dot_unit {n} (i : Fin n) (a : V n) : dot (unit i) a = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      have hz : (fun j : Fin n => unit (0 : Fin (n+1)) j.succ) = fun _ => false := by
        funext j
        simp [unit, Fin.succ_ne_zero]
      rw [show dot (unit 0) a = ((unit 0 0 && a 0) ^^ dot (fun j => unit 0 j.succ) (fun j => a j.succ)) from rfl, hz]
      simp [unit, dot_zero_left]
    | succ j =>
      have ht : (fun l : Fin n => unit j.succ l.succ) = unit j := by
        funext l
        simp [unit]
      rw [show dot (unit j.succ) a = ((unit j.succ 0 && a 0) ^^ dot (fun l => unit j.succ l.succ) (fun l => a l.succ)) from rfl, ht, ih]
      simp [unit, Ne.symm (Fin.succ_ne_zero j)]

theorem pairwise_separated {n} (a b : V n) (h : a ≠ b) : ∃ i, a i ≠ b i := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  funext i
  apply Classical.byContradiction
  intro hi
  exact hn ⟨i, hi⟩

theorem rank_budget {n d : Nat} (h : 2^d ≤ n+1) : d ≤ (n+1).log2 :=
  (Nat.le_log2 (Nat.succ_ne_zero n)).2 h

theorem cache_budget {n b : Nat} (h : 2^n ≤ 2^b * 2^((n+1).log2)) :
    n-(n+1).log2 ≤ b := by
  rw [← Nat.pow_add] at h
  have hc := (Nat.pow_le_pow_iff_right (a:=2) (by decide)).1 h
  omega

theorem equal_read_translated {n} (base w : V n) (i : Fin n) (h : w i = false) :
    (add base w) i = base i := by simp [add, h]

theorem parity_changes_translated {n} (base w q : V n) (h : dot q w = true) :
    dot q (add base w) ≠ dot q base := by
  rw [dot_add_right, h, Bool.xor_true]
  cases dot q base <;> decide

theorem obstruction_on_fixed_path {n} (base w q : V n)
    (reads : List (Fin n)) (f : V n → Bool)
    (same : ∀ x y, (∀ i, i ∈ reads → x i = y i) → f x = f y)
    (h0 : ∀ i, i ∈ reads → w i = false) (h1 : dot q w = true) :
    ¬ (f base = dot q base ∧ f (add base w) = dot q (add base w)) := by
  intro hc
  have hf := same (add base w) base (fun i hi => equal_read_translated base w i (h0 i hi))
  exact parity_changes_translated base w q h1 (hc.2.symm.trans (hf.trans hc.1))

#print axioms dot_add_right
#print axioms dot_pull
#print axioms normalized_read
#print axioms one_coordinate_decodes
#print axioms zero_pull_no_read
#print axioms pattern_slot_injective
#print axioms dot_unit
#print axioms pairwise_separated
#print axioms rank_budget
#print axioms cache_budget
#print axioms equal_read_translated
#print axioms parity_changes_translated
#print axioms obstruction_on_fixed_path
end OneRead
