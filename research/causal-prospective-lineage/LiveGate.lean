import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

namespace Arrow
open Finset

theorem physical_gate (r c a p q : ℕ) (hr : c < r) (hp : 0 < p) :
    2*c < 2*r ∧ 2*r < 2*r+2+2*a ∧
    (2*p-1 < 2*c ↔ p ≤ c) ∧
    (2*r+2+2*a < 2*r+2+2*q+1 ↔ a ≤ q) := by omega

theorem certain_pair {W : Type} (fresh ready : W → Prop) :
    (∀ w, fresh w ∧ ready w) ↔ (∀ w, fresh w) ∧ (∀ w, ready w) :=
  ⟨fun h => ⟨fun w => (h w).1,fun w => (h w).2⟩,fun h w => ⟨h.1 w,h.2 w⟩⟩

abbrev Key (I : Type) := I × Bool

/-- Lineage query is any one-bit function of the physical lane.
A repeated stamp is included as a constant lineage function. -/
inductive Plan (I : Type) : ℕ → Type where
  | stop : Bool → Plan I 0
  | link {d} : (I → Bool) → (Bool → Plan I d) → Plan I (d+1)
  | latch {d} : Key I → (Bool → Plan I d) → Plan I (d+1)

variable {I : Type} {d : ℕ}

def run : {n : ℕ} → Plan I n → I → (Key I → Bool) → Bool
  | _, .stop b, _, _ => b
  | _, .link f p, i, x => run (p (f i)) i x
  | _, .latch k p, i, x => run (p (x k)) i x

def valid (i : I) (x : Key I → Bool) := x (i,false) && x (i,true)

def Handles (p : Plan I d) (S : Finset I) (C : Finset (Key I)) :=
  ∀ i ∈ S, ∀ x : Key I → Bool, (∀ c ∈ C, x c = true) → run p i x = valid i x

theorem leaf_capacity (r : ℕ) : 4*r ≤ 2^(2*r) := by
  induction r with
  | zero => simp
  | succ r h =>
    rw [Nat.mul_succ 2 r,pow_add]
    by_cases hr : r = 0
    · subst r; decide
    · norm_num; omega

/-- Prune all latch nodes to the all-good branch. At each leaf every
possible lane must already have been checked in both coordinates. -/
theorem capacity [DecidableEq I] (p : Plan I d) (S : Finset I)
    (C : Finset (Key I)) (h : Handles p S C) : 4*S.card ≤ 2^(d+C.card) := by
  induction p generalizing S C with
  | stop b =>
    have incl : S ×ˢ (univ : Finset Bool) ⊆ C := by
      rintro ⟨i,z⟩ hi
      have h₁ := h i (mem_product.mp hi).1 (fun _ => true) (fun _ _ => rfl)
      have h₂ := h i (mem_product.mp hi).1 (fun j => decide (j ∈ C))
        (fun _ hc => decide_eq_true hc)
      simp [run,valid] at h₁ h₂
      rw [h₁] at h₂
      cases z
      · simpa using (Bool.and_eq_true _ _).mp h₂.symm |>.1
      · simpa using (Bool.and_eq_true _ _).mp h₂.symm |>.2
    have ht := card_le_card incl
    rw [card_product,card_univ,Fintype.card_bool] at ht
    apply (leaf_capacity S.card).trans
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  | @link n f p ih =>
    have ht (b : Bool) : Handles (p b) (S.filter (fun i => f i = b)) C := by
      intro i hi x hx
      obtain ⟨hs,hb⟩ := mem_filter.mp hi
      simpa only [run,hb] using h i hs x hx
    have h₁ := ih true _ _ (ht true)
    have h₂ := ih false _ _ (ht false)
    have he : #(S.filter (fun i => f i = true)) + #(S.filter (fun i => f i = false))
        = S.card := by
      simpa using card_filter_add_card_filter_not (s := S) (fun i => f i = true)
    rw [show n+1+C.card = n+C.card+1 by omega,pow_succ]
    omega
  | @latch n k p ih =>
    have ht : Handles (p true) S (insert k C) := by
      intro i hi x hx
      have hk := hx k (mem_insert_self _ _)
      simpa only [run,hk] using h i hi x fun c hc => hx c (mem_insert_of_mem hc)
    apply (ih true _ _ ht).trans
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have := card_insert_le k C
    omega

theorem adaptive_lower [Fintype I] [DecidableEq I] (p : Plan I d)
    (h : ∀ i x, run p i x = valid i x) : 4*Fintype.card I ≤ 2^d := by
  simpa using capacity p univ ∅ (fun i _ x _ => h i x)

/-- In any fixed transcript, all 2m physical latches are compulsory. -/
theorem fixed_latches [Fintype I] [DecidableEq I] (C : Finset (Key I))
    (h : ∀ i x y, (∀ k ∈ C, x k = y k) → valid i x = valid i y) :
    C = univ := by
  apply eq_univ_of_forall
  rintro ⟨i,b⟩
  have he := h i (fun _ => true) (fun j => decide (j ∈ C))
    (fun _ hc => (decide_eq_true hc).symm)
  simp [valid] at he
  cases b
  · exact he.1
  · exact he.2

theorem fixed_links {m : ℕ} (Q : Finset ℕ)
    (h : ∀ i j : Fin m, (∀ k ∈ Q, (i.val ≤ k ↔ j.val ≤ k)) → i = j) :
    m - 1 ≤ Q.card := by
  have hsub : range (m-1) ⊆ Q := by
    intro k hk
    rw [mem_range] at hk
    by_contra hmiss
    have he := h ⟨k,by omega⟩ ⟨k+1,by omega⟩ (by
      intro t ht
      have ne : k ≠ t := fun eq => hmiss (eq.symm ▸ ht)
      simp only
      omega)
    have hv := congrArg Fin.val he
    simp at hv
  simpa using card_le_card hsub

/-- Ordered search, allowing a test that is constant on an unreachable
tail as padding. The controller uses only prefix bits and two latches. -/
def readPair (j : ℕ) : Plan ℕ 2 :=
  .latch (j,false) fun b => .latch (j,true) fun c => .stop (b && c)

def search (lo : ℕ) : (n : ℕ) → Plan ℕ (n+2)
  | 0 => readPair lo
  | n+1 => .link (fun i => decide (i < lo+2^n)) fun b =>
      if b then search lo n else search (lo+2^n) n

theorem search_correct (n lo i : ℕ) (x : Key ℕ → Bool)
    (hl : lo ≤ i) (hu : i < lo + 2^n) :
    run (search lo n) i x = valid i x := by
  induction n generalizing lo with
  | zero =>
    simp at hu
    have hi : i = lo := by omega
    subst i
    rfl
  | succ n ih =>
    rw [pow_succ] at hu
    by_cases h : i < lo+2^n
    · simpa [search,run,h] using ih lo hl h
    · simpa [search,run,h] using ih (lo+2^n) (by omega) (by omega)

end Arrow
#print axioms Arrow.physical_gate
#print axioms Arrow.certain_pair
#print axioms Arrow.leaf_capacity
#print axioms Arrow.capacity
#print axioms Arrow.adaptive_lower
#print axioms Arrow.fixed_latches
#print axioms Arrow.fixed_links
#print axioms Arrow.search_correct
