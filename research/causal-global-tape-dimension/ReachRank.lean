import IID
import Mathlib.Data.Finset.Card

/-! A finite clock bound for a recurrence with exact-length witnesses.
    The number of vertices and the rank bound need not coincide. -/
namespace Dimension
noncomputable section
open Finset

variable {V U Z : Type} {P : ℕ → V → Prop} {h H : ℕ}

/-- A witness at length n+k can be split, and the same extension
    can be applied to the intermediate vertex at any other length. -/
def extendible (P : ℕ → V → Prop) :=
  ∀ k n x, P (n+k) x → ∃ y, P n y ∧ ∀ t, P t y → P (t+k) x

/-- Consecutive nonredundant tests on every arithmetic progression. -/
def height (P : ℕ → V → Prop) (b : ℕ) :=
  ∀ r c n : ℕ, (∀ i, i<n → ∃ x, P (r+i*c) x ∧ ∀ j, j<i → ¬P (r+j*c) x) → n≤b

theorem first_residue (step : extendible P) (cap : height P h)
    (r c : ℕ) (x : V) (ex : ∃ k, P (r+k*c) x) : ∃ k, k<h ∧ P (r+k*c) x := by
  classical
  let k := Nat.find ex
  have hk : P (r+k*c) x := Nat.find_spec ex
  have bound : k+1 ≤ h := by
    apply cap r c
    intro i ilt
    have ii : i≤k := by omega
    have cut : r+i*c+(k-i)*c = r+k*c := by
      rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le ii]
    obtain ⟨z,w,p⟩ := step ((k-i)*c) (r+i*c) x (by rwa [cut])
    refine ⟨z,w,fun j jlt before => ?_⟩
    have bad := p _ before
    rw [Nat.add_assoc,←Nat.add_mul] at bad
    have large : k ≤ j+(k-i) := Nat.find_min' ex bad
    omega
  exact ⟨k,by omega,hk⟩

theorem modulus_pump (step : extendible P) (cap : height P (h+1))
    {c t : ℕ} {x : V} (pos : 0<c) (long : h*c≤t)
    (loop : ∀ a, P a x → P (a+c) x) (eventual : ∀ a, H≤a → P a x) : P t x := by
  let r := t%c
  let q := t/c
  have ex : ∃ k, P (r+k*c) x :=
    ⟨H,eventual _ (le_trans (Nat.le_mul_of_pos_right _ pos) (Nat.le_add_left _ _))⟩
  obtain ⟨k,small,hit⟩ := first_residue step cap r c x ex
  have enough : h≤q := (Nat.le_div_iff_mul_le pos).mpr long
  have more (m : ℕ) (l : k≤m) : P (r+m*c) x := by
    induction m,l using Nat.le_induction with
    | base => exact hit
    | succ m _ ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact loop _ ih
  have eq : r+q*c=t := Nat.mod_add_div' _ _
  exact eq ▸ more q (by omega)

theorem first_fill [Fintype V] (step : extendible P) (cap : height P (h+1))
    (one : 1≤h) (long : Fintype.card V * h ≤ H)
    (hot : ∀ x, P (H+1) x) : ∀ x, P H x := by
  classical
  choose pred _hp traverses using fun x => step 1 H x (hot x)
  have forever (a : ℕ) (l : H+1≤a) : ∀ x, P a x := by
    induction a,l using Nat.le_induction with
    | base => exact hot
    | succ a _ ih => exact fun x => traverses x _ (ih (pred x))
  have follow (n t : ℕ) (x : V) : P t (pred^[n] x) → P (t+n) x := by
    induction n generalizing t with
    | zero => exact fun p => p
    | succ n ih =>
      rw [Function.iterate_succ_apply',←Nat.add_assoc, Nat.add_right_comm]
      exact fun p => ih (t+1) (traverses _ _ p)
  intro x
  let a : Fin (Fintype.card V+1) → V := fun i => pred^[i.val] x
  obtain ⟨i,j,ij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  have finish (i j : ℕ) (l : i<j) (u : j≤Fintype.card V)
      (eq : pred^[i] x=pred^[j] x) : P H x := by
    have back : pred^[j-i] (pred^[i] x)=pred^[i] x := by
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel l.le,eq]
    have loop (n : ℕ) (hit : P n (pred^[i] x)) : P (n+(j-i)) (pred^[i] x) :=
      follow _ _ _ (by rwa [back])
    have bh : j*h ≤ H := le_trans (Nat.mul_le_mul_right h u) long
    have lhs : i+h*(j-i)≤H := by
      have eq' : h*i+h*(j-i)=j*h := by
        rw [←Nat.mul_add,Nat.add_sub_of_le l.le,Nat.mul_comm]
      have r : i ≤ h*i := Nat.le_mul_of_pos_left i one
      omega
    have ok := modulus_pump (t:=H-i) step cap (by omega : 0<j-i) (by omega) loop (fun a h => forever a h _)
    have endhit := follow i _ x ok
    rwa [Nat.sub_add_cancel (by omega : i≤H)] at endhit
  rcases lt_or_gt_of_ne ij with l|l
  · exact finish i j l (by omega) e
  · exact finish j i l (by omega) e.symm

theorem point_height [Fintype V] (P : ℕ → V → Prop) : height P (Fintype.card V) := by
  intro _ _ n hx
  choose f ok first using hx
  let g : Fin n → V := fun i => f i i.isLt
  have distinct (i j : Fin n) (ij : i<j) (e : g i=g j) : False := by
    have a := ok i i.isLt
    change P _ (g i) at a
    rw [e] at a
    exact first j j.isLt i ij a
  have inj : Function.Injective g := by
    intro i j e
    by_contra h
    rcases lt_or_gt_of_ne h with l|l
    · exact distinct i j l e
    · exact distinct j i l e.symm
  simpa using Fintype.card_le_of_injective g inj

def hist (a : ℕ → U → Z) (n : ℕ) (z : U) : ℕ → Option Z :=
  fun i => if i<n then some (a i z) else none

theorem class_growth [Fintype U] [DecidableEq (ℕ → Option Z)] (a : ℕ → U → Z) (n : ℕ)
    (x y : U) (new : a n x ≠ a n y) (old : ∀ i, i<n → a i x=a i y) :
    (univ.image (hist a n)).card < (univ.image (hist a (n+1))).card := by
  let trunc : (ℕ → Option Z) → ℕ → Option Z := fun f i => if i<n then f i else none
  have eq (z : U) : trunc (hist a (n+1) z)=hist a n z := by
    funext i
    by_cases l : i<n
    · simp [hist,trunc,l,show i<n+1 by omega]
    · simp [hist,trunc,l]
  have surj : (univ.image (hist a (n+1))).image trunc=univ.image (hist a n) := by
    rw [image_image]
    exact congrArg (fun f => univ.image f) (funext eq)
  rw [←surj]
  apply lt_of_le_of_ne card_image_le
  intro same
  have h := card_image_iff.mp same
  have e : trunc (hist a (n+1) x) = trunc (hist a (n+1) y) := by
    rw [eq,eq]
    funext i
    by_cases l : i<n
    · simp [hist,l,old i l]
    · simp [hist,l]
  have clash := h (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y)) e
  exact new (by simpa [hist] using congrFun clash n)

theorem pair_height [Fintype U] [Nonempty U] (a : ℕ → U → Z) (p q : V → U)
    (enc : ∀ n z, P n z ↔ a n (p z)≠a n (q z)) : height P (Fintype.card U-1) := by
  classical
  intro r c n ex
  let b : ℕ → U → Z := fun i => a (r+i*c)
  have count (k : ℕ) (l : k≤n) : k+1≤(univ.image (hist b k)).card := by
    induction k with
    | zero => exact card_pos.mpr (univ_nonempty.image _)
    | succ k ih =>
      obtain ⟨z,g,h⟩ := ex k l
      apply Nat.succ_le_of_lt
      exact lt_of_le_of_lt (ih (by omega))
        (class_growth b k (p z) (q z) ((enc _ _).mp g)
          (fun i il => Classical.byContradiction fun ne => h i il ((enc _ _).mpr ne)))
  have e := (count n le_rfl).trans card_image_le
  rw [card_univ] at e
  omega

#print axioms first_residue
#print axioms modulus_pump
#print axioms first_fill
#print axioms point_height
#print axioms class_growth
#print axioms pair_height
end
end Dimension
