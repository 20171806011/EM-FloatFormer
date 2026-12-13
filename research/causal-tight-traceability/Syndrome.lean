import Incidence
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
namespace Sealed.Rate
open Finset
noncomputable section
variable {k r : ℕ}

abbrev Bit := ZMod 2
abbrev Syn (k : ℕ) := Fin k → Bit
abbrev Column (k : ℕ) := {v : Syn k // v≠0}
abbrev Index (k r : ℕ) := Fin r × Column k
abbrev Word (k r : ℕ) := Index k r → Bit
abbrev Toss (k r : ℕ) := Fin r × Syn k
def length (k r : ℕ) := r*(2^k-1)

theorem syn_size (k : ℕ) : Fintype.card (Syn k)=2^k := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem col_size (k : ℕ) : Fintype.card (Column k)=2^k-1 := by
  unfold Column
  rw [Fintype.card_subtype,filter_ne',card_erase_of_mem (mem_univ _),card_univ,syn_size]

theorem index_size (k r : ℕ) : Fintype.card (Index k r)=length k r := by
  rw [Fintype.card_prod,Fintype.card_fin,col_size];rfl

theorem toss_size (k r : ℕ) : Fintype.card (Toss k r)=r*2^k := by
  rw [Fintype.card_prod,Fintype.card_fin,syn_size]

theorem sum_size (k r : ℕ) : length k r+r=r*2^k := by
  rw [length,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel Nat.one_le_two_pow]

theorem length_ge (k : ℕ) (pos : 0<r) : k≤length k r := by
  have less := Nat.lt_two_pow_self (n:=k)
  have g := Nat.mul_le_mul_right (2^k-1) (show 1≤r from pos)
  rw [length]
  omega

theorem index_nonempty (hk : 0<k) (hr : 0<r) : Nonempty (Index k r) := by
  rw [←Fintype.card_pos_iff,index_size]
  exact lt_of_lt_of_le hk (length_ge _ hr)

theorem invol (v : Syn k) : v+v=0 := by
  have g : ∀ a : Bit, a+a=0 := by decide
  exact funext fun i => g (v i)

/-- Parity check matrix: r copies of the complete list of nonzero columns. -/
def check (x : Word k r) : Syn k := ∑ i, x i • i.2.val

def unitAt (j : Fin r) (a : Syn k) : Word k r :=
  fun i => if i.1=j ∧ i.2.val=a then 1 else 0

theorem add_check (x y : Word k r) : check (x+y)=check x+check y := by
  simp [check,add_smul,sum_add_distrib]

theorem unit_check (j : Fin r) (a : Syn k) : check (unitAt j a)=a := by
  by_cases e : a=0
  · subst a
    have z : unitAt j (0 : Syn k)=0 := by
      funext i;simp [unitAt,i.2.property]
    simp [z,check]
  · let i : Index k r := (j,⟨a,e⟩)
    rw [check,sum_eq_single i]
    · simp [unitAt,i]
    · intro l _ notI
      have miss : ¬(l.1=j ∧ l.2.val=a) :=
        fun p => notI (Prod.ext p.1 (Subtype.ext p.2))
      simp [unitAt,miss]
    · simp

abbrev Code (k r : ℕ) := {x : Word k r // check x=0}

def codeSplit (j : Fin r) : Word k r ≃ Code k r × Syn k where
  toFun := fun x => (⟨x+unitAt j (check x),by rw [add_check,unit_check,invol]⟩,check x)
  invFun := fun a => a.1.val+unitAt j a.2
  left_inv := by
    intro x
    have cancel : ∀ v : Word k r, v+v=0 := fun v => funext fun i =>
      (show ∀ b : Bit, b+b=0 from by decide) (v i)
    dsimp;rw [add_assoc,cancel,add_zero]
  right_inv := by
    rintro ⟨⟨x,h⟩,a⟩
    have cancel : ∀ v : Word k r, v+v=0 := fun v => funext fun i =>
      (show ∀ b : Bit, b+b=0 from by decide) (v i)
    apply Prod.ext
    · apply Subtype.ext
      dsimp
      rw [add_check,unit_check,h,zero_add,add_assoc,cancel,add_zero]
    · dsimp;rw [add_check,unit_check,h,zero_add]

theorem code_size (k : ℕ) (hr : 0<r) : Fintype.card (Code k r)=2^(length k r-k) := by
  have e := Fintype.card_congr (codeSplit (k:=k) ⟨0,hr⟩)
  rw [Fintype.card_fun,index_size,ZMod.card,Fintype.card_prod,syn_size] at e
  apply Nat.eq_of_mul_eq_mul_right (show 0<2^k from Nat.pow_pos (by decide))
  rw [←e,←pow_add,Nat.sub_add_cancel (length_ge k hr)]

#print axioms syn_size
#print axioms col_size
#print axioms index_size
#print axioms toss_size
#print axioms sum_size
#print axioms length_ge
#print axioms index_nonempty
#print axioms invol
#print axioms add_check
#print axioms unit_check
#print axioms code_size
end
end Sealed.Rate
