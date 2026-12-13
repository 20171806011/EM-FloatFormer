import Ledger
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

def vacant (v : U → Bool) (b : U → I → Slot) (x : World I) :=
  ∀ u, ¬inside (v u) (b u) x

def weight (r : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) (u : U) :=
  if v u=x.1 then coeff r ((missed (b u) x).card - 1) else 0

def vary (x : World I) (i : I) (p : Point) : World I :=
  (x.1,fun j => if j=i then p else x.2 j)

def expense (r : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) (i : I) (u : U) :=
  if i∈missed (b u) x then weight r v b x u else 0

theorem vary_size (bk : I → Slot) (x : World I) (i : I) (p : Point) :
    (missed bk (vary x i p)).card =
      if p∈(bk i).val then ((missed bk x).erase i).card
      else ((missed bk x).erase i).card+1 := by
  have key : (missed bk (vary x i p)).erase i = (missed bk x).erase i := by
    ext j
    by_cases e : j=i <;> simp [e,missed_mem,vary]
  by_cases a : p∈(bk i).val
  · have m : i∉missed bk (vary x i p) := by simp [missed_mem,vary,a]
    rw [ite_eq_left a,←key,erase_eq_of_notMem m]
  · have m : i∈missed bk (vary x i p) := by simp [missed_mem,vary,a]
    rw [ite_eq_right a,←key,card_erase_add_one m]

theorem four_values (S : Slot) (a z : ℕ) :
    (∑ p : Point, if p∈S.val then a else z)=2*a+2*z := by
  rw [sum_ite]
  have yes : (univ.filter fun p => p∈S.val)=S.val := by ext;simp
  have no : (univ.filter fun p => p∉S.val)=S.valᶜ := by ext;simp
  rw [yes,no,sum_const,sum_const,card_compl,S.property,
    show Fintype.card Point=4 from by decide]
  simp

omit [Fintype U] in
theorem row_total (r : ℕ) (u : U) (i : I) (free : ¬inside (v u) (b u) x) :
    (∑ p : Point, count r v b (vary x i p) u) =
      2*count r v b x u + 2*expense r v b x i u := by
  by_cases e : v u=x.1
  · have pos : 0<(missed (b u) x).card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr (fun z => free (empty_box.mpr ⟨e,z⟩)))
    have same (p : Point) : v u=(vary x i p).1 := e
    simp only [count,expense,weight,ite_eq_left e,ite_eq_left (same _),vary_size,apply_ite (coeff r)]
    rw [four_values]
    by_cases m : i∈missed (b u) x
    · rw [ite_eq_left m,card_erase_of_mem m,Nat.sub_add_cancel pos,add_comm]
    · rw [ite_eq_right m,erase_eq_of_notMem m]
      have g : coeff r ((missed (b u) x).card+1)=0 := by
        simp [coeff,Nat.ne_of_gt pos]
      simp [g]
  · have same (p : Point) : v u≠(vary x i p).1 := e
    simp [count,expense,weight,e,same]

theorem balance (h : tight r v b) (free : vacant v b x) (i : I) :
    ∑ u, expense r v b x i u = r := by
  have key : (∑ p : Point, ∑ u, count r v b (vary x i p) u)=4*r := by
    unfold tight at h
    simp [h,show Fintype.card Point=4 from by decide]
  rw [sum_comm] at key
  simp only [fun u => row_total r u i (free u),sum_add_distrib,←mul_sum,h x] at key
  omega

#print axioms vary_size
#print axioms four_values
#print axioms row_total
#print axioms balance
end
end Sealed.Rate.Face
