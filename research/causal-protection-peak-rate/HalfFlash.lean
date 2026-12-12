import TimedBlend
namespace Reveal
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {O : Type} {U : Supply} {d s T p : ℕ} {tag : Fin d → O} {G : Finset (Fin d)}

def halfLight (G : Finset (Fin d)) (j : Fin d) : K := if j∈G then 1/2 else 0

theorem light_range (G : Finset (Fin d)) (j : Fin d) :
    0≤halfLight (K:=K) G j ∧ halfLight (K:=K) G j≤1/2 := by
  unfold halfLight
  split <;> norm_num

theorem light_total (F : Type) [Field F] [CharZero F] (count : G.card=2*p) :
    ∑ j,halfLight (K:=F) G j=(p:F) := by
  unfold halfLight
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,count,nsmul_eq_mul]
  push_cast
  ring

theorem light_reach (count : G.card=2*p) :
    gap (0 : Fin d → K) (halfLight G)≤(p:K) := by
  rw [←light_total K count,gap]
  apply sum_le_sum
  intro i _
  simp [abs_of_nonneg (light_range (K:=K) G i).1]

theorem light_finish (count : G.card=2*p) (x : Fin d) :
    cost (halfLight (K:=K) G) (singleSign x)+p≤(d:K)+1 := by
  have lo : cost (halfLight (K:=K) G) (singleSign x)≤
      ∑ j, (1-halfLight (K:=K) G j+(if j=x then (1:K) else 0)) := by
    apply sum_le_sum
    intro j _
    by_cases h : j=x
    · simp [singleSign,h,loss,signBit]
      linarith [(light_range (K:=K) G x).2]
    simp [loss,singleSign,h,signBit]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,light_total K count,sum_ite_eq',ite_eq_left (mem_univ _)] at lo
  linarith

theorem flash_soft (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (inj : Function.Injective tag) (off : O)
    (pos : 0<U s) (room : 2*U s≤d) (bill : d+1≤U T) :
    ∃ q : Fin d → ℕ → Fin d → F, SoftOn (flash s tag off) U T q := by
  obtain ⟨G,_,n⟩ := exists_subset_card_eq
    (show 2*U s≤(univ : Finset (Fin d)).card by simpa using room)
  refine ⟨_,two_legs_soft (a:=halfLight G) pos (by omega) ?_ (light_reach n) ?_ ?_⟩
  · intro j
    have h := light_range (K:=F) G j
    constructor <;> linarith
  · intro x
    change cost (halfLight (K:=F) G) (singleSign x)≤_
    rw [Nat.cast_sub (by omega)]
    have b : (d:F)+1≤U T := by exact_mod_cast bill
    linarith [light_finish (K:=F) n x]
  intro i a x y same
  have h : x=y := inj (by simpa [flash] using same s a)
  rw [h]

#print axioms light_range
#print axioms light_total
#print axioms light_reach
#print axioms light_finish
#print axioms flash_soft
end Reveal
