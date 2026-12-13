import Coordinates
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {Q : Board J} {x : J → K} {R : K}
def prediction (x : J → K) : Truth J := fun j => decide (0≤x j)
def misses (g u v : Truth J) := univ.filter (fun j => g j≠u j ∨ g j≠v j)

theorem two_fees (g u v : Truth J) (j : J) :
    fee (ideal g) j (u j)+2*fee (ideal g ∩ ideal u) j (v j) =
    4*(if g j≠u j ∨ g j≠v j then 1 else 0) := by
  simp only [fee,mem_inter,belongs]
  cases g j <;> cases u j <;> cases v j <;> decide

theorem exact_union (g u v : Truth J) :
    dist (ideal g) (ideal u)+2*dist (ideal g ∩ ideal u) (ideal v) =
      4*(misses g u v).card := by
  rw [physical_cost,physical_cost,misses,card_filter,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun j _ => two_fees g u v j)

theorem two_losses (a : K) (lo : -1≤a) (hi : a≤1) (u v : Bool) :
    2*((if decide (0≤a)≠u ∨ decide (0≤a)≠v then 1 else 0 : ℕ) : K) ≤
    loss a u + loss a v := by
  cases u <;> cases v <;> by_cases p : 0≤a <;>
    simp [loss,signBit,p] <;> linarith

omit [DecidableEq J] in
theorem union_cost (ok : box x) (u v : Truth J) :
    2*((misses (prediction x) u v).card : K)≤cost x u + cost x v := by
  rw [misses,card_filter,Nat.cast_sum,mul_sum,cost,cost,←sum_add_distrib]
  exact sum_le_sum (fun j _ => two_losses (x j) (ok j).1 (ok j).2 (u j) (v j))

def Worst (S : Book J) (Q : Board J) (w : Truth J) :=
  w∈S ∧ Fits S Q (dist Q (ideal w))

theorem worst_case (live : S.Nonempty) (Q : Board J) : ∃ w, Worst S Q w := by
  obtain ⟨w,m,g⟩ := exists_max_image S (fun u => dist Q (ideal u)) live
  exact ⟨w,m,g⟩

/-- Choose the better of two actual boards after two maximizations over targets.
The integer witness k gives a stronger bound than dropping the rounding. -/
theorem constructive (h : softFits S x R) {u v : Truth J}
    (hu : Worst S (ideal (prediction x)) u)
    (hv : Worst S (ideal (prediction x) ∩ ideal u) v) :
    ∃ k d : ℕ, (k : K)≤R ∧ 3*d≤4*k ∧
      (Fits S (ideal (prediction x)) d ∨ Fits S (ideal (prediction x) ∩ ideal u) d) := by
  have k := union_cost h.1 u v
  have l := h.2 u hu.1
  have r := h.2 v hv.1
  have total := exact_union (prediction x) u v
  by_cases left : dist (ideal (prediction x)) (ideal u)≤
      dist (ideal (prediction x) ∩ ideal u) (ideal v)
  · exact ⟨(misses (prediction x) u v).card,_,by linarith,by omega,Or.inl hu.2⟩
  exact ⟨(misses (prediction x) u v).card,_,by linarith,by omega,Or.inr hv.2⟩

theorem hard_bound (live : S.Nonempty) (h : softFits S x R) :
    ∃ k : ℕ, 3*radius S≤4*k ∧ (k : K)≤R := by
  obtain ⟨u,m⟩ := worst_case live (ideal (prediction x))
  obtain ⟨v,g⟩ := worst_case live (ideal (prediction x) ∩ ideal u)
  obtain ⟨k,d,low,high,sol⟩ := constructive h m g
  have fit : radius S≤d := sol.elim optimal optimal
  exact ⟨k,by omega,low⟩

#print axioms two_fees
#print axioms exact_union
#print axioms two_losses
#print axioms union_cost
#print axioms worst_case
#print axioms constructive
#print axioms hard_bound
end Reveal
