import Masks
namespace Reveal
open Finset
variable {k T : ℕ}

def mainBill (Q : Board (Rows k)) (s : Bool) (A : Finset (Main k)) :=
  ∑ j, fee Q (.inl j) (if j∈A then !s else s)
def auxBill (Q : Board (Rows k)) (s : Bool) :=
  ∑ j, fee Q (.inr j) s
def guesses (Q : Board (Rows k)) (s : Bool) : Finset (Main k) :=
  univ.filter (fun j => (.inl j,s)∈Q ∧ (.inl j,!s)∉Q)

theorem bill (Q : Board (Rows k)) (e : Case k) :
    dist Q (ideal (direction e))=mainBill Q e.major e.err+auxBill Q e.spare := by
  rw [physical_cost,Fintype.sum_sum_type]
  rfl

theorem opposite_fee {J : Type} [DecidableEq J] (Q : Board J) (j : J) :
    fee Q j true+fee Q j false=2 := by
  by_cases a : (j,true)∈Q <;> by_cases c : (j,false)∈Q <;> simp [fee,a,c]

theorem adverse (Q : Board (Rows k)) :
    ∃ s, 8*k+1≤dist Q (ideal (direction (cleanCase k s))) := by
  have count : dist Q (ideal (direction (cleanCase k true)))+
      dist Q (ideal (direction (cleanCase k false)))=2*(8*k+1) := by
    rw [physical_cost,physical_cost,←sum_add_distrib]
    have g (j : Rows k) : fee Q j (direction (cleanCase k true) j)+
        fee Q j (direction (cleanCase k false) j)=2 := by
      cases j <;> simpa [direction,cleanCase] using opposite_fee Q _
    simp only [g,sum_const,card_univ,row_size,nsmul_eq_mul,Nat.cast_id]
    omega
  by_cases h : 8*k+1≤dist Q (ideal (direction (cleanCase k true)))
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

theorem adverse_aux (Q : Board (Rows k)) : ∃ c, 4*k+1≤auxBill Q c := by
  have g : auxBill Q true+auxBill Q false=(4*k+1)*2 := by
    unfold auxBill
    rw [←sum_add_distrib]
    simp [opposite_fee,Aux]
  by_cases h : 4*k+1≤auxBill Q true
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

theorem target_errors (Q : Board (Rows k)) (s : Bool) {E : Finset (Main k)}
    (sub : E⊆guesses Q s) : mainBill Q s E=mainBill Q s ∅+2*E.card := by
  have n : (∑ j, if j∈E then 1 else 0)=E.card := by
    rw [←card_filter,filter_mem_eq_inter,univ_inter]
  rw [mainBill,mainBill,←n,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j∈E
  · obtain ⟨a,c⟩ := (mem_filter.mp (sub h)).2
    simp [h,fee,a,c]
  simp [h]

theorem no_gain (Q : Board (Rows k)) (s : Bool) :
    4*k≤mainBill Q s (guesses Q s) := by
  have h : 4*k=∑ _j : Main k, (1 : ℕ) := by simp
  rw [h,mainBill]
  apply sum_le_sum
  intro j _
  by_cases a : (Sum.inl j,s)∈Q <;> by_cases c : (Sum.inl j,!s)∈Q <;>
    simp [guesses,fee,a,c]

theorem obstruct (Q : Board (Rows k)) (s : Bool)
    (low : 6*k+1≤dist Q (ideal (direction (cleanCase k s)))) :
    ∃ e : Case k, e.major=s ∧ 8*k+1≤dist Q (ideal (direction e)) := by
  by_cases g : k≤(guesses Q s).card
  · obtain ⟨E,sub,n⟩ := exists_subset_card_eq g
    refine ⟨⟨s,s,E,n.le⟩,rfl,?_⟩
    simp only [bill,cleanCase,target_errors Q s sub,n] at low ⊢
    omega
  obtain ⟨c,h⟩ := adverse_aux Q
  refine ⟨⟨s,c,guesses Q s,by omega⟩,rfl,?_⟩
  rw [bill]
  exact add_le_add (no_gain Q s) h |>.trans' (by omega)

theorem collision {z} (ok : EndB (stream k) 1 T z) : 11*k+1≤T := by
  have budget0 := budget ok (cleanCase k true)
  rw [row_size,Nat.one_mul] at budget0
  obtain ⟨s,h⟩ := adverse (z (cleanCase k true) k)
  let u := cleanCase k s
  rw [ok.causal _ _ u (same_start _ _)] at h
  change 8*k+1≤dist (z u k) (ideal (direction u)) at h
  have travel0 := bounded_path (z u) (ok.speed u) (show k≤3*k by omega) (by omega)
  have via := triangle (z u k) (z u (3*k)) (ideal (direction u))
  obtain ⟨e,m,g⟩ := obstruct (z u (3*k)) s (by change 6*k+1≤dist _ (ideal (direction u));omega)
  have w := travel ok e (show 3*k≤T by omega)
  rw [ok.causal _ _ u (same_group m),Nat.one_mul] at w
  change dist (z u (3*k)) (ideal (direction e))≤T-3*k at w
  omega

#print axioms bill
#print axioms opposite_fee
#print axioms adverse
#print axioms adverse_aux
#print axioms target_errors
#print axioms no_gain
#print axioms obstruct
#print axioms collision
end Reveal
