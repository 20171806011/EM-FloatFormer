import Line
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

def budget (I : Type) [Fintype I] (r : ℕ) := r*(Fintype.card I+r)

omit [Fintype U] in
theorem amortize (r : ℕ) (u : U) (free : ¬inside (v u) (b u) x) :
    2*weight r v b x u = r*count r v b x u + ∑ i, expense r v b x i u := by
  have eq : (∑ i, expense r v b x i u) =
      (missed (b u) x).card * weight r v b x u := by
    unfold expense
    rw [←sum_filter]
    have f : (univ.filter fun i => i∈missed (b u) x)=missed (b u) x := by ext;simp
    rw [f,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [eq]
  by_cases sign : v u=x.1
  · have e : 0<(missed (b u) x).card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr fun a => free (empty_box.mpr ⟨sign,a⟩))
    by_cases c : (missed (b u) x).card=1
    · simp [weight,sign,count,c,coeff,two_mul]
    by_cases d : (missed (b u) x).card=2
    · simp [weight,sign,count,d,coeff]
    have t : 1<(missed (b u) x).card-1 := by omega
    simp [weight,sign,count,c,coeff,Nat.ne_of_gt e,
      Nat.ne_of_gt t, Nat.ne_of_gt (lt_trans Nat.zero_lt_one t)]
  · simp [weight,count,sign]

theorem weight_sum (h : tight r v b) (free : vacant v b x) :
    (∑ u, 2*weight r v b x u) = budget I r := by
  simp only [fun u => amortize r u (free u),sum_add_distrib,←mul_sum,h x]
  rw [sum_comm]
  simp [fun i => balance h free i,budget,Nat.mul_add,Nat.add_comm,Nat.mul_comm]

omit [Fintype I] [Fintype U] in
theorem has_full (no : ¬vacant v b x) : ∃ u, inside (v u) (b u) x := by
  unfold vacant at no
  exact not_forall_not.mp no

def give (r : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) (u : U) :=
  if free : vacant v b x then 2*weight r v b x u else
    if u=Classical.choose (has_full free) then budget I r else 0

theorem give_total (h : tight r v b) (x : World I) :
    ∑ u, give r v b x u = budget I r := by
  by_cases f : vacant v b x
  · simpa [give,f] using weight_sum h f
  · simp [give,f]

omit [Fintype U] in
theorem give_sign {u : U} (pos : 0<give r v b x u) : v u=x.1 := by
  by_cases f : vacant v b x
  · by_contra ne
    simp [give,f,weight,ne] at pos
  · by_cases g : u=Classical.choose (has_full f)
    · rw [g]
      exact (Classical.choose_spec (has_full f)).1
    · simp [give,f,g] at pos

theorem give_risk (h : tight r v b) (x : World I) (i : I) :
    (∑ u, if i∈missed (b u) x then give r v b x u else 0)≤2*r := by
  by_cases f : vacant v b x
  · have eq (u : U) :
        (if i∈missed (b u) x then give r v b x u else 0)=2*expense r v b x i u := by
      by_cases y : i∈missed (b u) x <;> simp [expense,give,f,y]
    simp only [eq,←mul_sum,balance h f,le_refl]
  · have z (u : U) : (if i∈missed (b u) x then give r v b x u else 0)=0 := by
      by_cases g : u=Classical.choose (has_full f)
      · subst u
        have ok := Classical.choose_spec (has_full f)
        simp [missed_mem,ok.2 i]
      · simp [give,f,g]
    simp [z]

#print axioms amortize
#print axioms weight_sum
#print axioms has_full
#print axioms give_total
#print axioms give_sign
#print axioms give_risk
end
end Sealed.Rate.Face
