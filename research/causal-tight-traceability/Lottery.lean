import Tickets
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

def raw (x : World I) := logbook x.1 x.2

theorem row_identifies : ∀ θ p q, (∀ s, row θ p s=row θ q s) → p=q := by decide

omit [Fintype I] in
theorem raw_injective [Nonempty I] : Function.Injective (raw (I:=I)) := by
  rintro ⟨θ,x⟩ ⟨τ,y⟩ eq
  let a := Classical.choice ‹Nonempty I›
  have sg : θ=τ := by
    have g := congrArg (extract a) eq
    simpa [raw,extracts] using g
  subst τ
  exact Prod.ext rfl (funext fun i => row_identifies θ _ _ (congrFun (congrFun eq i)))

def reconstruct (A : Archive I) : World I := Function.invFun raw A

omit [Fintype I] in
theorem recover [Nonempty I] (x : World I) : reconstruct (raw x)=x :=
  Function.leftInverse_invFun raw_injective x

abbrev Ticket (r : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) :=
  Σ u, Fin (give r v b x u)

def roll (h : tight r v b) (x : World I) :
    Fin (budget I r) ≃ Ticket r v b x :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sigma];simp [give_total h x])

def encode (h : tight r v b) : Draw I U (Fin (budget I r)) :=
  fun w A => (roll h (reconstruct A) w).1

theorem private_message [Nonempty I] (h : tight r v b) (x : World I)
    (w : Fin (budget I r)) : message (encode h w) x = (roll h x w).1 := by
  change (roll h (reconstruct (raw x)) w).1 = _
  rw [recover]

theorem exact_roll [Nonempty I] (h : tight r v b) :
    exactAt (encode h) (direct v b) := by
  intro w θ x _ B i
  let y : World I := (θ,x)
  have eq : v (message (encode h w) y)=y.1 := by
    rw [private_message]
    exact give_sign (Nat.zero_lt_of_lt (roll h y w).2.isLt)
  change (v (message (encode h w) y) ^^ B i) = (y.1 ^^ B i)
  rw [eq]

theorem count_bad (h : tight r v b) (x : World I) (i : I) :
    (univ.filter (fun w => i∈missed (b (roll h x w).1) x)).card≤2*r := by
  let bad (t : Ticket r v b x) := i∈missed (b t.1) x
  have eq : (univ.filter (fun w => i∈missed (b (roll h x w).1) x)).card =
      ∑ t : Ticket r v b x, flag ℕ (bad t) := by
    rw [←(roll h x).sum_comp]
    exact (flag_sum (R:=ℕ) (fun w => i∈missed (b (roll h x w).1) x)).symm
  rw [eq,Fintype.sum_sigma]
  refine le_trans ?_ (give_risk h x i)
  apply sum_le_sum
  intro u _
  by_cases e : i∈missed (b u) x <;> simp [bad,flag,e]

#print axioms row_identifies
#print axioms raw_injective
#print axioms recover
#print axioms private_message
#print axioms exact_roll
#print axioms count_bad
end
end Sealed.Rate.Face
