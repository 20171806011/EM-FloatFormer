import Together
namespace Sealed.Rate
open Finset
open scoped Classical
noncomputable section
variable {I U Ω Γ R : Type} [Fintype Ω] [Fintype Γ]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {μ : Law Ω R} {ν : Law Γ R}
  {E : Draw I U Ω} {D : Γ → Decoder I U}

/-- Independent encoder and decoder coins. A decoder sample chooses the
whole table of counterfactual responses, not just one successful answer. -/
def independentStrong (μ : Law Ω R) (ν : Law Γ R)
    (E : Draw I U Ω) (D : Γ → Decoder I U) :=
  (∀ w z, answers (unrestricted I) (E w) (D z)) ∧
    ∀ x B, 2<3*∑ w, μ.weight w*prob ν (fun z => ∀ i, pass (E w) (D z) x B i)

theorem good_draw (μ : Law Ω R) (f : Ω → R)
    (h : 2<3*∑ w, μ.weight w*f w) : ∃ w, 2<3*f w := by
  by_contra! bad
  have total : 3*∑ w, μ.weight w*f w≤2 := by
    calc
      _ = ∑ w, μ.weight w*(3*f w) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ w,μ.weight w*2 := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (bad w) (μ.nonneg w)
      _ = _ := by rw [←sum_mul,μ.total,one_mul]
  exact not_lt_of_ge total h

def points (ν : Law Γ R) (D : Γ → Decoder I U) (u : U) (i : I) :=
  (univ : Finset Point).filter fun p =>
    2<3*prob ν (fun z => p∈(pick (D z) u i).val)

/-- Only two points can have a strict two-thirds marginal in a random pair. -/
theorem strong_pair (ν : Law Γ R) (D : Γ → Decoder I U) (u : U) (i : I) :
    (points ν D u i).card≤2 := by
  let p (x : Point) (z : Γ) := x∈(pick (D z) u i).val
  have budget (T : Finset Point) : (∑ x∈T, prob ν (p x))≤2 := by
    have cap (z : Γ) : (∑ x∈T, flag R (p x z))≤2 := by
      let s := pick (D z) u i
      have sub : T.filter (fun x => p x z)⊆s.val := fun _ a => (mem_filter.mp a).2
      have le := (card_le_card sub).trans_eq s.property
      have eq : (∑ x∈T, flag R (p x z))=↑(T.filter (fun x => p x z)).card := by
        rw [←sum_boole]
        apply sum_congr rfl
        intro x _
        by_cases h : p x z <;> simp [flag,h]
      rw [eq]
      exact_mod_cast le
    calc
      _ = ∑ z, ν.weight z * (∑ x∈T, flag R (p x z)) := by
        simp only [prob,mul_sum];rw [sum_comm]
      _ ≤ ∑ z, ν.weight z*2 := sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (cap z) (ν.nonneg z)
      _ = _ := by rw [←sum_mul,ν.total,one_mul]
  by_contra! many
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (show 3≤(points ν D u i).card by omega)
  have a : (∑ _x∈T,(2:R))<∑ x∈T, 3*prob ν (p x) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun x m => (mem_filter.mp (sub m)).2
  rw [sum_const,nsmul_eq_mul,eq,←mul_sum] at a
  push_cast at a
  linarith [budget T]

theorem strong_full [Fintype I] [Nonempty I] [Fintype U]
    (h : independentStrong μ ν E D) : 2*2^Fintype.card I≤Fintype.card U := by
  let a := Classical.choice ‹Nonempty I›
  have ex : 0<prob ν (fun _ => True) := by
    rw [prob_true ν (fun _ => trivial)];exact zero_lt_one
  obtain ⟨z₀,_⟩ := positive_some ex
  choose book incl using fun u i => extend_pair _ (strong_pair ν D u i)
  have cover : covers (unrestricted I) (sign (D z₀) a) book := by
    intro θ x _
    let y : World I := (θ,x)
    obtain ⟨w,g⟩ := good_draw μ _ (h.2 y (fun _ => false))
    refine ⟨message (E w) y,knows_sign (h.1 w z₀) y a,?_⟩
    intro i
    apply incl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply lt_of_lt_of_le g
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact prob_mono _ (fun z b => (zero_report (h.1 w z) y i).mp (b i))
  exact projection_bound (id : I → I) (fun x => ⟨x,trivial,fun _ => rfl⟩) _ _ cover

#print axioms good_draw
#print axioms strong_pair
#print axioms strong_full
end
end Sealed.Rate
