import Threshold
namespace Sealed.Rate
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype Ω] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {c : R} {μ : Law Ω R} {E : Draw I U Ω}

/-- A single sampled tape fixes the old encoder and the entire decoder table.
This lower-bound model even allows shared randomness. -/
def joint (μ : Law Ω R) (E : Draw I U Ω) (D : Ω → Decoder I U) (c : R) :=
  (∀ w, answers (unrestricted I) (E w) (D w)) ∧
  ∀ x B, c≤prob μ (fun w => ∀ i, pass (E w) (D w) x B i)

omit [IsStrictOrderedRing R] in
theorem positive_some {p : Ω → Prop} (a : 0<prob μ p) : ∃ w, p w := by
  by_contra! none
  have z : prob μ p=0 := by simp [prob,flag,none]
  exact not_lt_of_ge z.le a

omit [IsStrictOrderedRing R] in
theorem fixed_joint_cover {D : Decoder I U}
    (h : joint μ E (fun _ => D) c) (pos : 0<c) (a : I) :
    covers (unrestricted I) (sign D a) (pick D) := by
  intro θ x _
  let y : World I := (θ,x)
  obtain ⟨w,g⟩ := positive_some (lt_of_lt_of_le pos (h.2 y (fun _ => false)))
  exact ⟨message (E w) y,knows_sign (h.1 w) y a,
    fun i => (zero_report (h.1 w) y i).mp (g i)⟩

omit [IsStrictOrderedRing R] in
theorem fixed_joint [Fintype I] [Nonempty I] [Fintype U] {D : Decoder I U}
    (h : joint μ E (fun _ => D) c) (pos : 0<c) :
    2*2^Fintype.card I≤Fintype.card U :=
  projection_bound (id : I → I) (fun z => ⟨z,trivial,fun _ => rfl⟩) _ _
    (fixed_joint_cover h pos (Classical.choice ‹Nonempty I›))

variable [Fintype I] [DecidableEq I] [Fintype U]

theorem joint_slice (e : Encoder I U) (D : Decoder I U) (a : I)
    (h : answers (unrestricted I) e D) :
    (∑ x : World I, flag ℕ (∀ i, pass e D x (fun _ => false) i))≤
      Fintype.card U*2^Fintype.card I := by
  refine le_trans ?_ (all_mass (sign D a) (pick D))
  apply sum_le_sum
  intro x _
  by_cases yes : ∀ i, pass e D x (fun _ => false) i
  · have p : inside (sign D a (message e x)) (pick D (message e x)) x :=
      ⟨knows_sign h x a,fun i => (zero_report h x i).mp (yes i)⟩
    have g := single_le_sum
      (f:=fun u => flag ℕ (inside (sign D a u) (pick D u) x))
      (fun _ _ => Nat.zero_le _) (mem_univ (message e x))
    rw [flag_yes yes]
    rwa [flag_yes p] at g
  · rw [flag_no yes];exact Nat.zero_le _

theorem joint_lower [Nonempty I] {D : Ω → Decoder I U}
    (h : joint μ E D c) :
    c * (2*2^Fintype.card I)≤(Fintype.card U : R) := by
  let a := Classical.choice ‹Nonempty I›
  let good (x : World I) (w : Ω) := ∀ i, pass (E w) (D w) x (fun _ => false) i
  have each (w : Ω) : (∑ x : World I,flag R (good x w)) ≤ ↑(Fintype.card U*2^Fintype.card I) := by
    have q := joint_slice _ _ a (h.1 w)
    rw [flag_sum]
    rw [flag_sum,Nat.cast_id] at q
    exact Nat.cast_le.mpr q
  have total : ∑ _x : World I, c ≤ ↑(Fintype.card U*2^Fintype.card I) := by
    calc
      _ ≤ ∑ x, prob μ (good x) := sum_le_sum fun x _ => h.2 x _
      _ = ∑ w, μ.weight w * (∑ x,flag R (good x w)) := by
        simp only [prob,mul_sum];rw [sum_comm]
      _ ≤ ∑ w, μ.weight w * ↑(Fintype.card U*2^Fintype.card I) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (each w) (μ.nonneg _)
      _ = _ := by rw [←sum_mul,μ.total,one_mul]
  rw [sum_const,card_univ,nsmul_eq_mul,world_card] at total
  push_cast at total
  apply le_of_mul_le_mul_right _ (show (0:R)<2^Fintype.card I by positivity)
  calc
    _ = 2*2^Fintype.card I*2^Fintype.card I*c := by ring
    _ ≤ _ := total

#print axioms positive_some
#print axioms fixed_joint_cover
#print axioms fixed_joint
#print axioms joint_slice
#print axioms joint_lower
end
end Sealed.Rate
