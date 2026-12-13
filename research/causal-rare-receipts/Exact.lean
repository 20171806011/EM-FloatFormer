import Pairs

-- Decoder
noncomputable section
namespace Rare

variable {H : Type} [Fintype H] [DecidableEq H]
variable {S : Finset H} {i : H}
variable (Z : Device H)


def divisor (m : ℝ) := Z.w+(m-1)*Z.v
def scale (m : ℝ) := Z.w*Z.s / divisor Z m
def decoder (S : Finset H) (o : Atom H) := scale Z S.card * imbalance S o

def cost (m : ℝ) := 2*Z.w*Z.s^2*(m-1)*divisor Z (Fintype.card H)/divisor Z m

omit [DecidableEq H] in
theorem positive_divisor {m : ℝ} (p : 1 ≤ m) : 0 < divisor Z m :=
  add_pos_of_pos_of_nonneg (wp Z) (mul_nonneg (sub_nonneg.mpr p) Z.low)

omit [DecidableEq H] [Fintype H] in
theorem card_pos (p : S.Nonempty) : (1:ℝ) ≤ S.card := by
  exact_mod_cast Finset.card_pos.mpr p

omit [DecidableEq H] in
theorem scale_mul {m : ℝ} (p : (1:ℝ) ≤ m) : scale Z m*divisor Z m=Z.w*Z.s :=
  div_mul_cancel₀ _ (positive_divisor Z p).ne'

theorem total_active (S : Finset H) (o : Atom H) :
    (∑ i ∈ S, mass Z i o)*imbalance S o=divisor Z S.card*imbalance S o := by
  simp only [mass,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  rw [add_mul,mul_assoc (Z.w-Z.v),column_active]
  unfold divisor; ring

theorem residual_zero (p : S.Nonempty) : stationary (sensor Z) S (decoder Z S) := by
  intro o
  have e (i : H) : mass Z i o*(Z.s*mark i o) = Z.w*Z.s*mark i o := by
    rw [mul_left_comm,active_mass]; ring
  change (∑ i ∈ S, mass Z i o*(decoder Z S o-Z.s*mark i o))=0
  simp only [mul_sub,e,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rw [(per_column S o).1,decoder,mul_left_comm,total_active,← mul_assoc,scale_mul Z (card_pos p)]
  ring

theorem local_expansion (a : i ∈ S) (o : Atom H) (x : ℝ) :
    mass Z i o*(x*imbalance S o-Z.s*mark i o)^2 =
      mass Z i o*(Z.s*mark i o)^2 +
      (x^2*(Z.w-Z.v)-2*x*Z.w*Z.s)*(mark i o*imbalance S o) +
      (Z.v*x^2)*(imbalance S o)^2 := by
  calc
    _ = mass Z i o*(Z.s*mark i o)^2 +
        x^2 * (mass Z i o*(imbalance S o)^2) -
        (2*x*Z.s)*(mass Z i o*mark i o)*imbalance S o := by ring
    _ = _ := by rw [active_mass]; unfold mass; rw [add_mul _ _ ((imbalance S o)^2),
      mul_assoc (Z.w-Z.v) ((mark i o)^2) ((imbalance S o)^2),mark_product a]; ring

theorem row_cost (a : i ∈ S) : radius (sensor Z) i (decoder Z S)=cost Z S.card := by
  let x := scale Z S.card
  change (∑ o, mass Z i o*(x*imbalance S o-Z.s*mark i o)^2)=cost Z S.card
  simp only [fun o => local_expansion Z a o x,Finset.sum_add_distrib,second_moment,
    ← Finset.mul_sum,cross a,norm_column]
  have p := card_pos (show S.Nonempty from ⟨i,a⟩)
  have y : x*divisor Z S.card=Z.w*Z.s := scale_mul Z p
  rw [cost,eq_div_iff (positive_divisor Z p).ne']
  have q : 2*((Fintype.card H:ℝ)-S.card)*(x*divisor Z S.card-Z.w*Z.s)^2=0 := by
    rw [y,sub_self]; ring
  unfold divisor at q
  unfold free divisor
  linarith only [q]

theorem exact_cell {ε : ℝ} (p : S.Nonempty) :
    (pure (sensor Z) S ε ↔ cost Z S.card ≤ ε) ∧
    (random (sensor Z) S ε ↔ cost Z S.card ≤ ε) :=
  exact_price _ p (residual_zero Z p) (fun _ a => row_cost Z a)

end Rare
end

-- Contamination
noncomputable section
namespace Rare

variable {H : Type} [Fintype H] [DecidableEq H]
variable {S : Finset H} {i : H}


structure Experiment (H : Type) [Fintype H] where
  ρ : ℝ
  two : 1 < (Fintype.card H:ℝ)
  lo : 0 ≤ ρ
  hi : ρ < 1

variable (E : Experiment H)

def base := (1-E.ρ)/(2*((Fintype.card H:ℝ)-1))
def dust := E.ρ/((Fintype.card H:ℝ)*((Fintype.card H:ℝ)-1))

omit [DecidableEq H] in
theorem base_pos : 0 < base E :=
  div_pos (sub_pos.mpr E.hi) (mul_pos (by norm_num) (sub_pos.mpr E.two))

omit [DecidableEq H] in
theorem dust_pos (p : 0 < E.ρ) : 0 < dust E :=
  div_pos p (mul_pos (zero_lt_one.trans E.two) (sub_pos.mpr E.two))

omit [DecidableEq H] in
theorem dust_nonneg : 0 ≤ dust E :=
  div_nonneg E.lo (mul_nonneg (zero_lt_one.trans E.two).le (sub_pos.mpr E.two).le)

def channel : Device H where
  w := base E+dust E
  v := dust E
  s := base E/(2*(base E+dust E))
  low := dust_nonneg E
  high := lt_add_of_pos_left _ (base_pos E)
  pos := div_pos (base_pos E)
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (base_pos E) (dust_nonneg E)))
  small := by
    apply (div_le_iff₀ (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg (base_pos E) (dust_nonneg E)))).mpr
    linarith [dust_nonneg E]
  norm := by
    have x : (Fintype.card H:ℝ) ≠ 0 := (zero_lt_one.trans E.two).ne'
    have y : (Fintype.card H:ℝ)-1 ≠ 0 := (sub_pos.mpr E.two).ne'
    unfold base dust
    field_simp
    ring

omit [DecidableEq H] in
theorem amplitude : (channel E).w*(channel E).s=base E/2 := by
  change (base E+dust E)*(base E/(2*(base E+dust E)))=_
  have q := add_pos_of_pos_of_nonneg (base_pos E) (dust_nonneg E)
  field_simp

theorem clean_mix (i : H) (o : Atom H) :
    (sensor (channel E)).q i o=dust E + base E*(mark i o)^2 := by
  change dust E+(base E+dust E-dust E)*(mark i o)^2=_
  ring

/-- e=1 for bit 1, e=-1 for bit 0. -/
theorem joint_resampling (i : H) (o : Atom H) (e : ℝ) :
    (sensor (channel E)).q i o * (1/2 + e*(sensor (channel E)).μ i o) =
      dust E/2 + base E*(mark i o)^2*((1+e*mark i o)/2) := by
  let Z := channel E
  change mass Z i o * (1/2+e*(Z.s*mark i o))=_
  have y : mass Z i o=dust E+base E*(mark i o)^2 := clean_mix E i o
  have x : Z.w*Z.s=base E/2 := amplitude E
  calc
    _ = mass Z i o/2 + e*(mass Z i o*mark i o)*Z.s := by ring
    _ = (dust E+base E*(mark i o)^2)/2 + e*(Z.w*Z.s)*mark i o := by
      rw [active_mass,y]; ring
    _ = _ := by rw [x]; rcases antisym i o with t|t|t <;> rw [t] <;> ring

theorem full_support (p : 0 < E.ρ) (i : H) (o : Atom H) (e : ℝ) (b : e=1 ∨ e= -1) :
    0 < (sensor (channel E)).q i o * (1/2 + e*(sensor (channel E)).μ i o) := by
  rw [joint_resampling]
  refine add_pos_of_pos_of_nonneg (half_pos (dust_pos E p))
    (mul_nonneg (mul_nonneg (base_pos E).le (sq_nonneg _)) ?_)
  rcases b with rfl|rfl <;> rcases antisym i o with t|t|t <;> rw [t] <;> norm_num

end Rare
end

#print axioms Rare.positive_divisor
#print axioms Rare.card_pos
#print axioms Rare.scale_mul
#print axioms Rare.total_active
#print axioms Rare.residual_zero
#print axioms Rare.local_expansion
#print axioms Rare.row_cost
#print axioms Rare.exact_cell
#print axioms Rare.base_pos
#print axioms Rare.dust_pos
#print axioms Rare.dust_nonneg
#print axioms Rare.amplitude
#print axioms Rare.clean_mix
#print axioms Rare.joint_resampling
#print axioms Rare.full_support
