import Fibre

noncomputable section
namespace Rare
variable {O : Type} [Fintype O]

structure SymmetricRow (O : Type) [Fintype O] where
  w : ℝ
  v : ℝ
  a : ℝ
  small : 0 < v
  large : v ≤ w
  amp : 0 < a
  cap : a ≤ 1/4
  count : 2 ≤ Fintype.card O
  norm : w + ((Fintype.card O:ℝ)-1)*v = 1

variable (Z : SymmetricRow O)

def symParam (n : 2 ≤ Fintype.card O) (r : ℝ) (u : 1 ≤ r) : SymmetricRow O where
  w := r/(r+Fintype.card O-1)
  v := 1/(r+Fintype.card O-1)
  a := 1/4
  small := by
    have e : 2 ≤ (Fintype.card O:ℝ) := by exact_mod_cast n
    exact div_pos one_pos (by linarith)
  large := by
    have e : 2 ≤ (Fintype.card O:ℝ) := by exact_mod_cast n
    exact div_le_div_of_nonneg_right u (by linarith)
  amp := by norm_num
  cap := le_rfl
  count := n
  norm := by
    have e : 2 ≤ (Fintype.card O:ℝ) := by exact_mod_cast n
    have a : 0 < r+Fintype.card O-1 := by linarith
    field_simp; ring

theorem live : 0 < Z.w := Z.small.trans_le Z.large

theorem less_one : Z.w < 1 := by
  have e : 2 ≤ (Fintype.card O:ℝ) := by exact_mod_cast Z.count
  linarith [Z.norm,mul_pos (show 0 < (Fintype.card O:ℝ)-1 by linarith) Z.small]

variable [DecidableEq O]
def bitAt (i o : O) : ℝ := if i=o then 1 else 0
def chance (i o : O) := Z.v+(Z.w-Z.v)*bitAt i o
def shiftAt (i o : O) := Z.a*(bitAt i o-Z.w)
def hits (S : Finset O) (o : O) : ℝ := if o ∈ S then 1 else 0

theorem unit_mark (i : O) : ∑ o, bitAt i o=1 := by simp [bitAt]

theorem chance_bounds (i o : O) : Z.v ≤ chance Z i o ∧ chance Z i o ≤ Z.w := by
  unfold chance bitAt
  split <;> constructor <;> linarith [Z.large]

theorem chance_total (i : O) : ∑ o, chance Z i o=1 := by
  simp only [chance,Finset.sum_add_distrib,← Finset.mul_sum,unit_mark,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  linarith [Z.norm]

theorem marked (i o : O) : chance Z i o*bitAt i o=Z.w*bitAt i o := by
  unfold chance bitAt
  split <;> ring

theorem centered_at (i : O) : ∑ o, chance Z i o * shiftAt Z i o=0 := by
  simp_rw [shiftAt,mul_left_comm (chance Z i _) Z.a,mul_sub,marked]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,unit_mark,← Finset.mul_sum,
    ← Finset.sum_mul,chance_total]
  ring

theorem scale_bound (i o : O) : |shiftAt Z i o| ≤ 1/4 := by
  rw [shiftAt,abs_mul,abs_of_pos Z.amp]
  have h : |bitAt i o - Z.w| ≤ 1 := by
    unfold bitAt
    split <;> rw [abs_le] <;> constructor <;> linarith [live Z,less_one Z]
  exact (mul_le_mul_of_nonneg_left h Z.amp.le).trans (by simpa using Z.cap)

theorem common_gain (i : O) :
    ∑ o, chance Z i o * (shiftAt Z i o)^2=Z.w*(1-Z.w)*Z.a^2 := by
  have loc (o : O) : chance Z i o * (shiftAt Z i o)^2 =
      (Z.a^2*Z.w*(1-2*Z.w))*bitAt i o+(Z.a^2*Z.w^2)*chance Z i o := by
    unfold chance shiftAt bitAt
    split <;> ring
  simp only [loc,Finset.sum_add_distrib,← Finset.mul_sum,unit_mark,chance_total]
  ring

def symmetricRead : Read O O where
  q := chance Z
  prob := fun i o => Z.small.le.trans (chance_bounds Z i o).1
  total := chance_total Z
  μ := shiftAt Z
  bounded := fun i o => (scale_bound Z i o).trans (by norm_num)
  fair := centered_at Z
  U := Z.w*(1-Z.w)*Z.a^2
  common := common_gain Z

theorem positive_atom (i o : O) (e : ℝ) (h : e=1 ∨ e= -1) :
    0 < (symmetricRead Z).q i o * (1/2 + e*(symmetricRead Z).μ i o) := by
  apply mul_pos (Z.small.trans_le (chance_bounds Z i o).1)
  change 0 < 1/2+e*shiftAt Z i o
  have q := abs_le.mp (scale_bound Z i o)
  rcases h with rfl|rfl <;> linarith

def baseMass (m : ℝ) := Z.w+(m-1)*Z.v
def shrink (m : ℝ) := Z.w / baseMass Z m
def formula (m : ℝ) := Z.w*Z.a^2*((m-1)*Z.v)/baseMass Z m
def code (S : Finset O) (o : O) := Z.a*(shrink Z S.card*hits S o - Z.w)

omit [DecidableEq O] in
theorem base_live {m : ℝ} (h : 1 ≤ m) : 0 < baseMass Z m :=
  add_pos_of_pos_of_nonneg (live Z) (mul_nonneg (sub_nonneg.mpr h) Z.small.le)

omit [DecidableEq O] [Fintype O] in
theorem one_card {S : Finset O} (p : S.Nonempty) : 1 ≤ (S.card:ℝ) := by
  exact_mod_cast Finset.card_pos.mpr p

theorem hits_sum (S : Finset O) : ∑ o, hits S o = (S.card:ℝ) := by
  simp [hits]

omit [Fintype O] in
theorem crossing (S : Finset O) (o : O) : ∑ i ∈ S, bitAt i o = hits S o := by
  simp [bitAt,hits]

theorem station {S : Finset O} (p : S.Nonempty) :
    stationary (symmetricRead Z) S (code Z S) := by
  intro o
  have loc (i : O) : chance Z i o * (code Z S o-shiftAt Z i o) =
      Z.a * (shrink Z S.card*hits S o*chance Z i o-Z.w*bitAt i o) := by
    rw [← marked Z i o,code,shiftAt]
    ring
  change ∑ i ∈ S, chance Z i o * (code Z S o-shiftAt Z i o) = 0
  simp only [loc,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [crossing]
  have m : ∑ i ∈ S, chance Z i o = S.card*Z.v+(Z.w-Z.v)*hits S o := by
    simp only [chance,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,crossing]
  rw [m]
  have c : shrink Z S.card*baseMass Z S.card=Z.w :=
    div_mul_cancel₀ _ (base_live Z (one_card p)).ne'
  unfold baseMass at c
  unfold hits
  split
  · rw [mul_one,mul_one,show (S.card:ℝ)*Z.v+(Z.w-Z.v) = Z.w+((S.card:ℝ)-1)*Z.v by ring,c]
    ring
  ring

theorem local_error {S : Finset O} {i : O} (a : i ∈ S) (o : O) :
    chance Z i o*(code Z S o-shiftAt Z i o)^2 =
      (Z.a^2*Z.v*(shrink Z S.card)^2)*hits S o +
      (Z.a^2*(Z.w*(1-shrink Z S.card)^2 - Z.v*(shrink Z S.card)^2))*bitAt i o := by
  by_cases e : i=o
  · subst o; simp only [code,shiftAt,hits,chance,bitAt,ite_eq_left a,ite_true];ring
  simp only [code,shiftAt,hits,chance,bitAt,ite_eq_right e]
  split <;> ring

theorem attained {S : Finset O} {i : O} (a : i ∈ S) :
    radius (symmetricRead Z) i (code Z S) = formula Z S.card := by
  change ∑ o, chance Z i o*(code Z S o-shiftAt Z i o)^2 = formula Z S.card
  simp only [local_error Z a,Finset.sum_add_distrib,← Finset.mul_sum,hits_sum,unit_mark]
  have p := (base_live Z (one_card (show S.Nonempty from ⟨i,a⟩))).ne'
  unfold formula shrink
  field_simp
  unfold baseMass
  ring

theorem symmetric_cell {S : Finset O} (p : S.Nonempty) (ε : ℝ) :
    (pure (symmetricRead Z) S ε ↔ formula Z S.card ≤ ε) ∧
    (random (symmetricRead Z) S ε ↔ formula Z S.card ≤ ε) :=
  exact_price _ p (station Z p) (fun _ a => attained Z a)

omit [DecidableEq O] in
theorem saturated : formula Z (Fintype.card O) = Z.w*(1-Z.w)*Z.a^2 := by
  rw [formula,baseMass,Z.norm,div_one]
  have t : ((Fintype.card O:ℝ)-1)*Z.v=1-Z.w := by linarith [Z.norm]
  rw [t];ring

omit [DecidableEq O] in
theorem symmetric_ratio : formula Z (Fintype.card O) =
    ((Fintype.card O:ℝ)-1)*(Z.w+Z.v)*formula Z 2 := by
  rw [formula,formula,baseMass,baseMass,Z.norm,div_one]
  have h : 0 < Z.w+Z.v := add_pos (live Z) Z.small
  norm_num
  field_simp

omit [DecidableEq O] in
theorem positive_two : 0 < formula Z 2 :=
  div_pos (mul_pos (mul_pos (live Z) (pow_pos Z.amp _))
    (mul_pos (by norm_num) Z.small)) (base_live Z (by norm_num))

end Rare
end

#print axioms Rare.live
#print axioms Rare.less_one
#print axioms Rare.unit_mark
#print axioms Rare.chance_bounds
#print axioms Rare.chance_total
#print axioms Rare.marked
#print axioms Rare.centered_at
#print axioms Rare.scale_bound
#print axioms Rare.common_gain
#print axioms Rare.positive_atom
#print axioms Rare.base_live
#print axioms Rare.one_card
#print axioms Rare.hits_sum
#print axioms Rare.crossing
#print axioms Rare.station
#print axioms Rare.local_error
#print axioms Rare.attained
#print axioms Rare.symmetric_cell
#print axioms Rare.saturated
#print axioms Rare.symmetric_ratio
#print axioms Rare.positive_two
