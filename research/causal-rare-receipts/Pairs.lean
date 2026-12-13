import Economics

-- Edges
noncomputable section
namespace Rare

abbrev Atom (H : Type) := {p : H × H // p.1 ≠ p.2}

variable {H : Type} [Fintype H] [DecidableEq H]
variable {S : Finset H} {i : H}


theorem offsum (f : H → H → ℝ) :
    (∑ o : Atom H, f o.val.1 o.val.2) = (∑ a, ∑ b, f a b) - ∑ a, f a a := by
  let s := (Finset.univ : Finset (H×H)).filter (fun p => p.1 ≠ p.2)
  have c (p : H×H) : p ∈ s ↔ p.1 ≠ p.2 := by simp [s]
  rw [← Finset.sum_subtype s c (fun p => f p.1 p.2)]
  unfold s
  rw [Finset.sum_filter,Fintype.sum_prod_type,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ x, if a ≠ x then f a x else 0) = _
  rw [← Finset.sum_erase_eq_sub (s:=Finset.univ) (f:=f a) (Finset.mem_univ a)]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp [ne_comm]

theorem count_atoms (H : Type) [Fintype H] [DecidableEq H] :
    (∑ _ : Atom H, (1:ℝ)) = (Fintype.card H:ℝ)*(Fintype.card H - 1 : ℝ) := by
  rw [offsum (fun _ _ : H => (1:ℝ))]
  simp; ring

def hit (i a : H) : ℝ := if i=a then 1 else 0
def mem (S : Finset H) (a : H) : ℝ := if a ∈ S then 1 else 0

def mark (i : H) (o : Atom H) := hit i o.val.1-hit i o.val.2
def imbalance (S : Finset H) (o : Atom H) := mem S o.val.1-mem S o.val.2

omit [Fintype H] in
theorem antisym (i : H) (o : Atom H) :
    mark i o = 0 ∨ mark i o=1 ∨ mark i o= -1 := by
  unfold mark hit; split <;> split <;> norm_num

omit [Fintype H] in
theorem nonloop (i : H) (o : Atom H) :
    (mark i o)^2=hit i o.val.1+hit i o.val.2 := by
  have e := o.property
  unfold mark hit; split <;> split <;> norm_num
  exact False.elim (e (by grind))

omit [Fintype H] in
theorem per_column (S : Finset H) (o : Atom H) :
    (∑ i ∈ S, mark i o)=imbalance S o ∧
    (∑ i ∈ S, (mark i o)^2)=mem S o.val.1+mem S o.val.2 := by
  constructor
  · simp [mark,hit,Finset.sum_sub_distrib,mem,imbalance]
  simp [nonloop,Finset.sum_add_distrib,hit,mem]

omit [Fintype H] in
theorem mark_product (a : i ∈ S) (o : Atom H) :
    (mark i o)^2*(imbalance S o)^2=mark i o*imbalance S o := by
  unfold mark imbalance hit mem
  split <;> split <;> split <;> split <;> norm_num <;> grind

theorem mark_total (i : H) : (∑ o : Atom H, mark i o)=0 := by
  unfold mark
  rw [offsum (fun a b => hit i a - hit i b)]
  simp [hit,Finset.sum_sub_distrib]

theorem self_norm (i : H) :
    (∑ o : Atom H, (mark i o)^2)=2*(Fintype.card H-1:ℝ) := by
  simp only [nonloop]
  rw [offsum (fun a b => hit i a + hit i b)]
  simp [hit,Finset.sum_add_distrib]
  ring

end Rare
end

-- Moments
noncomputable section
namespace Rare

variable {H : Type} [Fintype H] [DecidableEq H]
variable {S : Finset H} {i : H}


theorem covariance (f g : H → ℝ) :
    (∑ o : Atom H, (f o.val.1-f o.val.2)*(g o.val.1-g o.val.2)) =
    2*((Fintype.card H:ℝ)*(∑ a, f a*g a)-(∑ a, f a)*(∑ a, g a)) := by
  rw [offsum (fun a b => (f a-f b)*(g a-g b))]
  simp only [sub_self,zero_mul,Finset.sum_const_zero,sub_zero]
  have e (a : H) :
      (∑ b, (f a-f b)*(g a-g b)) =
      (Fintype.card H:ℝ)*(f a*g a) + (∑ b, f b*g b)
      - f a*(∑ b, g b) - g a*(∑ b, f b) := by
    have y : (Fintype.card H:ℝ)*(f a*g a)=(∑ _ : H, f a*g a) := by simp
    rw [y,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem total_mem (S : Finset H) : (∑ i, mem S i)=(S.card:ℝ) := by
  simp [mem]

theorem cross (a : i ∈ S) :
    (∑ o : Atom H, mark i o*imbalance S o)=2*((Fintype.card H:ℝ)-S.card) := by
  unfold mark imbalance
  rw [covariance,total_mem]
  have m : (∑ x, hit i x*mem S x)=1 := by simp [hit,mem,a]
  have h : (∑ x, hit i x)=1 := by simp [hit]
  rw [m,h]; ring

theorem norm_column (S : Finset H) :
    (∑ o : Atom H, (imbalance S o)^2)=2*((Fintype.card H:ℝ)-S.card)*S.card := by
  have m (x : H) : mem S x*mem S x=mem S x := by unfold mem; split <;> norm_num
  simp only [imbalance,pow_two,covariance,m,total_mem]; ring

omit [Fintype H] in
theorem column_active (S : Finset H) (o : Atom H) :
    (∑ i ∈ S, (mark i o)^2)*imbalance S o=imbalance S o := by
  rw [(per_column S o).2,imbalance]
  unfold mem; split <;> split <;> norm_num

end Rare
end

-- Device
noncomputable section
namespace Rare

variable {H A O W : Type}


structure Device (H : Type) [Fintype H] where
  w : ℝ
  v : ℝ
  s : ℝ
  low : 0 ≤ v
  high : v < w
  pos : 0 < s
  small : s ≤ 1/2
  norm : v*((Fintype.card H:ℝ)*(Fintype.card H-1:ℝ))+
    (w-v)*(2*(Fintype.card H-1:ℝ))=1

variable {H : Type} [Fintype H] [DecidableEq H]
variable {S : Finset H} {i : H}
variable (Z : Device H)

def mass (i : H) (o : Atom H) := Z.v + (Z.w-Z.v)*(mark i o)^2

def free (Z : Device H) := 2*(Fintype.card H-1:ℝ)*Z.w*Z.s^2

omit [DecidableEq H] in
theorem wp : 0 < Z.w := Z.low.trans_lt Z.high

theorem mass_lower (i : H) (o : Atom H) : Z.v ≤ mass Z i o :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr Z.high.le) (sq_nonneg _))

theorem mass_total (i : H) : (∑ o : Atom H, mass Z i o)=1 := by
  have t : (∑ _ : Atom H, Z.v)=Z.v*(∑ _ : Atom H, (1:ℝ)) := by simp [mul_comm]
  simp only [mass,Finset.sum_add_distrib,← Finset.mul_sum,self_norm,t,count_atoms,Z.norm]

theorem active_mass (i : H) (o : Atom H) : mass Z i o*mark i o=Z.w*mark i o := by
  unfold mass
  rcases antisym i o with z|z|z <;> rw [z] <;> ring

theorem mean_zero (i : H) : (∑ o, mass Z i o*(Z.s*mark i o))=0 := by
  have e (o : Atom H) : mass Z i o*(Z.s*mark i o)=(Z.w*Z.s)*mark i o := by
    rw [mul_left_comm,active_mass]; ring
  simp only [e,← Finset.mul_sum,mark_total,mul_zero]

theorem second_moment (i : H) : (∑ o, mass Z i o*(Z.s*mark i o)^2)=free Z := by
  have e (o : Atom H) : mass Z i o*(Z.s*mark i o)^2=Z.w*Z.s^2*(mark i o)^2 := by
    calc
      _ = (mass Z i o*mark i o)*(Z.s^2*mark i o) := by ring
      _ = _ := by rw [active_mass]; ring
  simp only [e,← Finset.mul_sum,self_norm,free]; ring

theorem bounded_mean (i : H) (o : Atom H) : |Z.s*mark i o| ≤ 1/2 := by
  rcases antisym i o with z|z|z <;> rw [z] <;> simp [abs_of_pos Z.pos] <;> simpa using Z.small

def sensor : Read H (Atom H) where
  q := mass Z
  prob i o := Z.low.trans (mass_lower Z i o)
  total := mass_total Z
  μ i o := Z.s*mark i o
  bounded := bounded_mean Z
  fair := mean_zero Z
  U := free Z
  common := second_moment Z

end Rare
end

#print axioms Rare.offsum
#print axioms Rare.count_atoms
#print axioms Rare.antisym
#print axioms Rare.nonloop
#print axioms Rare.per_column
#print axioms Rare.mark_product
#print axioms Rare.mark_total
#print axioms Rare.self_norm
#print axioms Rare.covariance
#print axioms Rare.total_mem
#print axioms Rare.cross
#print axioms Rare.norm_column
#print axioms Rare.column_active
#print axioms Rare.wp
#print axioms Rare.mass_lower
#print axioms Rare.mass_total
#print axioms Rare.active_mass
#print axioms Rare.mean_zero
#print axioms Rare.second_moment
#print axioms Rare.bounded_mean
