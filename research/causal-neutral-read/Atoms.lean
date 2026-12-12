import Dual
noncomputable section
namespace Gate

variable {Ω I : Type} [Fintype Ω] [DecidableEq Ω]
variable (v : Ω) (r : ℝ)
def atom : Option Ω → ℝ
  | none => r
  | some x => if x=v then 1-r else 1

def luck (j : Option Ω) := cutoff (Fintype.card Ω) r / atom v r j

omit [Fintype Ω] in
theorem atom_pos (p : 0 < r) (q : r ≤ 1/2) (j : Option Ω) : 0 < atom v r j := by
  cases j with
  | none => exact p
  | some x => rw [atom];split <;>linarith

theorem atom_top (x y : ℝ) :
    (∑ j : Ω, if j=v then x else y)=(Fintype.card Ω:ℝ)*y+(x-y) := by
  have a (j : Ω) : (if j=v then x else y)=y+(if j=v then x-y else 0) := by
    split <;>ring
  simp only [a,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem atom_mass :
    ∑ j : Option Ω,atom v r j=(Fintype.card Ω:ℝ) := by
  rw [Fintype.sum_option]
  simp only [atom,atom_top]
  ring

theorem lucky (m : 2 ≤ (Fintype.card Ω:ℝ)) (p : 0 < r) (q : r ≤ 1/2) :
    valid (luck v r) := by
  have g := positive_cut r m p q
  refine ⟨fun j => (div_pos g.1 (atom_pos v r p q j)).le,?_⟩
  rw [Fintype.sum_option]
  unfold luck
  have t (j : Ω) : cutoff (Fintype.card Ω) r / atom v r (some j)=
      if j=v then cutoff (Fintype.card Ω) r /(1-r) else cutoff (Fintype.card Ω) r := by
    rw [atom];split <;>simp
  simp only [t,atom_top]
  rw [atom]
  apply Eq.trans _ g.2
  ring

theorem weighted_square (m : 2 ≤ (Fintype.card Ω:ℝ)) (p : 0 < r) (q : r ≤ 1/2) :
    ∑ j : Option Ω, atom v r j*(luck v r j)^2=cutoff (Fintype.card Ω) r := by
  have b (j : Option Ω) : atom v r j*(luck v r j)^2 =
      cutoff (Fintype.card Ω) r * luck v r j := by
    rw [sq,← mul_assoc]
    congr 1
    exact mul_div_cancel₀ _ (atom_pos v r p q j).ne'
  simp only [b,← Finset.mul_sum,(lucky v r m p q).2,mul_one]

theorem weight_expand (f : Option Ω → ℝ) :
    ∑ j : Option Ω,atom v r j * f j =
      (∑ x : Ω,f (some x)) + r*(f none-f (some v)) := by
  rw [Fintype.sum_option]
  have e (x : Ω) : atom v r (some x)*f (some x) =
      f (some x)-(if x=v then r*f (some x) else 0) := by
    rw [atom]
    split <;> ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]
  rw [atom]
  ring

def address (H L : Ω → I) : Option Ω → I
  | .none => L v
  | .some x => H x

theorem credit_one (H L : Ω → I) (w : I → ℝ) :
    credit r w H L {v} = ∑ j : Option Ω,atom v r j*(w (address v H L j))^2 := by
  rw [weight_expand v r (fun j => (w (address v H L j))^2)]
  simp only [credit,Finset.sum_add_distrib,Finset.mem_singleton,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,address]

variable [Fintype I] [DecidableEq I]
theorem private_one (H L : Ω → I) (m : 2 ≤ (Fintype.card Ω:ℝ))
    (s : Fintype.card I=Fintype.card Ω+1) (p : 0 < r) (q : r ≤ 1/2) :
    ∃ w : I → ℝ, valid w ∧ credit r w H L {v} ≤ cutoff (Fintype.card Ω) r := by
  let f := address v H L
  by_cases h : Function.Surjective f
  · have b := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨h,by rw [Fintype.card_option,s]⟩
    let e := Equiv.ofBijective f b
    let w := fun i => luck v r (e.symm i)
    refine ⟨w,⟨fun i => (lucky v r m p q).1 _,?_⟩,?_⟩
    · exact (e.symm.sum_comp (luck v r)).trans (lucky v r m p q).2
    rw [credit_one]
    change (∑ j,atom v r j * (luck v r (e.symm (e j)))^2) ≤ _
    simp only [Equiv.symm_apply_apply,weighted_square v r m p q,le_refl]
  have d : ∃ i, ∀ x, f x≠i := by
    by_contra g
    apply h
    intro i
    by_contra w
    exact g ⟨i,fun j e => w ⟨j,e⟩⟩
  obtain ⟨i,t⟩ := d
  refine ⟨fun j => if j=i then 1 else 0,⟨fun j => by dsimp;split <;> norm_num,by simp⟩,?_⟩
  rw [credit_one]
  change (∑ j,atom v r j * (if f j=i then (1:ℝ) else 0)^2) ≤ _
  simpa [t] using (positive_cut r m p q).1.le

end Gate
end

#print axioms Gate.atom_pos
#print axioms Gate.atom_top
#print axioms Gate.atom_mass
#print axioms Gate.lucky
#print axioms Gate.weighted_square
#print axioms Gate.weight_expand
#print axioms Gate.credit_one
#print axioms Gate.private_one
