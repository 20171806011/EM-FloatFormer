import Toll
noncomputable section
namespace Gate
variable {I A : Type} (G : Game I A) [Fintype I] [Nonempty I] [DecidableEq A]

def mark (r : Bool) (a : A) : I :=
  if h : ∃ i, G.key r i=a then Classical.choose h else Classical.arbitrary I

def label (p : Plan A) (r : Bool) : I :=
  match p with
  | .stop _ => Classical.arbitrary I
  | .buy f =>
    match f r with
    | .stop _ => Classical.arbitrary I
    | .use a _ _ => mark G r a

def posted (d : I → ℝ) (z : ∀ i, 0 ≤ d i) : Quote A where
  start := 0
  price := fun r a => if ∃ i, G.key r i=a then U G*d (mark G r a) else U G
  first := le_rfl
  fee := by
    intro r a
    split
    · exact mul_nonneg (positive G).le (z _)
    exact (positive G).le

theorem mark_key (r : Bool) (i : I) : mark G r (G.key r i) = i := by
  let h : ∃ j, G.key r j=G.key r i := ⟨i,rfl⟩
  rw [mark,dite_eq_left h]
  have m := (G.exclusive r i (Classical.choose h)).mp
  apply m
  have g := (G.exclusive r (Classical.choose h) (Classical.choose h)).mpr rfl
  exact (congrArg (fun a => G.hit r a (Classical.choose h)) (Classical.choose_spec h)).symm.trans g

variable [Fintype A] (d : I → ℝ) (z : ∀ i, 0 ≤ d i)
theorem informed_floor (i : I) : U G*(1-d i) ≤ W G (posted G d z) i := by
  have b (r : Bool) : U G*(1-d i) ≤ V G (posted G d z) i r := by
    have h := cheap G (posted G d z) i r (G.key r i) ((G.exclusive _ _ _).mpr rfl)
    have eq : (posted G d z).price r (G.key r i)=U G*d i := by
      simp only [posted,mark_key,exists_apply_eq_apply,ite_true]
    rw [eq] at h
    exact le_max_of_le_right (by linarith)
  apply le_max_of_le_right
  rw [show (posted G d z).start=0 from rfl]
  linarith only [b false,b true]

variable (w : I → ℝ) (hw : boundedPrior d w)
omit [Fintype A] [DecidableEq A] [Nonempty I] in
theorem key_sum (r : Bool) (i : I) :
    ∑ j, w j*level G r (G.key r i) j=w i*G.u := by
  classical
  simp only [level,G.exclusive,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

omit [Fintype A] in
include hw in
theorem key_profit (r : Bool) (a : A) (x y : ℝ) :
    ∑ j, w j*branch G (posted G d z) j r (.use a x y) ≤
      U G*((w (mark G r a))^2 - d (mark G r a)) := by
  by_cases t : ∃ i, G.key r i=a
  · obtain ⟨i,rfl⟩ := t
    have f : (posted G d z).price r (G.key r i)=U G*d i := by
      simp only [posted,mark_key,exists_apply_eq_apply,ite_true]
    have p := best_forecast (w i*G.u) x y
    rw [forecast] at p
    simp only [branch,f,forecast,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
      ← Finset.sum_mul,key_sum,hw.2.1,mark_key,one_mul]
    unfold U
    linarith only [p]
  have d0 := (hw.2.2 (mark G r a))
  apply le_trans _ (mul_nonneg (positive G).le (sub_nonneg.mpr d0))
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (hw.1 i)
  have f : (posted G d z).price r a=U G := ite_eq_right t
  rw [branch,f,level,sub_nonpos]
  split
  · exact best_forecast _ _ _
  exact (best_forecast _ _ _).trans (by simpa using (positive G).le)

omit [Fintype A] in
include hw in
theorem plan_profit (p : Plan A) :
    2*(∑ i,w i*net G (posted G d z) i p) ≤
    U G*(∑ r : Bool, ((w (label G p r))^2 - d (label G p r))) := by
  cases p with
  | stop x =>
    apply le_trans _ (mul_nonneg (positive G).le
      (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hw.2.2 _)))
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw.1 i) (neg_nonpos.mpr (sq_nonneg x)))
  | buy f =>
    have b (r : Bool) : ∑ i,w i*branch G (posted G d z) i r (f r) ≤
        U G*((w (label G (.buy f) r))^2-d (label G (.buy f) r)) := by
      rw [label]
      cases f r with
      | stop x =>
        exact (Finset.sum_nonpos fun i _ =>
          mul_nonpos_of_nonneg_of_nonpos (hw.1 i) (neg_nonpos.mpr (sq_nonneg x))).trans
            (mul_nonneg (positive G).le (sub_nonneg.mpr (hw.2.2 _)))
      | use a x y => exact key_profit G d z w hw r a x y
    simp only [net,show (posted G d z).start=0 from rfl,sub_zero,
      div_eq_mul_inv,mul_add,← mul_assoc,← Finset.sum_mul,Finset.sum_add_distrib,Fintype.sum_bool]
    linarith only [b false,b true]

end Gate
end

#print axioms Gate.mark_key
#print axioms Gate.informed_floor
#print axioms Gate.key_sum
#print axioms Gate.key_profit
#print axioms Gate.plan_profit
