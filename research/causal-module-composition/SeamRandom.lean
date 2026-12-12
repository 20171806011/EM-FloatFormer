import SeamWitness

open Finset
open scoped Classical
noncomputable section
namespace Seam

/-- Private first-stage report. It leaves no writable wire, and cannot affect q. -/
def tossLaunch (a : Bool) (r : Channel Bool Bool) : Paths Unit Bool Unit (Bool × Bool) where
  w _ t := (1/2) * r.p t.1 t.2
  nn _ t := mul_nonneg (by norm_num) (r.nn _ _)
  norm _ := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,r.rows,mul_one]
    norm_num [Fintype.sum_bool]
  out _ t := t.1
  legal _ _ := True
  pay _ t := errBit t.2 t.1
  use _ t _ := bitCharge (if a then t.1 else !t.1)

/-- Skip with a constant guess, or buy with a response for each of the two possible bits.
An arbitrary lottery over these plans can depend on q, and is drawn before T is seen. -/
abbrev Ticket := Bool × Bool × Bool × Bool

def actionPay (q : Bool) (u : Ticket) (t : Bool) : ℝ :=
  errBit (if u.1 then (if t then u.2.2.1 else u.2.2.2) else u.2.1) (q && t)

def tossFinish (v : Channel Bool Ticket) : Paths Bool Unit Unit (Ticket × Bool) where
  w q z := v.p q z.1 * (1/2)
  nn q z := mul_nonneg (v.nn _ _) (by norm_num)
  norm q := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,v.rows,one_mul]
    norm_num [Fintype.sum_bool]
  out _ _ := ()
  legal _ _ := True
  pay q z := actionPay q z.1 z.2
  use _ z _ := bitCharge z.1.1

def tossA (a : Bool) (r : Channel Bool Bool) := summarize (tossLaunch a r)
def tossB (v : Channel Bool Ticket) := summarize (tossFinish v)

theorem toss_mass (a : Bool) (r : Channel Bool Bool) (q : Bool) :
    (tossA a r).p () q = 1/2 := by
  simp only [tossA,summarize,marked,tossLaunch,Fintype.sum_prod_type]
  rw [sum_comm]
  simpa [← mul_sum] using r.rows q

theorem toss_bill (a : Bool) (r : Channel Bool Bool) (q : Bool) :
    (tossA a r).peak () q () = bitCharge (if a then q else !q) := by
  have h : 0 < (tossA a r).p () q := by rw [toss_mass]; norm_num
  obtain ⟨⟨t,_⟩,_,e,bill⟩ := path_witness (tossLaunch a r) () h
  change t = q at e
  subst t
  exact bill

theorem toss_score_same (r : Channel Bool Bool) :
    (tossA true r).loss () = (tossA false r).loss () := rfl

theorem toss_bill_law (r : Channel Bool Bool) (f : ℕ → ℝ) :
    ∑ q, (tossA true r).p () q * f ((tossA true r).peak () q ()) =
    ∑ q, (tossA false r).p () q * f ((tossA false r).peak () q ()) := by
  simp only [Fintype.sum_bool,toss_mass,toss_bill]
  simp
  ring

theorem toss_head_nonneg (a : Bool) (r : Channel Bool Bool) : 0 ≤ (tossA a r).loss () := by
  dsimp only [tossA,summarize]
  apply sum_nonneg
  intro z _
  exact mul_nonneg ((tossLaunch a r).nn _ _) (by simp only [tossLaunch,errBit];split <;> norm_num)

theorem toss_tail_nonneg (v : Channel Bool Ticket) (q : Bool) : 0 ≤ (tossB v).loss q := by
  dsimp only [tossB,summarize]
  apply sum_nonneg
  intro z _
  exact mul_nonneg ((tossFinish v).nn _ _) (by
    have h (a b : Bool) : 0 ≤ errBit a b := by unfold errBit;split <;> norm_num
    exact h _ _)

theorem toss_tail_mass (v : Channel Bool Ticket) (q : Bool) : (tossB v).p q () = 1 := by
  simpa using (tossB v).norm q

theorem toss_ticket_bound (v : Channel Bool Ticket) (q : Bool) (b : ℕ) :
    (tossB v).peak q () () ≤ b ↔ ∀ u, 0 < v.p q u → bitCharge u.1 ≤ b := by
  simp only [tossB,summarize,Finset.sup_le_iff,fibre_mem,tossFinish]
  constructor
  · intro g u h
    exact g (u,true) ⟨mul_pos h (by norm_num),trivial⟩
  · rintro g ⟨u,t⟩ ⟨h,_⟩
    exact g u ((nonneg_product (v.nn q u) (by norm_num : (0:ℝ) ≤ 1/2)).mp h).1

def issue (p g : Bool → Bool) (d : Bool → Bool → Bool) (q : Bool) : Ticket :=
  (p q,g q,d q true,d q false)

theorem toss_head_pure (a : Bool) (r : Bool → Bool) :
    tossA a (deterministic r) = front a r := by
  apply kernel_ext
  · intro i q
    cases i
    rw [toss_mass,front_mass]
  · intro i
    simp [tossA,summarize,tossLaunch,front,launch]
  · intro i
    simp [tossA,deterministic,summarize,tossLaunch,front,launch,Fintype.sum_prod_type]
  · intro i q d _
    cases i
    cases d
    rw [toss_bill,front_bill]

theorem action_pure (p g : Bool → Bool) (d : Bool → Bool → Bool) (q t : Bool) :
    actionPay q (issue p g d q) t = (finish p g d).pay q t := by cases t <;> rfl

theorem toss_tail_pure (p g : Bool → Bool) (d : Bool → Bool → Bool) :
    tossB (deterministic (issue p g d)) = back p g d := by
  apply kernel_ext
  · intro q i
    cases i
    rw [toss_tail_mass,back_mass]
  · intro q
    simp [tossB,summarize,tossFinish,back,finish]
  · intro q
    change (∑ z : Ticket × Bool, (deterministic (issue p g d)).p q z.1 * (1/2) * actionPay q z.1 z.2) =
      ∑ t, (1/2) * (finish p g d).pay q t
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro t _
    simp [deterministic,ite_mul,action_pure]
  · intro q i b _
    cases i
    cases b
    rw [back_bill]
    have h : ∀ n, (tossB (deterministic (issue p g d))).peak q () () ≤ n ↔ bitCharge (p q) ≤ n := by
      intro n
      rw [toss_ticket_bound]
      simp only [deterministic_pos]
      simp [issue]
    exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem toss_skip (v : Channel Bool Ticket) (h : ∀ u, 0 < v.p true u → bitCharge u.1 ≤ 0) :
    (tossB v).loss true = 1 / 2 := by
  dsimp only [tossB,summarize,tossFinish]
  rw [Fintype.sum_prod_type]
  have total : ∑ u, v.p true u * (1/2) = 1/2 := by rw [← sum_mul,v.rows,one_mul]
  conv_rhs => rw [← total]
  apply sum_congr rfl
  intro u _
  rcases (v.nn true u).eq_or_lt with z|z
  · simp [← z]
  have f : u.1 = false := by
    cases e : u.1
    · rfl
    · have bad := h u z
      simp [bitCharge,e] at bad
  cases e : u.2.1 <;> norm_num [Fintype.sum_bool,actionPay,f,e,errBit]

def TossAlone (a : Bool) (b : ℕ) (e : ℝ) : Prop :=
  ∃ r : Channel Bool Bool, (∀ q, (tossA a r).peak () q () ≤ b) ∧ (tossA a r).loss () ≤ e

def TossJoined (a : Bool) (b : ℕ) (e : ℝ) : Prop :=
  ∃ r : Channel Bool Bool, ∃ v : Channel Bool Ticket,
    (tossA a r ⋄ tossB v).peak () () () ≤ b ∧ (tossA a r ⋄ tossB v).loss () ≤ e

theorem toss_isolated (a : Bool) (b : ℕ) (e : ℝ) : TossAlone a b e ↔ Alone a b e := by
  constructor
  · rintro ⟨r,h,g⟩
    apply (isolated_region a b e).mpr
    have k := h a
    rw [toss_bill] at k
    exact ⟨by cases a <;> simpa [bitCharge] using k,(toss_head_nonneg a r).trans g⟩
  · rintro ⟨r,h,g⟩
    exact ⟨deterministic r,by rw [toss_head_pure];exact h,by rw [toss_head_pure];exact g⟩

theorem toss_joined (a : Bool) (b : ℕ) (e : ℝ) : TossJoined a b e ↔ Solves a b e := by
  constructor
  · rintro ⟨r,v,h,g⟩
    apply (coupled_region a b e).mpr
    have hb (q : Bool) : bitCharge (if a then q else !q) + (tossB v).peak q () () ≤ b := by
      have k := (peak_bound _ _ _ _ _ _).mp h q (by rw [toss_mass];norm_num)
        (by rw [toss_tail_mass];norm_num)
      rw [toss_bill] at k
      exact k
    change (tossA a r).loss () + ∑ q, (tossA a r).p () q * (tossB v).loss q ≤ e at g
    rw [Fintype.sum_bool,toss_mass,toss_mass] at g
    have hh := toss_head_nonneg a r
    have ht := toss_tail_nonneg v false
    refine ⟨?_,?_,?_⟩
    · have k := hb a
      have y : bitCharge (if a then a else !a) = 1 := by cases a <;> rfl
      rw [y] at k
      omega
    · linarith [toss_tail_nonneg v true]
    · intro ha he
      subst a
      subst b
      have low : (tossB v).peak true () () ≤ 0 := by
        have k := hb true
        change 1 + (tossB v).peak true () () ≤ 1 at k
        omega
      rw [toss_skip v ((toss_ticket_bound _ _ _).mp low)] at g
      linarith
  · rintro ⟨r,p,g,d,h,e⟩
    refine ⟨deterministic r,deterministic (issue p g d),?_⟩
    rw [toss_head_pure,toss_tail_pure]
    exact ⟨h,e⟩

theorem randomized_separation :
    (∀ b e, TossAlone true b e ↔ TossAlone false b e) ∧
    (∀ e, TossJoined true 1 e ↔ 1 / 4 ≤ e) ∧ (∀ e, TossJoined false 1 e ↔ 0 ≤ e) := by
  simp only [toss_isolated,toss_joined]
  exact same_alone_strict_after_join

/-- Two blind commands must both match an unobserved binary entrance. With no memory
the second Bernoulli law is independent of the first. -/
def Blind (e₀ e₁ : ℝ) : Prop :=
  ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧
    1 - (1-p)*(1-q) ≤ e₀ ∧ 1 - p*q ≤ e₁

/-- If the first action is copied into a bit, the two second-stage rows may differ.
The bit is also enough to realize any stochastic dependence of two binary actions. -/
def Carried (e₀ e₁ : ℝ) : Prop :=
  ∃ p x y : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    1 - (1-p)*(1-x) ≤ e₀ ∧ 1 - p*y ≤ e₁

theorem blind_curve (e₀ e₁ : ℝ) :
    Blind e₀ e₁ ↔ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 1 - (1-u)^2 ≤ e₀ ∧ 1 - u^2 ≤ e₁ := by
  constructor
  · rintro ⟨p,q,hp,hp',hq,hq',e,f⟩
    refine ⟨(p+q)/2,by linarith,by linarith,?_,?_⟩ <;> nlinarith [sq_nonneg (p-q)]
  · rintro ⟨u,h,h',e,f⟩
    exact ⟨u,u,h,h',h,h',by simpa [pow_two] using e,by simpa [pow_two] using f⟩

theorem carried_region (e₀ e₁ : ℝ) :
    Carried e₀ e₁ ↔ 0 ≤ e₀ ∧ 0 ≤ e₁ ∧ 1 ≤ e₀ + e₁ := by
  constructor
  · rintro ⟨p,x,y,hp,hp',hx,_,_,hy',e,f⟩
    have h₀ : p ≤ e₀ := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hp')]
    have h₁ : 1-p ≤ e₁ := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hy')]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    refine ⟨min e₀ 1,0,1,le_min a (by norm_num),min_le_right _ _,by norm_num,
      by norm_num,by norm_num,by norm_num,?_,?_⟩
    · simp
    · rw [mul_one]
      exact sub_le_comm.mp (le_min (by linarith) (by linarith))

theorem blind_threshold (e : ℝ) :
    (Blind e e ↔ 3/4 ≤ e) ∧ (Carried e e ↔ 1/2 ≤ e) := by
  rw [blind_curve,carried_region]
  constructor
  · constructor
    · rintro ⟨u,h,h',a,b⟩
      rcases le_total u (1/2) with g|g
      · nlinarith [mul_nonneg h (sub_nonneg.mpr g)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr g)]
    intro h
    exact ⟨1/2,by norm_num,by norm_num,by linarith,by linarith⟩
  · constructor
    · rintro ⟨_,_,g⟩
      linarith
    intro h
    exact ⟨by linarith,by linarith,by linarith⟩

theorem absent_midpoint :
    Blind 0 1 ∧ Blind 1 0 ∧ ¬Blind (1/2) (1/2) ∧ Carried (1/2) (1/2) := by
  rw [(blind_threshold _).1,(blind_threshold _).2]
  refine ⟨(blind_curve _ _).mpr ⟨0,?_⟩,(blind_curve _ _).mpr ⟨1,?_⟩,?_,?_⟩ <;> norm_num

end Seam

#print axioms Seam.toss_mass
#print axioms Seam.toss_bill
#print axioms Seam.toss_score_same
#print axioms Seam.toss_bill_law
#print axioms Seam.toss_head_nonneg
#print axioms Seam.toss_tail_nonneg
#print axioms Seam.toss_tail_mass
#print axioms Seam.toss_ticket_bound
#print axioms Seam.toss_head_pure
#print axioms Seam.action_pure
#print axioms Seam.toss_tail_pure
#print axioms Seam.toss_skip
#print axioms Seam.toss_isolated
#print axioms Seam.toss_joined
#print axioms Seam.randomized_separation
#print axioms Seam.blind_curve
#print axioms Seam.carried_region
#print axioms Seam.blind_threshold
#print axioms Seam.absent_midpoint
