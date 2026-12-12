import Policy
import Caps

namespace Buy
noncomputable section

structure Plan where
  order : Three
  noRead : Three
  fromA : Rule
  fromB : Rule

def Plan.run (p : Plan) (c : ℝ) (w z : Mat) :=
  p.order.avg (p.fromA.value (1/3) c w z)
    (p.fromB.value (1/3) c (tr w) (tr z)) (p.noRead.decide (1/3) 1 (1/4))

/-- a,b specify permission to start from that named source. A rule can
    always stop, or buy the other source after the first attempt. -/
def allowed (a b : Bool) (p : Plan) : Prop :=
  (a = true ∨ p.order.p = 0) ∧ (b = true ∨ p.order.q = 0)
def panel (w z : Mat) := audit nA hA nB hB w z

def guaranteeAt (a b : Bool) (c v : ℝ) :=
  ∃ p, allowed a b p ∧ ∀ w z, panel w z → v ≤ p.run c w z

def solved (a b : Bool) (c v : ℝ) :=
  guaranteeAt a b c v ∧
  (∃ w z, panel w z ∧ ∀ p, allowed a b p → p.run c w z ≤ v)

theorem max_choice {a b : Bool} {c x y : ℝ} (h : guaranteeAt a b c x)
    (k : guaranteeAt a b c y) : guaranteeAt a b c (max x y) := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem decline (a b : Bool) (c : ℝ) : guaranteeAt a b c 0 := by
  refine ⟨⟨keep,keep,always keep,always keep⟩,⟨Or.inr rfl,Or.inr rfl⟩,?_⟩
  intro w z _
  simp [Plan.run,Three.avg,Three.decide,keep]

def onlyA : Three := ⟨1,0,by norm_num,le_rfl,by norm_num⟩
def onlyB : Three := ⟨0,1,le_rfl,by norm_num,by norm_num⟩
def secret : Three := ⟨1/3,2/3,by norm_num,by norm_num,by norm_num⟩

theorem one_A (b : Bool) (c : ℝ) : guaranteeAt true b c (1/20-c) := by
  refine ⟨⟨onlyA,keep,always revise,always keep⟩,⟨Or.inl rfl,Or.inr rfl⟩,?_⟩
  rintro w z ⟨_,n,h,_,_⟩
  norm_num [Plan.run,Three.avg,onlyA,always_value,n,h,nA,hA,mass,bad,Three.decide,revise]

theorem one_B (a : Bool) (c : ℝ) : guaranteeAt a true c (1/18-c) := by
  refine ⟨⟨onlyB,keep,always keep,always abstain⟩,⟨Or.inr rfl,Or.inl rfl⟩,?_⟩
  rintro w z ⟨_,_,_,n,h⟩
  change rows (tr w) = nB at n
  change rows (tr z) = hB at h
  norm_num [Plan.run,Three.avg,onlyB,always_value,n,h,nB,hB,mass,bad,Three.decide,abstain]

theorem order_A (c : ℝ) : guaranteeAt true false c (23/360-29/15*c) := by
  refine ⟨⟨onlyA,keep, firstA (2/3) (by norm_num) (by norm_num),always keep⟩,
    ⟨Or.inl rfl,Or.inr rfl⟩,?_⟩
  intro w z ok
  simpa [Plan.run,Three.avg,onlyA,firstA_value] using (example_lower c w z ok).1

theorem order_B (c : ℝ) : guaranteeAt false true c (23/360-109/72*c) := by
  refine ⟨⟨onlyB,keep,always keep,firstB (1/3) (by norm_num) (by norm_num)⟩,
    ⟨Or.inr rfl,Or.inl rfl⟩,?_⟩
  intro w z ok
  simpa [Plan.run,Three.avg,onlyB,firstB_value] using (example_lower c w z ok).2.1

theorem order_mix (c : ℝ) : guaranteeAt true true c (23/360-533/360*c) := by
  refine ⟨⟨secret,keep,firstA 1 (by norm_num) le_rfl,firstB 0 le_rfl (by norm_num)⟩,
    ⟨Or.inl rfl,Or.inl rfl⟩,?_⟩
  intro w z ok
  have g := (example_lower c w z ok).2.2
  norm_num [Plan.run,Three.avg,secret,firstA_value,firstB_value,play] at g ⊢
  linarith

theorem controller_cap {a b : Bool} {c v : ℝ} {w z : Mat} (ok : panel w z)
    (ha : a = true → bayesA c w z ≤ v) (hb : b = true → bayesB c w z ≤ v)
    (p : Plan) (legal : allowed a b p) : p.run c w z ≤ max 0 v := by
  obtain ⟨_,n,h,m,g⟩ := ok
  let xa := p.fromA.value (1/3) c w z
  let xb := p.fromB.value (1/3) c (tr w) (tr z)
  let x0 := p.noRead.decide (1/3) 1 (1/4)
  have ta : p.order.p * xa ≤ p.order.p * max 0 v := by
    rcases legal.1 with a1|a1
    · apply mul_le_mul_of_nonneg_left _ p.order.np
      have z1 := Rule_ceiling p.fromA (1/3) c w z
      rw [n,h] at z1
      exact (z1.trans (ha a1)).trans (le_max_right _ _)
    · simp [a1]
  have tb : p.order.q * xb ≤ p.order.q * max 0 v := by
    rcases legal.2 with b1|b1
    · apply mul_le_mul_of_nonneg_left _ p.order.nq
      have z1 := Rule_ceiling p.fromB (1/3) c (tr w) (tr z)
      change rows (tr w) = nB at m
      change rows (tr z) = hB at g
      rw [m,g] at z1
      exact (z1.trans (hb b1)).trans (le_max_right _ _)
    · simp [b1]
  have d : x0 ≤ 0 := by
    have k := Three_envelope p.noRead (1/3) 1 (1/4)
    norm_num [gain,max_def] at k
    exact k
  have u : 0 ≤ 1-p.order.p-p.order.q := by linarith [p.order.pq]
  change p.order.p*xa + p.order.q*xb + (1-p.order.p-p.order.q)*x0 ≤ max 0 v
  linarith only [ta,tb,mul_le_mul_of_nonneg_left (d.trans (le_max_left 0 v)) u]

theorem solved_A {c : ℝ} (hc : 0 ≤ c) : solved true false c (max 0 (sureA c)) := by
  obtain ⟨w,z,ok,h⟩ := cap_A hc
  exact ⟨max_choice (decline _ _ _) (max_choice (one_A _ _) (order_A c)),
    w,z,ok,controller_cap ok (fun _ => h) (by simp)⟩

theorem solved_B {c : ℝ} (hc : 0 ≤ c) : solved false true c (max 0 (sureB c)) := by
  obtain ⟨w,z,ok,h⟩ := cap_B hc
  exact ⟨max_choice (decline _ _ _) (max_choice (one_B _ _) (order_B c)),
    w,z,ok,controller_cap ok (by simp) (fun _ => h)⟩

theorem solved_mixed {c : ℝ} (hc : 0 ≤ c) : solved true true c (max 0 (sureM c)) := by
  obtain ⟨w,z,ok,ha,hb⟩ := cap_mixed hc
  exact ⟨max_choice (decline _ _ _) (max_choice (one_B _ _) (order_mix c)),
    w,z,ok,controller_cap ok (fun _ => ha) (fun _ => hb)⟩

end
end Buy
#print axioms Buy.max_choice
#print axioms Buy.decline
#print axioms Buy.one_A
#print axioms Buy.one_B
#print axioms Buy.order_A
#print axioms Buy.order_B
#print axioms Buy.order_mix
#print axioms Buy.controller_cap
#print axioms Buy.solved_A
#print axioms Buy.solved_B
#print axioms Buy.solved_mixed
