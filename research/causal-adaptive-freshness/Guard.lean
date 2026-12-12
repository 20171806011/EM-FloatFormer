import Adapt
noncomputable section
namespace Transcript

-- Cross-multiplied conditional mean. Zero-mass prefixes impose 0 ≤ 0.
def fiber (P : Controller) (q a : Bool) (f : Bool → ℝ) :=
  av fun b => if P.first q b=a then f b else 0

def protectedAt (r c : ℝ) (P : Controller) (v : ℝ) :=
  (∀ q h, v ≤ beginScore P q h) ∧
  ∀ (q a z j : Bool) (h : World),
    v*fiber P q a (fun _ => 1) ≤
    fiber P q a (fun b => cash r c (P.next q b z j) (h j))

def localGoal (r c v : ℝ) := ∃ P, protectedAt r c P v

variable (r c : ℝ) (P : Controller) {v : ℝ}

theorem visible_fiber (q : Bool) (b : P.first q false≠P.first q true) (f : Bool → ℝ) :
    fiber P q (P.first q false) f=f false/2 := by
  simp [fiber,av,Ne.symm b]

theorem no_guard (a : P.first false false=P.first false true)
    (g : protectedAt r c P v) : v ≤ 0 := by
  have b := g.1 false (fun _ => !(P.first false true))
  simpa [beginScore,a,av,matchPay] using b

theorem guard_need (k : 0 ≤ c) (g : protectedAt r c P v) : v ≤ guard r c := by
  by_cases a : P.first false false=P.first false true
  · exact (no_guard r c P a g).trans (le_max_left _ _)
  let m := P.next false false false false
  have b := g.2 false (P.first false false) false false (fun _ => !(guess m))
  rw [visible_fiber _ _ a,visible_fiber _ _ a] at b
  have y : v ≤ cash r c m (!(guess m)) := by unfold m;linarith only [b]
  exact y.trans (missed r c k m)

def localBuy := decide (c < r)

theorem guard_low : low r c (localBuy r c)=guard r c := by
  by_cases h : c < r
  · simp [low,guard,localBuy,h,max_eq_right (sub_nonneg.mpr h.le)]
  simp [low,guard,localBuy,h,max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

theorem guaranteed (q : r ≤ 1/2) (x i : Bool) :
    guard r c ≤ cash r c (standard (localBuy r c) x) i := by
  rw [exact_move,modeled,← guard_low]
  split
  · exact ordered_move r c q _
  exact le_rfl

theorem branch_cost (q : r ≤ 1/2) (k : 0 ≤ c) :
    protectedAt r c (spread (localBuy r c)) (guard r c) := by
  constructor
  · intro j h
    rw [begins_fair _ _ (by simp [spread]),guard]
    exact max_le (by norm_num) (by linarith)
  intro j a z l h
  simp only [fiber,av,spread]
  cases a
  · simp
    linarith only [guaranteed r c q (pair false z l) (h l)]
  simp
  linarith only [guaranteed r c q (pair true z l) (h l)]

theorem local_iff (q : r ≤ 1/2) (k : 0 ≤ c) (x : ℝ) :
    localGoal r c x ↔ x ≤ guard r c := by
  constructor
  · rintro ⟨Q,h⟩
    exact guard_need r c Q k h
  intro h
  obtain ⟨t,e⟩ := branch_cost r c q k
  refine ⟨spread (localBuy r c),fun j b => h.trans (t j b),?_⟩
  intro j a z l b
  apply le_trans _ (e j a z l b)
  apply mul_le_mul_of_nonneg_right h
  cases a <;> norm_num [fiber,av,spread]

theorem sample :
    totalValue (1/2) 0=1 ∧ totalValue 0 0=3/4 ∧
    guard (1/2) 0=1/2 ∧ guard 0 0=0 ∧
    totalValue (1/2) (1/4)=3/4 ∧ guard (1/2) (1/4)=1/4 ∧
    totalValue (1/2) (3/8)=3/4 ∧ guard (1/2) (3/8)=1/8 := by
  norm_num [totalValue,bonus,guard]

end Transcript
end

#print axioms Transcript.visible_fiber
#print axioms Transcript.no_guard
#print axioms Transcript.guard_need
#print axioms Transcript.guard_low
#print axioms Transcript.guaranteed
#print axioms Transcript.branch_cost
#print axioms Transcript.local_iff
#print axioms Transcript.sample
