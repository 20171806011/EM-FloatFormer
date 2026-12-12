import Guard
noncomputable section
namespace Transcript

-- Both numbers are required of ONE and the same deterministic controller.
def joint (r c x v : ℝ) := ∃ P : Controller,
  protectedAt r c P v ∧ ∀ (q : Bool) (h : World) (w : Watch), x ≤ score r c P q h w

def frontier (r c v : ℝ) := if 0 < v then 3/4 + (r/2-c) else totalValue r c
def jointBuy (r c v : ℝ) := if 0 < v then true else switchOn r c

variable (r c : ℝ) (P : Controller) {v x : ℝ}

theorem must_split (e : 0 < v) (g : protectedAt r c P v) (q : Bool) :
    P.first q false ≠ P.first q true := by
  intro a
  have b := g.1 q (fun _ => !(P.first q true))
  have t : v ≤ 0 := by simpa [beginScore,a,av,matchPay] using b
  exact (not_lt.mpr t) e

theorem fiber_split (q : Bool) (a : P.first q false≠P.first q true)
    (b : Bool) (f : Bool → ℝ) : fiber P q (P.first q b) f=f b/2 := by
  cases b
  · exact visible_fiber P q a f
  simp [fiber,av,a]

theorem must_use (k : 0 ≤ c) (e : 0 < v) (g : protectedAt r c P v) (q b z j : Bool) :
    useful (P.next q b z j)=true := by
  let m := P.next q b z j
  have a := must_split r c P e g q
  have t := g.2 q (P.first q b) z j (fun _ => !(guess m))
  rw [fiber_split P q a,fiber_split P q a] at t
  have h : v ≤ cash r c m (!(guess m)) := by unfold m;linarith only [t]
  have d := h.trans (prune r c k m _)
  have n : guess m ≠ !(guess m) := by cases guess m <;> decide
  rw [modeled,ite_eq_right n] at d
  change useful m = true
  cases l : useful m
  · rw [l] at d
    simp [low] at d
    linarith
  rfl

theorem both_use (q : r ≤ 1/2) (k : 0 ≤ c) (m n : Move)
    (a : useful m=true) (b : useful n=true) :
    (four fun i j => min (cash r c m i) (cash r c n j)) ≤ 1/4 + (r/2-c) := by
  have y := four_mono fun i j => min_le_min (prune r c k m i) (prune r c k n j)
  rw [labels,a,b,diagonal r c q] at y
  simp only [high,low,ite_true] at y
  linarith

theorem guarded_ceiling (q : r ≤ 1/2) (k : 0 ≤ c) (e : 0 < v)
    (g : protectedAt r c P v) (s : ∀ (h : World) (w : Watch), x ≤ score r c P false h w) :
    x ≤ 3/4 + (r/2-c) := by
  have a := must_split r c P e g false
  have t (i j : Bool) : x-1/2 ≤ four (fun b z => splitCost r c P b z i j) := by
    have u := s (pair i j) (response r c P i j)
    rw [score,begins_fair P false a,paid_response r c P a] at u
    linarith
  have y := four_mono t
  rw [four_const,exchange] at y
  have m := four_mono fun b z => both_use r c q k _ _
    (must_use r c P k e g false b z false) (must_use r c P k e g false b z true)
  rw [four_const] at m
  have u := y.trans m
  linarith only [u]

theorem spread_safe (q : r ≤ 1/2) (u : Bool) (p : v ≤ 1/2) (b : v ≤ low r c u) :
    protectedAt r c (spread u) v := by
  have g (x i : Bool) : v ≤ cash r c (standard u x) i := by
    rw [exact_move,modeled]
    split
    · exact b.trans (ordered_move r c q _)
    exact b
  constructor
  · intro j h
    rw [begins_fair _ _ (by simp [spread])]
    exact p
  intro j a z l h
  simp only [fiber,av,spread]
  cases a
  · simp
    linarith only [g (pair false z l) (h l)]
  simp
  linarith only [g (pair true z l) (h l)]

theorem spread_total (q : r ≤ 1/2) (u j : Bool) (h : World) (w : Watch) :
    1/2 + (high r c u+3*low r c u)/4 ≤ score r c (spread u) j h w := by
  have t (b z : Bool) :
      min (cash r c (standard u b) (h false)) (cash r c (standard u z) (h true)) ≤
      cash r c ((spread u).next j b z (w b z)) (h (w b z)) := by
    cases w b z
    · exact min_le_left _ _
    exact min_le_right _ _
  have y := four_mono t
  rw [reversed_labels,diagonal r c q] at y
  rw [score,begins_fair _ _ (by simp [spread])]
  exact add_le_add_right y _

theorem joint_selection (k : 0 ≤ c) (s : v ≤ guard r c) :
    v ≤ low r c (jointBuy r c v) ∧
    frontier r c v = 1/2 + (high r c (jointBuy r c v)+3*low r c (jointBuy r c v))/4 := by
  by_cases e : 0 < v
  · have h : v ≤ r-c := by
      unfold guard at s
      rcases (le_max_iff.mp s) with y | y
      · linarith
      exact y
    simp [frontier,jointBuy,e,high,low,h]
    ring
  by_cases t : c < r/2
  · have b : 0 ≤ r/2-c := by linarith
    have d : v ≤ r-c := by linarith
    simp [frontier,jointBuy,e,switchOn,t,high,low,d,totalValue,bonus,max_eq_right b]
    ring
  have b : r/2-c ≤ 0 := by linarith
  simp [frontier,jointBuy,e,switchOn,t,high,low,totalValue,bonus,max_eq_left b,le_of_not_gt e]
  ring

theorem joint_iff (q : r ≤ 1/2) (k : 0 ≤ c) (x v : ℝ) :
    joint r c x v ↔ v ≤ guard r c ∧ x ≤ frontier r c v := by
  constructor
  · rintro ⟨Q,g,s⟩
    refine ⟨guard_need r c Q k g,?_⟩
    unfold frontier
    split
    · next e => exact guarded_ceiling r c Q q k e g (s false)
    exact (adaptive_iff r c q k x).mp ⟨Q,s⟩
  rintro ⟨g,s⟩
  have p : guard r c ≤ 1/2 := max_le (by norm_num) (by linarith)
  obtain ⟨a,b⟩ := joint_selection r c k g
  rw [b] at s
  exact ⟨spread (jointBuy r c v),spread_safe r c q _ (g.trans p) a,
    fun j h w => s.trans (spread_total r c q _ j h w)⟩

theorem jump (v : ℝ) (e : 0 < v) (k : r/2 < c) :
    frontier r c 0 - frontier r c v = c-r/2 := by
  have b : r/2-c ≤ 0 := by linarith
  simp [frontier,e,totalValue,bonus,max_eq_left b]

end Transcript
end

#print axioms Transcript.must_split
#print axioms Transcript.fiber_split
#print axioms Transcript.must_use
#print axioms Transcript.both_use
#print axioms Transcript.guarded_ceiling
#print axioms Transcript.spread_safe
#print axioms Transcript.spread_total
#print axioms Transcript.joint_selection
#print axioms Transcript.joint_iff
#print axioms Transcript.jump
