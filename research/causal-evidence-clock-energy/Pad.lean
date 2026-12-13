import Static

noncomputable section
namespace Pace

/-- Every root-to-leaf path pays exactly n slots and takes at most D time. -/
def fits : ℕ → ℝ → Plan → Prop
  | 0, D, T => T = .stop ∧ 0 ≤ D
  | _+1, _, .stop => False
  | n+1, D, .ask x m h => 0 < x ∧ fits n (D-x) m ∧ fits n (D-x) h

def fixed : Plan → Prop
  | .stop => True
  | .ask _ m h => m = h ∧ fixed m

def pad : ℕ → ℝ → Plan → Plan
  | 0, _, T => T
  | _+1, _, .stop => .stop
  | n+1, D, .ask x m h =>
    if n=0 then .ask D .stop .stop else .ask x (pad n (D-x) m) (pad n (D-x) h)

theorem legal_fits (T : Plan) (h : legal T) :
    fits (word T).length (word T).sum T := by
  induction T with
  | stop => simp [word,fits]
  | ask x m r im ir =>
    obtain ⟨hx,hm,hr,hl,hs⟩ := h
    have hi := ir hr
    rw [hl,hs] at hi
    rw [word,List.length_cons,List.sum_cons,fits,add_sub_cancel_left]
    exact ⟨hx,im hm,hi⟩

theorem static_fixed (w : List ℝ) : fixed (staticPlan w) := by
  induction w with
  | nil => trivial
  | cons x w ih => exact ⟨rfl,ih⟩

theorem fixed_static (T : Plan) (h : fixed T) : T = staticPlan (word T) := by
  induction T with
  | stop => rfl
  | ask x m r im _ =>
    obtain ⟨hm,hf⟩ := h
    rw [word,staticPlan,← im hf,hm]

theorem pad_fixed (n : ℕ) (D : ℝ) (T : Plan) (h : fixed T) : fixed (pad n D T) := by
  induction n generalizing D T with
  | zero => exact h
  | succ n ih =>
    cases T with
    | stop => trivial
    | ask x m r =>
      obtain ⟨hm,hf⟩ := h
      rw [pad,← hm]
      split
      · exact ⟨rfl,trivial⟩
      exact ⟨rfl,ih _ _ hf⟩

/-- Padding only the final slot preserves the prefix and cannot worsen
    failure, expectation, or peak. The unit clock is decreasing on (0,1]. -/
theorem pad_dominates (n : ℕ) (D : ℝ) (T : Plan) (ht : fits (n+1) D T) (hd : D ≤ 1) :
    let U := pad (n+1) D T
    legal U ∧ (word U).length = n+1 ∧ (word U).sum = D ∧
      failure miss U ≤ failure miss T ∧ energy unitCost miss U ≤ energy unitCost miss T ∧
      peak unitCost U ≤ peak unitCost T := by
  induction n generalizing D T with
  | zero =>
    cases T with
    | stop => exact False.elim ht
    | ask x m r =>
      rw [fits,fits,fits] at ht
      obtain ⟨hx,⟨hm,hs⟩,hr,_⟩ := ht
      subst m r
      have he := cost_tight (c:=unitCost) (D:=1) (by norm_num [unitCost])
        (by norm_num [unitCost]) hx (by linarith : x ≤ D) hd
      have hd0 : 0 < D := by linarith
      have hf : miss D ≤ miss x := max_le_max (by linarith) (le_refl _)
      simp [pad,legal,word,energy,failure,peak,hf,he,hd0]
  | succ n ih =>
    cases T with
    | stop => exact False.elim ht
    | ask x m r =>
      rw [fits] at ht
      obtain ⟨hx,hm,hr⟩ := ht
      have hb : D-x ≤ 1 := by linarith
      obtain ⟨lm,nm,sm,fm,em,pm⟩ := ih (D-x) m hm hb
      obtain ⟨lr,nr,sr,_,er,pr⟩ := ih (D-x) r hr hb
      obtain ⟨hp,hq⟩ := miss_valid x hx
      rw [pad,ite_eq_right (Nat.succ_ne_zero n)]
      refine ⟨⟨hx,lm,lr,nr.trans nm.symm,sr.trans sm.symm⟩,?_,?_,?_,?_,?_⟩
      · rw [word,List.length_cons,nm]
      · rw [word,List.sum_cons,sm]; ring
      · exact mul_le_mul_of_nonneg_left fm hp
      · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left em hp))
          (mul_le_mul_of_nonneg_left er (sub_nonneg.mpr hq))
      · exact add_le_add le_rfl (max_le_max pm pr)

end Pace
#print axioms Pace.legal_fits
#print axioms Pace.static_fixed
#print axioms Pace.fixed_static
#print axioms Pace.pad_fixed
#print axioms Pace.pad_dominates
