import EBQPrice
namespace EBQ

/-- An active entry spoils the *whole* three-point line. -/
def saturated : List Line → Prop
  | [] => True
  | l :: ls => (l = hon ∨ l = wrong ∨ l = noneLine) ∧ saturated ls

theorem saturate_at_cost (m : List Bool) (r : Nat) (hr : r ≤ pop m) :
    ∃ ls, flags ls = m ∧ saturated ls ∧ denyCost ls = 3*r ∧
       edgeCost false ls = pop m ∧ edgeCost true ls + r = 2 * pop m := by
  induction m generalizing r with
  | nil =>
    have hz : r = 0 := Nat.eq_zero_of_le_zero hr
    subst r
    exact ⟨[],rfl,True.intro,rfl,rfl,rfl⟩
  | cons a m ih =>
    cases a with
    | false =>
      have h : r ≤ pop m := by simpa [pop] using hr
      obtain ⟨ls,hf,hs,hd,hb,ht⟩ := ih r h
      refine ⟨hon :: ls, ?_, ⟨Or.inl rfl,hs⟩, ?_, ?_, ?_⟩
      · rw [flags,hf]; rfl
      · rw [denyCost,hd, show rejects hon = 0 by rfl, Nat.zero_add]
      · rw [edgeCost,hb, show charge false hon = 0 by rfl, Nat.zero_add]; simp [pop]
      · rw [edgeCost, show charge true hon = 0 by rfl, Nat.zero_add,ht]; simp [pop]
    | true =>
      cases r with
      | zero =>
        obtain ⟨ls,hf,hs,hd,hb,ht⟩ := ih 0 (Nat.zero_le _)
        refine ⟨wrong :: ls, ?_, ⟨Or.inr (Or.inl rfl),hs⟩, ?_, ?_, ?_⟩
        · rw [flags,hf]; rfl
        · rw [denyCost,hd,show rejects wrong = 0 by rfl]
        · rw [edgeCost,hb,show charge false wrong = 1 by rfl]; rfl
        · rw [edgeCost,show charge true wrong = 2 by rfl,pop,ite_eq_left rfl]; omega
      | succ r =>
        simp [pop] at hr
        obtain ⟨ls,hf,hs,hd,hb,ht⟩ := ih r (by omega)
        refine ⟨noneLine :: ls, ?_, ⟨Or.inr (Or.inr rfl),hs⟩, ?_, ?_, ?_⟩
        · rw [flags,hf]; rfl
        · rw [denyCost,hd,show rejects noneLine = 3 by rfl]; omega
        · rw [edgeCost,hb,show charge false noneLine = 1 by rfl]; rfl
        · rw [edgeCost,show charge true noneLine = 1 by rfl,pop,ite_eq_left rfl]; omega

theorem spend {t : Bool} {B A : Nat} {m : List Bool} (can : pop m ≤ allowance t B A) :
    ∃ ls, flags ls = m ∧ saturated ls ∧ admitted t B A ls := by
  cases t with
  | false =>
    obtain ⟨ls,hf,hs,hd,hb,_⟩ := saturate_at_cost m 0 (Nat.zero_le _)
    refine ⟨ls,hf,hs,?_,?_⟩
    · rw [hb]; exact can
    · omega
  | true =>
    change pop m ≤ min B ((B + A / 3) / 2) at can
    obtain ⟨ls,hf,hs,hd,_,ht⟩ := saturate_at_cost m (2 * pop m - B) (by omega)
    exact ⟨ls,hf,hs,by omega,by omega⟩

theorem exact_admission (t : Bool) (B A : Nat) (m : List Bool) :
    (∃ ls, flags ls = m ∧ admitted t B A ls) ↔ pop m ≤ allowance t B A := by
  constructor
  · rintro ⟨ls,rfl,h⟩
    exact allowed_count h
  · intro h; obtain ⟨ls,hf,_,ha⟩ := spend h
    exact ⟨ls,hf,ha⟩

end EBQ

#print axioms EBQ.saturate_at_cost
#print axioms EBQ.spend
#print axioms EBQ.exact_admission
