import Std
namespace Retraction
abbrev Item := Nat × Bool

def best (excluded : List Nat) : List Item → Option Item
  | [] => none
  | x :: xs => if x.1 ∈ excluded then best excluded xs else some x

theorem unaffected (head : Nat) (excluded : List Nat) (xs : List Item)
    (fresh : head ∉ xs.map Prod.fst) :
    best (head :: excluded) xs = best excluded xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have hn : a.1 ≠ head := by
      intro h
      apply fresh
      change head ∈ a.1 :: as.map Prod.fst
      rw [← h]
      exact List.mem_cons_self
    have ht : head ∉ as.map Prod.fst := by
      intro h
      exact fresh (List.mem_cons_of_mem _ h)
    simp [best, List.mem_cons, hn, ih ht]

/-- Masks with fewer positions than the list determine every item and its label. -/
theorem recover (xs ys : List Item)
    (len : xs.length = ys.length)
    (nx : (xs.map Prod.fst).Nodup) (ny : (ys.map Prod.fst).Nodup)
    (same : ∀ ex, ex.length < xs.length → best ex xs = best ex ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys.length = 0 := len.symm
    exact (List.length_eq_zero_iff.mp h).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have hyx : x = y := by simpa [best] using same [] (by simp)
      subst y
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.map_cons, List.nodup_cons] at nx ny
      have he : xs = ys := by
        apply ih ys len nx.2 ny.2
        intro ex h
        have hh := same (x.1 :: ex) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using h)
        simpa only [best, List.mem_cons_self, if_true, unaffected _ _ _ nx.1, unaffected _ _ _ ny.1] using hh
      exact congrArg (List.cons x) he

theorem discriminate (xs ys : List Item)
    (len : xs.length = ys.length)
    (nx : (xs.map Prod.fst).Nodup) (ny : (ys.map Prod.fst).Nodup)
    (hne : xs ≠ ys) :
    ∃ ex, ex.length < xs.length ∧ best ex xs ≠ best ex ys := by
  classical
  apply Classical.byContradiction
  intro h
  apply hne
  apply recover xs ys len nx ny
  intro ex hs
  exact Classical.byContradiction (fun hh => h ⟨ex, hs, hh⟩)

theorem two_halves_no_retraction : ((32 * 2)^2 : Nat) = 2^12 := by decide
theorem two_halves_one_retraction : (2^23 : Nat) < (32*31*4)^2 ∧ ((32*31*4)^2 : Nat) ≤ 2^24 := by decide
theorem two_halves_two_retractions : (2^35 : Nat) < (32*31*30*8)^2 ∧ ((32*31*30*8)^2 : Nat) ≤ 2^36 := by decide

#print axioms unaffected
#print axioms recover
#print axioms discriminate
#print axioms two_halves_no_retraction
#print axioms two_halves_one_retraction
#print axioms two_halves_two_retractions
end Retraction
