import EBQGeometry
namespace EBQ

/-- Number of affected sites on a square for a horizontal and vertical line
through the origin; other sites are exact. -/
def arms (u v : Line) : Nat :=
  (if u.a = .z ∧ v.a = .z then 0 else 1) +
  miss u.b .o + miss u.c .t + miss v.b .o + miss v.c .t

def both (a b : Nat) := if a = 3 ∧ b = 3 then 1 else 0
def maximumArms (a b : Nat) := a+b-both a b

theorem saturated_origin (l : Line) (h : spoils l = 3) : l.a ≠ .z := by
  intro e
  have n : miss l.a .z = 0 := by rw [e]; rfl
  change miss l.a .z + miss l.b .o + miss l.c .t = 3 at h
  rw [n] at h
  unfold miss at h
  split at h <;> split at h <;> simp at h

theorem union_bound {a b k l i : Nat} (ha : a ≤ k) (hb : b ≤ l)
    (over : a = 3 → b = 3 → i = 1) :
    a+b-i ≤ maximumArms k l := by
  unfold maximumArms both; split <;> omega

theorem origin_account (l r : Line) :
    arms l r = spoils l + spoils r -
      (if l.a ≠ .z ∧ r.a ≠ .z then 1 else 0) := by
  unfold arms spoils gap hon miss
  by_cases hl : l.a = .z <;> by_cases hr : r.a = .z <;> simp [hl,hr] <;> omega

theorem crosses_attained {a b : Nat} (ha : a ≤ 3) (hb : b ≤ 3) :
    arms (exemplar a) (exemplar b) = maximumArms a b := by
  obtain ⟨_,_,ea,za⟩ := exact_cross_local ha
  obtain ⟨_,_,eb,zb⟩ := exact_cross_local hb
  have ca : (exemplar a).a ≠ .z ↔ a = 3 :=
    ⟨fun x => by have := (mt za x); omega,fun e => saturated_origin _ (ea.trans e)⟩
  have cb : (exemplar b).a ≠ .z ↔ b = 3 :=
    ⟨fun x => by have := (mt zb x); omega,fun e => saturated_origin _ (eb.trans e)⟩
  simp only [origin_account,ea,eb,ca,cb,maximumArms,both]

theorem closure_not_additive : maximumArms 3 3 = 5 ∧ maximumArms 3 2 = 5 ∧
    maximumArms 0 0 = 0 := by decide

end EBQ

#print axioms EBQ.saturated_origin
#print axioms EBQ.union_bound
#print axioms EBQ.origin_account
#print axioms EBQ.crosses_attained
#print axioms EBQ.closure_not_additive
