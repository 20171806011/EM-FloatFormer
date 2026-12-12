import Protect
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Actual (C : Book J) := {w : Truth J // w∈C}

def hint (C S : Book J) : Process C (Actual C) (Option (Truth J)) where
  goal := Subtype.val
  signal x t := if x.val∈S ∧ t<Fintype.card J then none else some x.val
  inside x := x.property
  full w m := ⟨⟨w,m⟩,rfl⟩

variable {C S : Book J} {h T : ℕ}

omit [DecidableEq J] in
theorem alike {x y : Actual C} (a : x.val∈S) (b : y.val∈S) :
    same (hint C S) (Fintype.card J) x y := by
  intro t lt
  simp [hint,a,b,lt]

omit [DecidableEq J] in
theorem revealed {x y : Actual C} {t : ℕ} (h : same (hint C S) t x y)
    (late : Fintype.card J<t) : x=y := by
  apply Subtype.ext
  simpa [hint] using h _ late

def milestone (S : Book J) (a : Board J) (w : Truth J) :=
  if w∈S then a else ideal w

theorem first_hint {x y : Actual C} {t : ℕ} (h : same (hint C S) t x y)
    (time : 0<t) (m : t≤Fintype.card J) (a : Board J) :
    milestone S a x.val=milestone S a y.val := by
  have first := h 0 time
  have pos : 0<Fintype.card J := by omega
  unfold milestone
  by_cases u : x.val∈S <;> by_cases v : y.val∈S <;> simp [hint,pos,u,v] at first ⊢
  rw [first]

noncomputable def route (a b : Board J) (n : ℕ) :=
  Classical.choose (possible_walk a b (max n (dist a b)) (le_max_right _ _))

omit [Fintype J] in
theorem follows {a b : Board J} {n : ℕ} (ok : dist a b≤n) :
    Walk a b n (route a b n) := by
  have h := Classical.choose_spec (possible_walk a b (max n (dist a b)) (le_max_right _ _))
  change Walk a b (max n (dist a b)) (route a b n) at h
  rwa [max_eq_left ok] at h

structure OnTime (S : Book J) (a : Board J) (T h : ℕ) : Prop where
  time : Fintype.card J≤T
  cost : a.card≤Fintype.card J
  final : ∀ w∈S, dist a (ideal w) ≤ T-Fintype.card J
  harm : ∀ w∈S, (a \ ideal w).card≤h

theorem sufficient_delay {a : Board J} (ready : OnTime S a T h) (C : Book J) :
    Feasible (hint C S) T h := by
  let n := Fintype.card J
  let B := fun x : Actual C => milestone S a x.val
  let p := fun x => route ∅ (B x) n
  let r := fun x => route (B x) (ideal x.val) (T-n)
  have hp (x : Actual C) : Walk ∅ (B x) n (p x) := by
    apply follows
    by_cases eq : x.val∈S
    · simpa [B,n,milestone,eq,dist] using ready.cost
    · simp [B,n,milestone,eq,dist,size]
  have hr (x : Actual C) : Walk (B x) (ideal x.val) (T-n) (r x) := by
    apply follows
    by_cases eq : x.val∈S
    · simpa [B,n,milestone,eq] using ready.final _ eq
    · simp [B,milestone,eq,self_dist]
  have low (x : Actual C) : (B x \ ideal x.val).card≤h := by
    by_cases eq : x.val∈S
    · simpa [B,milestone,eq] using ready.harm _ eq
    · simp [B,milestone,eq]
  let q := fun (x : Actual C) t => if t≤n then p x t else r x (t-n)
  have one (x : Actual C) (t : ℕ) (early : t≤n) : q x t=p x t := by simp [q,early]
  have two (x : Actual C) (t : ℕ) (late : n≤t) : q x t=r x (t-n) := by
    by_cases eq : t=n
    · subst t
      simp [q,(hp x).finish,(hr x).start]
    · simp [q,show ¬t≤n by omega]
  have init (x : Actual C) : q x 0=∅ := (one x 0 (Nat.zero_le _)).trans (hp x).start
  refine ⟨q,?_,?_⟩
  · constructor
    · intro t x y shared
      by_cases zero : t=0
      · subst t
        rw [init,init]
      by_cases late : n<t
      · rw [revealed shared late]
      have early := Nat.le_of_not_gt late
      have agree : B x=B y := first_hint shared (by omega) early a
      rw [one x _ early,one y _ early]
      simp [p,agree]
    · exact init
    · intro x t lt
      by_cases early : t<n
      · rw [one _ _ early.le,one _ _ early]
        exact (hp x).step _ early
      · rw [two _ _ (by omega),two _ _ (by omega),show t+1-n=t-n+1 by omega]
        exact (hr x).step _ (by omega)
    · intro x
      rw [two x _ ready.time,(hr x).finish]
      rfl
  · intro x t time
    change (q x t \ ideal x.val).card≤h
    by_cases early : t≤n
    · rw [one _ _ early]
      exact ((hp x).guard _ _ early).trans (max_le (by simp) (low x))
    · rw [two _ _ (by omega)]
      exact ((hr x).guard _ _ (by omega)).trans (max_le (low x) (by simp))

#print axioms alike
#print axioms revealed
#print axioms first_hint
#print axioms follows
#print axioms sufficient_delay
end Reveal
