import Wire
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {C S : Book J} {tag : Bool → O} {cap r : ℕ}

theorem launch (pos : 0<cap) (inj : Function.Injective tag) (p : Plan S O cap r) (C : Book J) :
    ∃ q, EndB (wire C tag p) cap (cutoff J+1+r) q := by
  let d := cutoff J
  let n := 2*Fintype.card J
  have times : d=warm J+n := rfl
  let A := fun x : Actual C => milestone S p.init x.val
  let B := fun x : Actual C => milestone S (p.mid x.val) x.val
  let u := fun x => route ∅ (A x) n
  let v := fun x => route (B x) (ideal x.val) (cap*r)
  have first (x : Actual C) : Walk ∅ (A x) n (u x) := by
    apply follows
    have lim := card_le_univ (A x)
    rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] at lim
    simpa [dist,n] using lim
  have last (x : Actual C) : Walk (B x) (ideal x.val) (cap*r) (v x) := by
    apply follows
    by_cases h : x.val∈S
    · simpa [B,milestone,h] using p.tail _ h
    · simp [B,milestone,h,self_dist]
  have mid (x : Actual C) : dist (A x) (B x)≤cap := by
    by_cases h : x.val∈S
    · simpa [A,B,milestone,h] using p.step _ h
    · simp [A,B,milestone,h,self_dist]
  let q := fun (x : Actual C) t => if t≤d then u x (t-warm J) else v x (cap*(t-(d+1)))
  have early (x : Actual C) (t : ℕ) (e : t≤d) : q x t=u x (t-warm J) := by simp [q,e]
  have late (x : Actual C) (t : ℕ) (h : d<t) : q x t=v x (cap*(t-(d+1))) := by
    simp [q,not_le.mpr h]
  have idle (x : Actual C) (t : ℕ) (h : t≤warm J) : q x t=∅ := by
    rw [early _ _ (by omega),Nat.sub_eq_zero_of_le h,(first x).start]
  have before_step (x : Actual C) : q x d=A x := by
    rw [early _ _ (le_refl _),show d-warm J=n by omega,(first x).finish]
  have after_step (x : Actual C) : q x (d+1)=B x := by
    rw [late _ _ (by omega),Nat.sub_self,Nat.mul_zero,(last x).start]
  refine ⟨q,?_⟩
  · constructor
    · intro t x y s
      by_cases free : t≤warm J
      · rw [idle _ _ free,idle _ _ free]
      by_cases away : x.val∈S
      · have hy := (flag inj s (by omega)).mp away
        by_cases e : t≤d
        · rw [early _ _ e,early _ _ e]
          simp [u,A,milestone,away,hy]
        by_cases m : t=d+1
        · subst t
          rw [after_step,after_step]
          have eq := p.known _ away _ hy (first_symbol s (show d<d+1 by omega) away hy)
          simp [B,milestone,away,hy,eq]
        rw [complete inj s (show d+1<t by omega)]
      rw [outside inj s (by omega) away]
    · exact fun x => idle x 0 (Nat.zero_le _)
    · intro x t time
      change t<d+1+r at time
      by_cases free : t<warm J
      · rw [idle _ _ free.le,idle _ _ free,self_dist];omega
      by_cases e : t<d
      · rw [early _ _ e.le,early _ _ e,show t+1-warm J=t-warm J+1 by omega]
        exact ((first x).step _ (by omega)).trans pos
      by_cases eq : t=d
      · subst t
        rw [before_step,after_step]
        exact mid x
      rw [late _ _ (by omega),late _ _ (by omega),show t+1-(d+1)=t-(d+1)+1 by omega]
      exact wide_step (last x).step (Nat.mul_le_mul_left cap (by omega))
    · intro x
      change q x (d+1+r)=ideal x.val
      rw [late _ _ (by omega),show d+1+r-(d+1)=r by omega,(last x).finish]

theorem witness (pos : 0<cap) (inj : Function.Injective tag) (p : Plan S O cap r)
    (sub : S⊆C) (live : S.Nonempty) (bad : cap*(r+1)<width S) :
    ¬FreeB C cap O := by
  intro ok
  exact bad.not_ge (stop_cost sub live (ok _ _ _ (launch pos inj p C)))

#print axioms launch
#print axioms witness
end Reveal
