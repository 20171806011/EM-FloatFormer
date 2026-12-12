import Base
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {C S : Book J} {tag : Bool → O}

theorem launch (inj : Function.Injective tag) (p : Plan S O) (C : Book J) :
    Feasible (wire C tag p) (cutoff J+1+(width S-2)) 1 := by
  let d := cutoff J
  let n := Fintype.card J
  let l := width S-2
  have times : d=warm J+n := rfl
  let A := fun x : Actual C => milestone S p.init x.val
  let B := fun x : Actual C => milestone S (p.mid x.val) x.val
  let u := fun x => route ∅ (A x) n
  let v := fun x => route (B x) (ideal x.val) l
  have first (x : Actual C) : Walk ∅ (A x) n (u x) := by
    apply follows
    by_cases h : x.val∈S
    · simpa [dist,A,milestone,h,n] using p.fits
    · simp [dist,A,milestone,h,n,size]
  have last (x : Actual C) : Walk (B x) (ideal x.val) l (v x) := by
    apply follows
    by_cases h : x.val∈S
    · simp only [B,milestone,h,ite_true,l]
      have h0 := p.tail _ h
      omega
    · simp [B,milestone,h,self_dist]
  have mid (x : Actual C) : dist (A x) (B x)≤1 := by
    by_cases h : x.val∈S
    · simpa [A,B,milestone,h] using p.step _ h
    · simp [A,B,milestone,h,self_dist]
  have risk (x : Actual C) :
      (A x \ ideal x.val).card≤1 ∧ (B x \ ideal x.val).card≤1 := by
    by_cases h : x.val∈S
    · simpa [A,B,milestone,h] using And.intro (p.early _ h) (p.safe _ h)
    · simp [A,B,milestone,h]
  let q := fun (x : Actual C) t => if t≤d then u x (t-warm J) else v x (t-(d+1))
  have early (x : Actual C) (t : ℕ) (e : t≤d) : q x t=u x (t-warm J) := by simp [q,e]
  have late (x : Actual C) (t : ℕ) (h : d<t) : q x t=v x (t-(d+1)) := by
    simp [q,not_le.mpr h]
  have idle (x : Actual C) (t : ℕ) (h : t≤warm J) : q x t=∅ := by
    rw [early _ _ (by omega),Nat.sub_eq_zero_of_le h,(first x).start]
  have before_step (x : Actual C) : q x d=A x := by
    rw [early _ _ (le_refl _),show d-warm J=n by omega,(first x).finish]
  have after_step (x : Actual C) : q x (d+1)=B x := by
    rw [late _ _ (by omega),Nat.sub_self,(last x).start]
  refine ⟨q,?_,?_⟩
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
      change t<d+1+l at time
      by_cases free : t<warm J
      · rw [idle _ _ free.le,idle _ _ free,self_dist];omega
      by_cases e : t<d
      · rw [early _ _ e.le,early _ _ e,show t+1-warm J=t-warm J+1 by omega]
        exact (first x).step _ (by omega)
      by_cases eq : t=d
      · subst t
        rw [before_step,after_step]
        exact mid x
      rw [late _ _ (by omega),late _ _ (by omega),show t+1-(d+1)=t-(d+1)+1 by omega]
      exact (last x).step _ (by omega)
    · intro x
      change q x (d+1+l)=ideal x.val
      rw [late _ _ (by omega),show d+1+l-(d+1)=l by omega,(last x).finish]
  · intro x t time
    change t≤d+1+l at time
    change (q x t \ ideal x.val).card≤1
    by_cases e : t≤d
    · rw [early _ _ e]
      exact ((first x).guard _ _ (by omega)).trans (max_le (by simp) (risk x).1)
    · rw [late _ _ (by omega)]
      exact ((last x).guard _ _ (by omega)).trans (max_le (risk x).2 (by simp))

theorem split_cost (inj : Function.Injective tag) (p : Plan S O)
    (sub : S⊆C) (live : S.Nonempty) :
    Feasible (wire C tag p) (cutoff J+1+(width S-2)) 1 ∧
    ¬Feasible (wire C tag p) (cutoff J+1+(width S-2)) 0 := by
  refine ⟨launch inj p C,?_⟩
  intro ok
  obtain ⟨w,m⟩ := live
  have minsize := p.tail _ m
  have lim := stop_cost sub ⟨_,m⟩ (by omega) ok
  omega

theorem violates (inj : Function.Injective tag) (p : Plan S O)
    (sub : S⊆C) (live : S.Nonempty) : ¬OneTest C O := by
  intro h
  have gap := split_cost inj p sub live
  exact gap.2 (h _ _ _ gap.1)

#print axioms launch
#print axioms split_cost
#print axioms violates
end Reveal
