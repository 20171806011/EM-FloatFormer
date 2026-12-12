import Machine
namespace Guard
open Finset
abbrev Key := Bool × Bool
def key (z : Truth Bool) : Key := (z false,z true)
def reveal (k : Key) : Truth Bool := fun i => if i then k.2 else k.1

theorem key_reveal (k : Key) : key (reveal k)=k := rfl
theorem reveal_key (z : Truth Bool) : reveal (key z)=z := by funext i;cases i <;> rfl

def first (e : ℕ) := 2*e
def both (e : ℕ) := 4*e+1

def clock (e t : ℕ) (i : Bool) := if i then t-(2*e+1) else min t (2*e+1)

variable {J : Type} [Fintype J] [DecidableEq J]
variable {T h e : ℕ} {f : Key → Truth J}

structure Certificate (e T h : ℕ) (f : Key → Truth J)
    (a : Board J) (m : Bool → Board J) : Prop where
  long : both e≤T
  init : dist ∅ a ≤ first e
  mid : ∀ x, dist a (m x) ≤ both e-first e
  terminal : ∀ g, dist (m g.1) (ideal (f g)) ≤ T-both e
  safeA : ∀ g, (a \ ideal (f g)).card ≤ h
  safeM : ∀ g, (m g.1 \ ideal (f g)).card ≤ h

theorem stitch {a : Board J} {m : Bool → Board J} (ok : Certificate e T h f a m) :
    Can e T h (fun z => f (key z)) := by
  obtain ⟨p,hp⟩ := possible_walk _ _ _ ok.init
  choose q hq using fun i => possible_walk _ _ _ (ok.mid i)
  choose r hr using fun g => possible_walk _ _ _ (ok.terminal g)
  let route := fun (g : Key) t =>
    if t≤first e then p t else if t≤both e then q g.1 (t-first e) else r g (t-both e)
  have ord : first e < both e := by unfold first both; omega
  have lim := ok.long
  have seg1 (g : Key) (t : ℕ) (a : t≤first e) : route g t=p t := by simp [route,a]
  have seg2 (g : Key) (t : ℕ) (i : first e≤t) (j : t≤both e) :
      route g t=q g.1 (t-first e) := by
    by_cases d : t=first e
    · subst t
      simp [route,hp.finish,(hq g.1).start]
    · have n : ¬t≤first e := by omega
      simp [route,n,j]
  have seg3 (g : Key) (t : ℕ) (i : both e≤t) :
      route g t=r g (t-both e) := by
    by_cases d : t=both e
    · subst t
      rw [seg2 _ _ ord.le (le_refl _),(hq g.1).finish,Nat.sub_self,(hr g).start]
    · have n : ¬t≤first e := by omega
      have k : ¬t≤both e := by omega
      simp [route,n,k]
  let P : Policy Bool J := ⟨fun _ => clock e,fun u => route (key (vote e u))⟩
  refine ⟨P,?_,?_⟩
  · constructor
    · intro u t
      simp [P,clock]
    · intro u t s le i
      cases i <;> simp [P,clock] <;> omega
    · intro u v t agree
      refine ⟨rfl,?_⟩
      change route _ _=route _ _
      by_cases a1 : t≤first e
      · rw [seg1 _ _ a1,seg1 _ _ a1]
      have eq0 : vote e u false=vote e v false := by
        refine early_vote (fun l le => agree false l ?_)
        change l<clock e t false
        unfold first at a1
        simp [clock];omega
      by_cases a2 : t≤both e
      · rw [seg2 _ _ (by omega) a2,seg2 _ _ (by omega) a2]
        simp [key,eq0]
      have eq1 : vote e u true=vote e v true := by
        refine early_vote (fun l le => agree true l ?_)
        change l<clock e t true
        unfold both at a2
        simp [clock];omega
      simp [key,eq0,eq1]
    · intro u
      exact (seg1 (key (vote e u)) _ (Nat.zero_le _)).trans hp.start
    · intro u t lt
      change dist (route _ _) (route _ _)≤1
      by_cases i : t<first e
      · rw [seg1 _ _ i.le,seg1 _ _ i]
        exact hp.step _ i
      by_cases j : t<both e
      · rw [seg2 _ _ (by omega) j.le,seg2 _ _ (by omega) j]
        rw [show t+1-first e=(t-first e)+1 by omega]
        exact (hq _).step _ (by omega)
      rw [seg3 _ _ (by omega),seg3 _ _ (by omega)]
      rw [show t+1-both e=(t-both e)+1 by omega]
      exact (hr _).step _ (by omega)
    · intro z u good
      change route (key (vote e u)) T=ideal (f (key z))
      rw [vote_correct good,seg3 _ _ lim,(hr _).finish]
  · intro z u good t bounded
    change (route (key (vote e u)) t \ ideal (f (key z))).card≤h
    rw [vote_correct good]
    by_cases i : t≤first e
    · rw [seg1 _ _ i]
      apply (hp.guard _ _ i).trans
      exact max_le (by simp) (ok.safeA _)
    by_cases j : t≤both e
    · rw [seg2 _ _ (by omega) j]
      apply ((hq _).guard _ _ (by omega)).trans
      exact max_le (ok.safeA _) (ok.safeM _)
    rw [seg3 _ _ (by omega)]
    apply ((hr _).guard _ _ (by omega)).trans
    exact max_le (ok.safeM _) (by simp)

#print axioms key_reveal
#print axioms reveal_key
#print axioms stitch
end Guard
