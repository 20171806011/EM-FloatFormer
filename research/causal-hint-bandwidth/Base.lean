import Width
import Delay
import Mathlib.Data.Fintype.EquivFin
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {C S : Book J} {x y : Actual C} {t : ℕ}

def warm (J : Type) [Fintype J] := Fintype.card J+1
def cutoff (J : Type) [Fintype J] := warm J+Fintype.card J

/-- An early common board and two transmitted symbols for an exceptional group.
The symbols for other words are arbitrary, and are not used. -/
structure Plan (S : Book J) (O : Type) where
  init : Board J
  mid : Truth J → Board J
  a : Truth J → O
  b : Truth J → O
  fits : init.card≤Fintype.card J
  early : ∀ w∈S, (init \ ideal w).card≤1
  step : ∀ w∈S, dist init (mid w)≤1
  safe : ∀ w∈S, (mid w \ ideal w).card≤1
  tail : ∀ w∈S, dist (mid w) (ideal w)+2≤width S
  known : ∀ u∈S, ∀ v∈S, a u=a v → mid u=mid v
  clear : ∀ u∈S, ∀ v∈S, a u=a v → b u=b v → u=v

noncomputable def wire (C : Book J) (tag : Bool → O) (p : Plan S O) :
    Process C (Actual C) O where
  goal := Subtype.val
  signal x r :=
    if r=0 then tag (decide (x.val∈S))
    else if x.val∈S then
      if r=cutoff J then p.a x.val else if r=cutoff J+1 then p.b x.val else tag false
    else if h : r-1<Fintype.card J then tag (x.val ((Fintype.equivFin J).symm ⟨r-1,h⟩))
    else tag false
  inside x := x.property
  full w h := ⟨⟨w,h⟩,rfl⟩

variable {tag : Bool → O} {p : Plan S O}

theorem hidden (a : x.val∈S) (b : y.val∈S) :
    same (wire C tag p) (cutoff J) x y := by
  intro r lt
  simp [wire,a,b,ne_of_lt lt,show r≠cutoff J+1 by omega]

theorem flag (inj : Function.Injective tag) (s : same (wire C tag p) t x y)
    (seen : 0<t) : x.val∈S ↔ y.val∈S := by
  have e := s 0 seen
  simp only [wire,ite_true] at e
  simpa using inj e

theorem outside (inj : Function.Injective tag) (s : same (wire C tag p) t x y)
    (seen : warm J≤t) (no : x.val∉S) : x=y := by
  have ny : y.val∉S := fun h => no ((flag inj s (by unfold warm at seen;omega)).mpr h)
  apply Subtype.ext
  funext j
  let i := Fintype.equivFin J j
  have e := s (i.val+1) (by unfold warm at seen;omega)
  have lt : i.val+1-1<Fintype.card J := by omega
  simp only [wire,Nat.succ_ne_zero,ite_false,no,ny,dite_eq_left lt] at e
  simpa [i] using inj e

theorem first_symbol (s : same (wire C tag p) t x y)
    (h : cutoff J<t) (a : x.val∈S) (b : y.val∈S) : p.a x.val=p.a y.val := by
  have pos : cutoff J≠0 := by unfold cutoff warm;omega
  simpa [wire,pos,a,b] using s _ h

theorem complete (inj : Function.Injective tag) (s : same (wire C tag p) t x y)
    (h : cutoff J+1<t) : x=y := by
  by_cases a : x.val∈S
  · have b := (flag inj s (by omega)).mp a
    apply Subtype.ext
    apply p.clear _ a _ b (first_symbol s (by omega) a b)
    simpa [wire,a,b] using s _ h
  · exact outside inj s (by unfold cutoff at h;omega) a

theorem stop_cost (sub : S⊆C) (live : S.Nonempty) {T : ℕ} (bound : cutoff J≤T)
    (ok : Feasible (wire C tag p) T 0) : cutoff J+width S≤T := by
  obtain ⟨q,works,safe⟩ := ok
  obtain ⟨w,hs⟩ := live
  let z : Actual C := ⟨w,sub hs⟩
  have small : q z (cutoff J) ⊆ flats S := by
    intro u mem
    apply (in_flats _ _).mpr
    intro v m
    let y : Actual C := ⟨v,sub m⟩
    have eq : q z (cutoff J)=q y (cutoff J) := works.causal _ _ _ (hidden hs m)
    rw [eq] at mem
    exact sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero (safe y _ bound))) mem
  have cnt := card_le_card small
  have left := residual works z _ bound
  have exactcost := accounting (q z (cutoff J)) (ideal ((wire C tag p).goal z))
  rw [size] at exactcost
  have w0 := balance ⟨_,hs⟩
  omega

#print axioms hidden
#print axioms flag
#print axioms outside
#print axioms first_symbol
#print axioms complete
#print axioms stop_cost
end Reveal
