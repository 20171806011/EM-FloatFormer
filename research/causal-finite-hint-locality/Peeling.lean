import Buckets
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {b r h p : ℕ}
open scoped Classical

/-- In the exact divisibility case the one-vote construction needs a
single extra flip. Either two votes per remaining word already solve
it, or dropping an exact one-vote word preserves that same deficit. -/
theorem peel (fallback : O) (batch : 2≤b) (early : 1≤h) (time : h<r)
    (votes : ∀ w∈S, 1≤(fresh S w).card)
    (many : b+2+p≤S.card) (room : S.card≤Fintype.card O^(h+1))
    (slack : S.card+(Fintype.card O-1)≤Fintype.card O^(h+1)+p)
    (gap : b*r+p<width S) (eq : width S+1=S.card+b*(r-h)) :
    ∃ U⊆S, Threat U b O := by
  induction p generalizing S with
  | zero =>
    obtain ⟨Q,pk⟩ := commit (Subset.refl _) votes
    have n := pk.count
    rw [Nat.mul_one] at n
    have live : S.Nonempty := card_pos.mp (by omega)
    have balance0 := balance live
    have lim := Nat.mul_le_mul_left b (show 1≤r-h by omega)
    rw [Nat.mul_one] at lim
    refine ⟨S,Subset.refl _,save_flip fallback (by omega) early time live (by omega)
      (by omega) (Q:=Q) (by omega) ?_⟩
    intro w m
    have k := packed_cost pk w m
    rw [Nat.mul_one] at k
    omega
  | succ p ih =>
    by_cases found : ∃ w∈S, (fresh S w).card=1
    · obtain ⟨w,m,n⟩ := found
      have stat := single_votes (b:=b) (by omega) (Subset.refl _) (by omega) votes
      have dim := count_fresh stat m
      have count := card_erase_of_mem m
      have sub := erase_subset w S
      have left (a : Truth J) (y : a∈S.erase w) : 1≤(fresh (S.erase w) a).card :=
        (votes a (sub y)).trans (card_le_card (inherited sub y))
      obtain ⟨U,u,bad⟩ := ih left (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨U,Subset.trans u sub,bad⟩
    have two (w : Truth J) (m : w∈S) : 2≤(fresh S w).card := by
      have v := votes _ m
      have t : (fresh S w).card≠1 := fun e => found ⟨w,m,e⟩
      omega
    obtain ⟨Q,pk⟩ := commit (Subset.refl _) two
    refine ⟨S,Subset.refl _,ordinary fallback early time (card_pos.mp (by omega))
      room (by omega) (Q:=Q) ?_⟩
    intro w m
    have e := packed_cost pk w m
    omega

/-- Only the code-length inequality is used for this upper bound.
No minimality of h+1 is required. -/
theorem planted (fallback : O) (batch : 2≤b) (alphabet : Fintype.card O≤b)
    (early : 1≤h) (sizeS : S.card=b*(h+1)+1)
    (votes : ∀ w∈S, 1≤(fresh S w).card)
    (room : S.card≤Fintype.card O^(h+1)) : ∃ U⊆S, Threat U b O := by
  have mul := Nat.mul_le_mul_left b early
  rw [Nat.mul_one] at mul
  have count : b*(h+1)=b*h+b := Nat.mul_succ _ _
  have live : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨Q,pk⟩ := commit (Subset.refl _) votes
  have n := pk.count
  rw [Nat.mul_one] at n
  have bl := balance live
  have lim := packed_limit (by omega) pk
  obtain ⟨R,short,cap⟩ := floor_tick (b:=b) (d:=width S) (by omega) (by omega)
  have time : h<R := by
    by_contra! late
    have small := Nat.mul_le_mul_left b late
    omega
  have rem : b*(R-h)+b*h=b*R := by rw [←Nat.mul_add,Nat.sub_add_cancel time.le]
  by_cases tight : width S=b*R+b
  · exact peel (r:=R) (p:=Fintype.card O-1) fallback batch early time votes
      (by omega) room (by omega) (by omega) (by omega)
  refine ⟨S,Subset.refl _,ordinary fallback early time live room short (Q:=Q) ?_⟩
  intro w m
  have e := packed_cost pk w m
  rw [Nat.mul_one] at e
  omega

theorem minor_size (fallback : O) (batch : 2≤b) (alphabet : Fintype.card O≤b)
    (early : 1≤h) (room : b*(h+1)+1≤Fintype.card O^(h+1))
    (crit : Minor S b O) : S.card≤b*(h+1)+1 := by
  by_contra! big
  obtain ⟨A,sub,n⟩ := exists_subset_card_eq big.le
  have votes (w : Truth J) (m : w∈A) : 1≤(fresh A w).card :=
    (minor_private crit w (sub m)).trans (card_le_card (inherited sub m))
  obtain ⟨U,y,bad⟩ := planted fallback batch alphabet early n votes (n.le.trans room)
  apply crit.2 U _ bad
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Subset.trans y sub,?_⟩
  intro eq
  have z := card_le_card y
  rw [eq] at z
  omega

#print axioms peel
#print axioms planted
#print axioms minor_size
end Reveal
