import PairTiming
namespace Reveal
open Finset
open scoped Classical
variable {O : Type} [Fintype O] {p k n s t T L r c : ℕ}
variable {a b : O} {f : Fin p ↪ PairTags O k L} {x y : Tape O k}

theorem pair_program (f : Fin p ↪ PairTags O k L) (a : O) (pre : p≤s)
    (layout : n+2*L=k+1) (t : ℕ) :
    Nonempty (Built (pairAddress n s f a) (flatSupply 1) (p+n) (s+n+2*t)
      (fun x => ideal (committed n f a x t))) := by
  let P := pairAddress n s f a
  have safe (x : Tape O k) (i : ℕ) :
      (ideal (committed n f a x i) \ ideal (P.goal x)).card≤p+n :=
    (card_le_card sdiff_subset).trans
      (by rw [size,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])
  induction t with
  | zero =>
    have known : KnownAfter P 0 (fun _ => primed p n) := by intro _ _ _ _ _;rfl
    have bound (x : Tape O k) : (primed p n \ ideal (P.goal x)).card≤p+n :=
      (card_le_card sdiff_subset).trans (by rw [primed_size];omega)
    obtain ⟨one⟩ := stage (h:=p) (empty_stage P (flatSupply 1) (p+n)) known
      (by intro x;simp [dist,primed_size]) bound
    have seen : KnownAfter P s (fun x => ideal (committed n f a x 0)) := by
      intro u h x y e
      have g := all_seen e 0 (by simpa using h)
      apply congrArg ideal
      funext j
      rw [no_hits_yet,no_hits_yet]
      cases j <;> simp [filled,g]
    have b := stage (h:=n) one seen
      (by intro x; rw [no_hits_yet,primed_cost]) (fun x => safe x 0)
    have eq : max (max 0 (flatSupply 1 0)+p) (flatSupply 1 s)+n=s+n+2*0 := by
      simp [flatSupply,max_eq_right pre]
    rwa [eq] at b
  | succ i ih =>
    obtain ⟨prev⟩ := ih
    have b := stage (h:=2) prev (known_phase s f a i layout)
      (fun x => pair_cost n f a x i) (fun x => safe x (i+1))
    have eq : max (s+n+2*i) (flatSupply 1 (s+n+2*i))+2=s+n+2*(i+1) := by
      simp [flatSupply];omega
    rwa [eq] at b

theorem pair_hard (f : Fin p ↪ PairTags O k L) (a : O) (pre : p≤s)
    (layout : n+2*L=k+1) :
    Hard (pairAddress n s f a) (flatSupply 1) (s+(k+1)) := by
  obtain ⟨prog⟩ := pair_program f a pre layout L
  have room : s+n+2*L≤flatSupply 1 (s+(k+1)) := by simp [flatSupply];omega
  obtain ⟨z,g,_⟩ := finish_build (T:=s+(k+1)) prog room
  exact ⟨z,g⟩

theorem pair_obligation (wide : 2≤Fintype.card O)
    (ok : HardCut O T r c) (stop : s+r=T) (cap : 2*L≤r) :
    pairWidth (Fintype.card O) s r L≤c*r := by
  cases r with
  | zero => simp [show L=0 by omega,pairWidth,pairCount]
  | succ k =>
    subst T
    let p := min s (pairCount (Fintype.card O) (k+1) L)
    let n := k+1-2*L
    obtain ⟨a,b,diff⟩ := Fintype.exists_pair_of_one_lt_card wide
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin p)≤Fintype.card (PairTags O k L) by
        rw [Fintype.card_fin,tag_count]; exact min_le_right _ _)
    let x : Tape O k := fun _ => a
    have g := ok _ _ _ (pairAddress n s f a)
      (pair_hard f a (min_le_left _ _) (Nat.sub_add_cancel cap)) x s rfl
    rw [pair_open n s f diff cap] at g
    exact (Nat.add_comm n p).le.trans g

theorem uniform_obligation (wide : 2≤Fintype.card O)
    (ok : PhysicalAt O T c) (stop : s+r=T) (cap : 2*L≤r) :
    pairWidth (Fintype.card O) s r L≤c*r :=
  pair_obligation wide
    (fun I Y _ _ C R h => every_cut (fun live => ok I Y C R live h) _) stop cap

#print axioms pair_program
#print axioms pair_hard
#print axioms pair_obligation
#print axioms uniform_obligation
end Reveal
