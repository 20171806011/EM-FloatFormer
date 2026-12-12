import PlateBill
namespace Reveal
open Finset
variable {k T L : ℕ} {V : Supply}

def TailReady (k : ℕ) (V : Supply) (T : ℕ) :=
  V (5*k)+4*k≤V T ∧ V (7*k)+2*k≤V T

theorem staged_price (pos : 0<k) (tail : TailReady k V T)
    {G Y : Finset (Main k)} (early : Y⊆earlyRows k) (dis : Disjoint G Y)
    (guard : min k G.card≤L) (bill : 2*k+2*min k G.card≤G.card+Y.card)
    (total : V k+G.card+(6*k+1)+Y.card≤V T)
    (fromAux : V (3*k)+(6*k+1)+Y.card≤V T) :
    Limited (stream k) V T L := by
  have harm (e : Case k) :
      (withMask G Y e \ ideal ((stream k).goal e)).card≤L :=
    (with_mask_guard G Y e).trans guard
  have aux (e : Case k) :
      (withAux G e \ ideal ((stream k).goal e)).card≤L :=
    (rise _ (withMask G Y e) _ subset_union_left).trans (harm e)
  have guess (e : Case k) :
      (guessed G e \ ideal ((stream k).goal e)).card≤L :=
    (rise _ (withAux G e) _ subset_union_left).trans (aux e)
  obtain ⟨one⟩ := stage (h:=G.card) (empty_stage (stream k) V L)
    (known_guess G) (by intro e;simp [dist,guessed_size]) guess
  obtain ⟨two⟩ := stage one (known_aux pos G) (adding_aux G) aux
  obtain ⟨three⟩ := stage two (known_mask pos early) (adding_mask dis) harm
  apply target_stage three (known_last pos) (correcting dis bill)
  have z := card_le_card early
  rw [early_size] at z
  rcases tail with ⟨g,f⟩
  omega

theorem price_scheme (pos : 0<k) (tail : TailReady k V T)
    (rate : TimedPrice k V T L) : Limited (stream k) V T L := by
  by_cases wait : V (3*k)+(8*k+1)≤V T
  · have small : V k≤V (3*k) := V.mono (by omega)
    apply staged_price (G:=∅) (Y:=earlyRows k) pos tail (Subset.refl _) (by simp)
    all_goals simp only [early_size, card_empty];omega
  obtain ⟨low,high,risk⟩ := rate.resolve_left wait
  let y := V T-(V (3*k)+(6*k+1))
  have fits : y≤(earlyRows k).card := by rw [early_size];unfold y;omega
  obtain ⟨Y,early,n⟩ := exists_subset_card_eq fits
  let G := univ \ Y
  have dis : Disjoint G Y :=
    disjoint_left.mpr (fun _ h m => (mem_sdiff.mp h).2 m)
  have count : G.card+Y.card=4*k := by
    rw [←main_size,←card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  apply staged_price pos tail early dis
  all_goals unfold y at n;omega

theorem exact_price (pos : 0<k) (tail : TailReady k V T) :
    Limited (stream k) V T L ↔ TimedPrice k V T L := by
  have time : 3*k≤T := by
    by_contra! g
    have a : V T≤V (7*k) := V.mono (by omega)
    have b := tail.2
    omega
  exact ⟨timed_floor time,price_scheme pos tail⟩

theorem price_terminal (pos : 0<k) (tail : TailReady k V T) :
    Hard (stream k) V T ↔ V (3*k)+(8*k+1)≤V T ∨
        (V (3*k)+(6*k+1)≤V T ∧ V k+(10*k+1)≤V T) := by
  constructor
  · rintro ⟨q,ok⟩
    have a : Limited (stream k) V T (Fintype.card (Rows k × Bool)) :=
      ⟨q,ok,fun _ _ _ => card_le_univ _⟩
    have g := (exact_price pos tail).mp a
    unfold TimedPrice at g
    tauto
  intro ok
  have g : TimedPrice k V T k := by unfold TimedPrice;omega
  obtain ⟨q,z,_⟩ := price_scheme pos tail g
  exact ⟨q,z⟩

theorem price_protected (pos : 0<k) (tail : TailReady k V T) :
    Limited (stream k) V T 0 ↔ V (3*k)+(8*k+1)≤V T := by
  rw [exact_price pos tail, TimedPrice]
  omega

#print axioms staged_price
#print axioms price_scheme
#print axioms exact_price
#print axioms price_terminal
#print axioms price_protected
end Reveal
