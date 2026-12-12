import TimedFloor
namespace Reveal
open Finset
variable {k t : ℕ} {e f : Case k}

noncomputable def earlyRow (i : Fin (2*k)) : Main k :=
  (Fintype.equivFin (Main k)).symm ⟨i.val,by rw [main_size];omega⟩

noncomputable def earlyRows (k : ℕ) : Finset (Main k) :=
  univ.image (earlyRow (k:=k))

theorem early_size (k : ℕ) : (earlyRows k).card=2*k := by
  have inj : Function.Injective (earlyRow (k:=k)) := by
    intro i j h
    exact Fin.ext (congrArg (fun p : Fin (Fintype.card (Main k)) => p.val) ((Fintype.equivFin (Main k)).symm.injective h))
  rw [earlyRows,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem partial_mask (s : same (stream k) t e f) (time : 5*k<t)
    {j : Main k} (m : j∈earlyRows k) :
    direction e (.inl j)=direction f (.inl j) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have x := s (3*k+1+i.val) (by omega)
  have h : 3*k+1+i.val-(3*k+1)<Fintype.card (Main k) := by
    rw [Nat.add_sub_cancel_left,main_size]
    omega
  simp only [stream,show 3*k+1+i.val≠k by omega,show 3*k+1+i.val≠3*k by omega,
    show 3*k<3*k+1+i.val by omega,ite_false,ite_true,dite_eq_left h] at x
  have g : earlyRow i∈e.err ↔ earlyRow i∈f.err := by simpa [earlyRow] using x
  simp [direction,g,got_major s (by omega)]

def guessed (G : Finset (Main k)) (e : Case k) : Board (Rows k) :=
  G.image (fun j => (Sum.inl j,e.major))

def seenTrue (Y : Finset (Main k)) (e : Case k) : Board (Rows k) :=
  Y.image (fun j => (Sum.inl j,direction e (.inl j)))

def withAux (G : Finset (Main k)) (e : Case k) :=
  guessed G e∪rightLit k e.spare

def withMask (G Y : Finset (Main k)) (e : Case k) :=
  withAux G e∪seenTrue Y e

theorem known_guess (G : Finset (Main k)) : KnownAfter (stream k) k (guessed G) := by
  intro t l e f g
  simp [guessed,got_major g l]

theorem known_aux (pos : 0<k) (G : Finset (Main k)) :
    KnownAfter (stream k) (3*k) (withAux G) := by
  intro t l e f g
  rw [withAux,withAux,known_guess G t (by omega) e f g,got_spare pos g l]

theorem known_mask (pos : 0<k) {G Y : Finset (Main k)} (sub : Y⊆earlyRows k) :
    KnownAfter (stream k) (5*k) (withMask G Y) := by
  intro t l e f g
  have eq : seenTrue Y e=seenTrue Y f := by
    apply image_congr
    intro j p
    dsimp only
    rw [partial_mask g l (sub p)]
  rw [withMask,withMask,known_aux pos G _ (by omega) _ _ g,eq]

theorem known_last (pos : 0<k) :
    KnownAfter (stream k) (7*k) (fun e => ideal ((stream k).goal e)) := by
  intro t l e f s
  rw [got_all pos s (by omega)]

#print axioms early_size
#print axioms partial_mask
#print axioms known_guess
#print axioms known_aux
#print axioms known_mask
#print axioms known_last
end Reveal
