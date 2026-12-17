import Std
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace LegalSwap

def bit (u v : Bool) : Bool := u != v

def delta (y : Nat→Bool) (i j : Nat) : Bool := bit (y i) (y j)

def walkDeltas (y : Nat→Bool) (s : Nat) : List Nat→List Bool
  | [] => []
  | t::more => delta y s t :: walkDeltas y t more

def lastCell (s : Nat) : List Nat → Nat
  | [] => s
  | t::more => lastCell t more

def par : List Bool→Bool
  | [] => false
  | b::bs => bit b (par bs)

theorem singleFoilProjection (g v : Nat→Nat) (h : Nat→Bool)
    (i j : Nat) (hi : g i=v i) (hj : g j=v j) :
    delta (fun x=>h (g x)) i j=delta (fun x=>h (v x)) i j := by
  simp [delta,hi,hj]

theorem foilSameVisibleFields (g : Nat→Nat) (h : Nat→Bool)
    (i j : Nat) (hi : g i=g j) : delta (fun x=>h (g x)) i j=false := by
  rw [delta,hi]
  cases h (g j) <;> decide

theorem projectedPathTelescopes (y : Nat→Bool) (s : Nat) (path : List Nat) :
    par (walkDeltas y s path)=delta y s (lastCell s path) := by
  induction path generalizing s with
  | nil =>
    simp only [walkDeltas,par,lastCell,delta]
    cases y s <;> decide
  | cons t tail ih =>
    simp only [walkDeltas, par, lastCell, ih, delta]
    cases y s <;> cases y t <;> cases y (lastCell t tail) <;> decide

theorem additiveBlockSwap (f g : Nat→Bool) (u v a b : Nat) :
    bit (bit (f u) (g a)) (bit (f v) (g a))=bit (f u) (f v) ∧
    bit (bit (f b) (g u)) (bit (f b) (g v))=bit (g u) (g v) := by
  cases f u <;> cases f v <;> cases g a <;>
  cases f b <;> cases g u <;> cases g v <;> decide

def flip (y c : Nat→Bool) (i : Nat) : Bool := bit (y i) (c i)

theorem componentFlipInvisible (y c : Nat→Bool) (i j : Nat) (hc : c i=c j) :
    delta (flip y c) i j=delta y i j := by
  simp only [delta,flip,hc]
  cases y i <;> cases y j <;> cases c j <;> decide

theorem targetParityOverlay (y c : Nat→Bool) (T : List Nat) :
    par (T.map (flip y c))=bit (par (T.map y)) (par (T.map c)) := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    simp only [List.map_cons, par, flip, ih]
    cases y i <;> cases c i <;> cases par (List.map y T) <;> cases par (List.map c T) <;> decide

theorem xorTerminalPair (y : Nat→Bool) (a b c d : Nat) :
    bit (delta y a b) (delta y c d)=par ([a,b,c,d].map y) := by
  simp only [delta,par,List.map_cons,List.map_nil]
  cases y a <;> cases y b <;> cases y c <;> cases y d <;> decide

def u3 (i : Nat) : Nat := i/2
def v3 (i : Nat) : Nat := (i/2+i%2)%3
def gold (i : Nat) : Bool := decide (u3 i>v3 i)
def bitmask (m i : Nat) : Bool := decide ((m/2^i)%2=1)

theorem lawfulSixCycleNoRectangle :
    ∀ u u' v v' : Fin 3, u.val≠u'.val → v.val≠v'.val →
      ¬ ((v.val=u.val ∨ v.val=(u.val+1)%3) ∧
         (v'.val=u.val ∨ v'.val=(u.val+1)%3) ∧
         (v.val=u'.val ∨ v.val=(u'.val+1)%3) ∧
         (v'.val=u'.val ∨ v'.val=(u'.val+1)%3)) := by decide

theorem lawfulCycleRejectsAllXorAdditiveReaders :
    ∀ f g : Fin 8,
      ¬ (∀ e : Fin 6, gold e.val=bit (bitmask f.val (u3 e.val)) (bitmask g.val (v3 e.val))) := by
  decide

theorem twoDirectionalPairsRefuteBothSingleBlocks :
    u3 4=u3 5 ∧ v3 5=v3 0 ∧ delta gold 4 5=true ∧ delta gold 5 0=true := by decide

theorem onlyTwoSwapsCannotTouchEveryCycleCell :
    ∀ m : Fin 64,
      (List.range 6).countP (fun i=>bitmask m.val i)≤2 →
      (List.range 6).foldl (fun a i=>
         if bitmask m.val i then a ||| (2^i+2^((i+1)%6)) else a) 0 ≠ 63 := by
  decide

theorem splitCycleNonIdentifiableUntilBridge :
    let zero := fun _ :Nat => false
    let patch := fun i :Nat => decide (i<3)
    delta zero 0 1=delta patch 0 1 ∧ delta zero 1 2=delta patch 1 2 ∧
    delta zero 3 4=delta patch 3 4 ∧ delta zero 4 5=delta patch 4 5 ∧
    par ((List.range 6).map zero)≠par ((List.range 6).map patch) ∧
    delta zero 2 3≠delta patch 2 3 := by decide

theorem incompleteStatusCanFakeAStatusPreservingFlip :
    let reader := fun j : Nat=>decide (j=1)
    (true,true).1=(true,false).1 ∧ (true,true)≠(true,false) ∧
      delta reader 0 1=true := by decide

#print axioms singleFoilProjection
#print axioms foilSameVisibleFields
#print axioms projectedPathTelescopes
#print axioms additiveBlockSwap
#print axioms componentFlipInvisible
#print axioms targetParityOverlay
#print axioms xorTerminalPair
#print axioms lawfulSixCycleNoRectangle
#print axioms lawfulCycleRejectsAllXorAdditiveReaders
#print axioms twoDirectionalPairsRefuteBothSingleBlocks
#print axioms onlyTwoSwapsCannotTouchEveryCycleCell
#print axioms splitCycleNonIdentifiableUntilBridge
#print axioms incompleteStatusCanFakeAStatusPreservingFlip

end LegalSwap
