import Occupied
namespace Revise.Replay
open Finset
noncomputable section
variable {d t r k m W : ℕ}

/-- The only live summary is a block count. A temporary transcript is
combinational, never retained for the next edit. -/
def blockTable (d k t m : ℕ) : Table d (Level m) :=
  fun v i b => gather (patch k t i).toList (refresh k v i b)

def occupied (v : Level m) : Bool := decide (0<v.val)
def blockCode (m k t : ℕ) (X : Bits d) := level (active m k t X)

theorem block_eval (v : Level m) (i : Fin d) (b : Bool) (k t : ℕ) (X : Bits d) :
    result (blockTable d k t m v i b) X=refresh k v i b (patch k t i∩X) := by
  rw [blockTable,gather_result,toList_toFinset]

theorem block_trace (v : Level m) (i : Fin d) (b : Bool) (k t : ℕ) (X : Bits d) :
    touches (blockTable d k t m v i b) X=patch k t i ∧
    cost (blockTable d k t m v i b) X=(patch k t i).card := by
  rw [blockTable,gather_touch,gather_cost,toList_toFinset,length_toList];simp

theorem block_paid (p : State d (Level m)) (k : ℕ) (pos : 0<t) :
    paid (blockTable d k t m) p t := by
  intro v X _ i b
  rw [(block_trace ..).2]
  exact patch_size k i pos

theorem block_own (p : State d (Level m)) (k t : ℕ) :
    ownOnClear (blockTable d k t m) p := by
  intro v X _ i _
  rw [(block_trace ..).1]
  exact patch_here k t i

theorem block_rising (p : State d (Level m)) (k t : ℕ) :
    rising (blockTable d k t m) p := by
  intro v X _ i _
  rw [block_eval]
  exact refresh_rising ..

theorem block_ok (X : Bits d) (pos : 0<t) (full : k≤m*t) :
    solves (blockTable d k t m) (finish d k occupied) (blockCode m k t X,X) := by
  apply maintains _ _ (blockCode m k t)
  · intro Y i b
    rw [block_eval]
    exact refresh_valid full pos Y i b
  · intro Y
    apply finish_result
    simpa [occupied,blockCode,level,card_pos] using active_hit full pos Y

def possible (X : Bits d) (t r W : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, ∃ F : Table d U, ∃ q : U → Tree d, ∃ u : U,
    Fintype.card U≤W ∧ paid F (u,X) t ∧ budget q r ∧ solves F q (u,X)

def orderedOwn (X : Bits d) (t r W : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, ∃ _ : PartialOrder U, ∃ F : Table d U,
    ∃ q : U → Tree d, ∃ u : U,
      Fintype.card U≤W ∧ paid F (u,X) t ∧ budget q r ∧ solves F q (u,X) ∧
      rising F (u,X) ∧ ownOnClear F (u,X)

theorem forget_order (X : Bits d) (h : orderedOwn X t r W) : possible X t r W := by
  obtain ⟨U,l,_,F,q,u,c,a,b,g,_,_⟩ := h
  exact ⟨U,l,F,q,u,c,a,b,g⟩

theorem price_ordered (X : Bits d) (pos : 0<t) :
    orderedOwn X t r W ↔ 1≤W ∧ d-r≤(W-1)*t := by
  constructor
  · rintro ⟨U,l,_,F,q,u,c,a,b,g,up,own⟩
    have existsU : 0<Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
    exact ⟨by omega,(rising_own g a b up own pos).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right c 1))⟩
  · rintro ⟨le,full⟩
    refine ⟨Level (W-1),inferInstance,inferInstance,blockTable d (d-r) t (W-1),
      finish d (d-r) occupied,blockCode (W-1) (d-r) t X,?_,block_paid _ _ pos,
      finish_cost _,block_ok _ pos full,block_rising _ _ _,block_own _ _ _⟩
    rw [Fintype.card_fin];omega

theorem unrestricted_blocks (X : Bits d) (pos : 0<t) (full : d-r≤m*t) :
    possible X t r (m+1) :=
  forget_order X ((price_ordered X pos).mpr ⟨by omega,by simpa using full⟩)

#print axioms block_eval
#print axioms block_trace
#print axioms block_paid
#print axioms block_own
#print axioms block_rising
#print axioms block_ok
#print axioms forget_order
#print axioms price_ordered
#print axioms unrestricted_blocks
end
end Revise.Replay
