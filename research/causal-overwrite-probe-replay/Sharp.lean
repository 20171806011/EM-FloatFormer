import Blocks
namespace Revise.Replay
open Finset
noncomputable section
variable {d t r W : ℕ}

/-- Require the old slot only on actual clears; no order hypothesis. -/
def mustReadOwn (X : Bits d) (t r W : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, ∃ F : Table d U, ∃ q : U → Tree d, ∃ u : U,
    Fintype.card U≤W ∧ paid F (u,X) t ∧ budget q r ∧ solves F q (u,X) ∧ ownOnClear F (u,X)

theorem forget_rising (X : Bits d) (h : orderedOwn X t r W) :
    mustReadOwn X t r W := by
  obtain ⟨U,l,_,F,q,u,c,a,b,g,_,s⟩ := h
  exact ⟨U,l,F,q,u,c,a,b,g,s⟩

theorem zero_price (X : Bits d) : possible X t r 1 ↔ d≤r := by
  constructor
  · rintro ⟨U,l,F,q,u,c,_,b,g⟩
    exact no_storage g b c
  · intro le
    let F : Table d Unit := fun _ _ _ => .done ()
    let q : Unit → Tree d := fun _ => scan false (univ : Bits d).toList
    refine ⟨Unit,inferInstance,F,q,(),by simp,?_,?_,?_⟩
    · intro u Y a i b;simp [F,cost]
    · intro u;simpa [q,depth_scan] using le
    · intro u Y a;exact probe_rest (P:=univ) false Y (by simp)

theorem large_probe (X : Bits d) (le : d≤t) (miss : r<d) :
    possible X t r 2 ∧ ¬possible X t r 1 := by
  rw [zero_price]
  exact ⟨unrestricted_blocks (m:=1) X (by omega) (by omega),by omega⟩

def restTable (d : ℕ) : Table d Bool := fun _ i b =>
  gather (univ.erase i).toList (fun Y => b || decide Y.Nonempty)

def orCode (X : Bits d) := decide X.Nonempty

theorem rest_price (X : Bits d) (enough : d≤t+1) : possible X t 0 2 := by
  refine ⟨Bool,inferInstance,restTable d,Tree.reply,orCode X,by simp,?_,?_,?_⟩
  · intro u Y _ i b
    rw [restTable,gather_cost,length_toList,card_erase_of_mem (mem_univ _),card_fin]
    omega
  · intro u;simp [depth]
  · apply maintains _ _ orCode
    · intro Y i b
      have cut : (univ.erase i)∩Y=Y.erase i := by ext;simp
      rw [restTable,gather_result,toList_toFinset,cut]
      cases b <;> simp [orCode,write]
    · intro Y;simp [read,orCode]

theorem bit_no_final (X : Bits d) : possible X t 0 2 ↔ d≤t+1 := by
  constructor
  · rintro ⟨U,l,F,q,u,c,a,b,g⟩
    have n := quadratic g a b _ rfl
    have pos : 0<Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
    have alt : Fintype.card U=1 ∨ Fintype.card U=2 := by omega
    rcases alt with e|e <;> rw [e] at n <;> simp at n <;> omega
  · exact rest_price X

theorem bit_own_no_final (X : Bits d) (pos : 0<t) :
    mustReadOwn X t 0 2 ↔ d≤t := by
  constructor
  · rintro ⟨U,l,F,q,u,c,a,b,g,s⟩
    have n := quadratic_own g a s b _ rfl
    have z : 0<Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
    have alt : Fintype.card U=1 ∨ Fintype.card U=2 := by omega
    rcases alt with e|e <;> rw [e] at n <;> simp at n <;> omega
  · intro le
    exact forget_rising X ((price_ordered X pos).mpr ⟨by decide,by simpa using le⟩)

theorem edge_gap (X : Bits (t+1)) (pos : 0<t) :
    possible X t 0 2 ∧ ¬possible X t 0 1 ∧
      mustReadOwn X t 0 3 ∧ ¬mustReadOwn X t 0 2 := by
  rw [bit_no_final,zero_price,bit_own_no_final X pos]
  exact ⟨le_rfl,by omega,forget_rising X
    ((price_ordered X pos).mpr ⟨by decide,by omega⟩),by omega⟩

theorem slots64 (X : Bits 64) :
    ¬possible X 1 0 10 ∧ orderedOwn X 4 0 17 ∧ ¬orderedOwn X 4 0 16 := by
  rw [price_ordered X (by decide : 0<4),price_ordered X (by decide : 0<4)]
  refine ⟨?_,by decide⟩
  rintro ⟨U,l,F,q,u,c,a,b,g⟩
  have low := one_without_terminal g a b _ rfl
  have hi := Nat.mul_le_mul c (Nat.succ_le_succ c)
  exact (by decide : ¬2*(64+1)≤10*11) (low.trans hi)

#print axioms forget_rising
#print axioms zero_price
#print axioms large_probe
#print axioms rest_price
#print axioms bit_no_final
#print axioms bit_own_no_final
#print axioms edge_gap
#print axioms slots64
end
end Revise.Replay
