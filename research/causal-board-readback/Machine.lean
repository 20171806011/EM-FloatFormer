import ReadTree
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Lamp (k : ℕ) := Wire k × Bool
def clash (k : ℕ) : Calendar k := ⟨1,fun _ G => G.card=1⟩
def bit {k : ℕ} (B : Board (Wire k)) (a : Lamp k) := decide (a∈B)

structure Micro (k m : ℕ) where
  test : Option (Gate k)
  lamp : Bool → Lamp k
  save : Bool → Bits m

/-- The only lasting channels are the deployed board and m private bits.
After the bit probes, a leaf chooses one environmental action. The receipt
then determines the lamp to set and the replacement private state. -/
abbrev Code (k m : ℕ) := ℕ → Bits m → Tree (Lamp k) (Micro k m)
structure Machine (k m : ℕ) where
  code : Code k m
  start : Bits m
  board : Policy (World k) (Wire k)
  state : World k → ℕ → Bits m

variable {k m R Q : ℕ}
namespace Machine
def program (d : Machine k m) (x : World k) (t : ℕ) := d.code t (d.state x t)
def view (d : Machine k m) (x : World k) (t : ℕ) := bit (d.board x t)
def leaf (d : Machine k m) (x : World k) (t : ℕ) := (d.program x t).out (d.view x t)
def price (d : Machine k m) (x : World k) (t : ℕ) := (d.program x t).cost (d.view x t)
def action (d : Machine k m) : Choice (World k) (Gate k) := fun x t => (d.leaf x t).test
def heard (d : Machine k m) (x : World k) (t : ℕ) :=
  result (apparatus (clash k)) d.action x t
def emit (d : Machine k m) (x : World k) (t : ℕ) := (d.leaf x t).lamp (d.heard x t)
def save (d : Machine k m) (x : World k) (t : ℕ) := (d.leaf x t).save (d.heard x t)
def Batch (d : Machine k m) := ∀ t s,(d.code t s).Batch
end Machine

structure Runs (d : Machine k m) (R Q : ℕ) : Prop where
  initial : ∀ x,d.board x 0=∅
  reset : ∀ x,d.state x 0=d.start
  valid : ∀ x t,t<k+4 → permit (apparatus (clash k)) t (d.action x t)
  write : ∀ x t,t<k+4 → d.board x (t+1)=insert (d.emit x t) (d.board x t)
  next : ∀ x t,t<k+4 → d.state x (t+1)=d.save x t
  terminal : ∀ x t,k+4≤t → d.board x t=ideal (word x)
  reads : ∀ x,bill d.action x 0 (k+4)≤R
  probes : ∀ x, (∑ t∈range (k+4),d.price x t)≤Q

def Possible (k m R Q : ℕ) := ∃ d : Machine k m,Runs d R Q
def Batched (k m R Q : ℕ) := ∃ d : Machine k m,d.Batch ∧ Runs d R Q

variable {d : Machine k m} {x y : World k} {s t : ℕ}

theorem clock_exact (k : ℕ) : deadline (clash k)=k+4 := rfl
theorem bits_size (m : ℕ) : Fintype.card (Bits m)=2^m := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
theorem output_size (k : ℕ) : Fintype.card (World k)=2^(k+2) := by
  rw [Fintype.card_prod,bits_size,pow_add];rfl

theorem histories (ok : Runs d R Q) (le : t≤k+4)
    (h : same (induced (apparatus (clash k)) d.action) t x y) :
    d.board x t=d.board y t ∧ d.state x t=d.state y t := by
  induction t with
  | zero => rw [ok.initial,ok.initial,ok.reset,ok.reset];exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨b,a⟩ := ih (by omega) (before h (by omega))
    have out : d.leaf x n=d.leaf y n := by simp [Machine.leaf,Machine.view,Machine.program,b,a]
    have e : d.heard x n=d.heard y n := h n (by omega)
    rw [ok.write x n le,ok.write y n le,ok.next x n le,ok.next y n le]
    simp only [Machine.emit,Machine.save,out,e,b,and_self]

theorem sub_board (ok : Runs d R Q) (x : World k) (early : s≤t) (le : t≤k+4) :
    d.board x s ⊆ d.board x t := by
  induction t,early using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    rw [ok.write _ _ le]
    exact (ih (by omega)).trans (subset_insert _ _)

theorem clean (ok : Runs d R Q) (x : World k) (le : t≤k+4) :
    d.board x t⊆ideal (word x) := by
  rw [←ok.terminal x (k+4) le_rfl]
  exact sub_board ok x le le_rfl

theorem deploy (ok : Runs d R Q) : Deploy (clash k) R 0 d.action := by
  unfold Deploy Dispatch
  rw [clock_exact]
  refine ⟨⟨fun x _ t _ h => ok.valid x t (by omega),?_,fun x _ => ok.reads x⟩,
    d.board,⟨?_,ok.initial,?_,fun x => ok.terminal x _ le_rfl⟩,?_⟩
  · intro x _ y _ i e g
    obtain ⟨b,a⟩ := histories ok e.le ((chain_same _ _ _ _ _).mp g)
    simp [Machine.action,Machine.leaf,Machine.program,Machine.view,b,a]
  · intro t x y h
    by_cases early : t≤k+4
    · exact (histories ok early h).1
    rw [ok.terminal _ _ (by omega),ok.terminal _ _ (by omega),
      ←ok.terminal x (k+4) le_rfl,←ok.terminal y (k+4) le_rfl]
    exact (histories ok le_rfl (before h (by omega))).1
  · intro x j le
    rw [flat_slots,ok.write x j le]
    have add : insert (d.emit x j) (d.board x j) \ d.board x j ⊆ {d.emit x j} := by
      intro a m
      obtain ⟨h,b⟩ := mem_sdiff.mp m
      exact mem_singleton.mpr ((mem_insert.mp h).resolve_right b)
    rw [dist,sdiff_eq_empty_iff_subset.mpr (subset_insert _ _),card_empty,zero_add]
    simpa using card_le_card add
  intro x t le
  change (d.board x t \ ideal (word x)).card≤0
  rw [sdiff_eq_empty_iff_subset.mpr (clean ok x le),card_empty]

#print axioms clock_exact
#print axioms bits_size
#print axioms output_size
#print axioms histories
#print axioms sub_board
#print axioms clean
#print axioms deploy
end Reveal.Acquire.Feedback
