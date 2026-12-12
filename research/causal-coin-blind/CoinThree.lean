import CoinFrozen

noncomputable section
namespace Needle

inductive Tag
  | low | mid | high
deriving DecidableEq

open Tag

instance : Fintype Tag where
  elems := {low,mid,high}
  complete s := by cases s <;> simp

theorem tag_size : Fintype.card Tag = 3 := by decide

def pick (s : Tag) (l m r : ℝ) : ℝ :=
  match s with
  | low => l
  | mid => m
  | high => r

def rise : Tag → Tag
  | low => mid
  | mid => high
  | high => high

def fall : Tag → Tag
  | low => low
  | mid => low
  | high => mid

/-- The write at clock t consumes bit t+1. -/
def shortWrite (t : ℕ) (s : Tag) (b : Bool) : Tag :=
  if t = 0 then (if b then high else low) else
  if t = 1 then (if b then rise s else fall s) else
  if t = 2 ∨ t = 4 then (if b then rise s else s) else
  if t = 3 then (if b then s else fall s) else s

def shortRead (t : ℕ) (s : Tag) : ℝ :=
  if t = 0 then 1/2 else
  if t = 1 then pick s (3/8) (1/2) (5/8) else
  if t = 2 ∨ t = 4 then pick s (3/10) (1/2) (7/10) else
  if t = 3 then pick s (15/56) (3/8) (5/8) else
  pick s (1/4) (1/4) (3/4)

def short : Device Tag where
  start := mid
  write := shortWrite
  read := shortRead
  valid t s := by
    unfold shortRead
    split_ifs <;> cases s <;> norm_num [pick]

theorem lock_after {x : Word} (a : 5 ≤ x.length) :
    out short x = pick (state short x) (1/4) (1/4) (3/4) := by
  change shortRead x.length _ = _
  unfold shortRead
  split_ifs <;> first | omega | rfl

theorem stays_locked (x : Word) (b : Bool) (a : 5 ≤ x.length) :
    out short (x ++ [b]) = out short x := by
  rw [lock_after (by simp;omega),lock_after a,one_write]
  have g : shortWrite x.length (state short x) b = state short x := by
    unfold shortWrite
    split_ifs <;> first | omega | rfl
  exact congrArg (fun z => pick z (1/4) (1/4) (3/4)) g

theorem short_freezes {n : ℕ} (h : 5 ≤ n) :
    risk short mix truth n = risk short mix truth 5 := by
  apply frozen_risk _ stays_locked h
  intro x a
  rw [lock_after a]
  cases state short x <;> simp [pick]

set_option maxHeartbeats 1600000 in
theorem short_prices :
    risk short mix truth 0 = 0 ∧ risk short mix truth 1 = 0 ∧
    risk short mix truth 2 = 0 ∧ risk short mix truth 3 = 3/128 ∧
    risk short mix truth 4 = 33/1280 ∧ risk short mix truth 5 = 115/2048 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [risk,nodes,loss_eq,out,state,walk,short,shortRead,shortWrite,
    pick,rise,fall,mix,iid,pbit,abs_of_neg,abs_of_nonneg]

theorem mean_forever (n : ℕ) : risk short mix truth n ≤ 115/2048 := by
  obtain ⟨a,b,c,d,e,f⟩ := short_prices
  rcases le_or_gt 5 n with g|g
  · exact (short_freezes g).trans_le f.le
  have j : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases j with u|u|u|u|u <;> rw [u] <;> linarith

end Needle

#print axioms Needle.tag_size
#print axioms Needle.lock_after
#print axioms Needle.stays_locked
#print axioms Needle.short_freezes
#print axioms Needle.short_prices
#print axioms Needle.mean_forever
