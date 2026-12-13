import Bounds
noncomputable section
namespace Recovery

variable {H A O W : Type}


structure Move (A W : Type) where
  buy : Option A
  say : ℝ
  send : W

abbrev Policy (A O W : Type) := Script A O (Move A W)

variable [Fintype O]

def allowed (h : H) : Tree H A O W → Policy A O W → Prop
  | .endAt r, π => r.valid h (π []).send
  | .ask r _ n, π => match (π []).buy with
    | none => r.valid h (π []).send
    | some a => ∀ o, allowed h (n a o) (child π a o)

def loss (h : H) : Tree H A O W → Tariff A O → Policy A O W → ℝ
  | .endAt r, _, π => brier (r.p h) (π []).say
  | .ask r l n, P, π => match (π []).buy with
    | none => brier (r.p h) (π []).say
    | some a => price P a + ∑ o, l.q h a o * loss h (n a o) (child P a o) (child π a o)

variable [Fintype A]

def wins (h : H) (t : Tree H A O W) (P : Tariff A O) (π : Policy A O W) :=
  allowed h t π ∧ loss h t P π=opt h t P

def localWin (S : Set H) (t : Tree H A O W) :=
  ∀ P, ∃ π, ∀ h ∈ S, wins h t P π

def fullWin (S : Set H) : Tree H A O W → Prop
  | .endAt r => localWin S (.endAt r : Tree H A O W)
  | .ask r l n => localWin S (.ask r l n) ∧ ∀ a o, fullWin S (n a o)

theorem floor_loss (h : H) (t : Tree H A O W) (P : Tariff A O) (π : Policy A O W) :
    opt h t P ≤ loss h t P π := by
  induction t generalizing P π with
  | endAt r =>
    rw [opt,desk,gain,loss,sub_zero,floor_score]
    exact le_add_of_nonneg_right (sq_nonneg _)
  | ask r l n ih =>
    rw [opt,desk,bellman,loss]
    cases e : (π []).buy with
    | none =>
      rw [floor_score]
      exact (sub_le_self _ (rest _)).trans (le_add_of_nonneg_right (sq_nonneg _))
    | some a =>
      have d := offer (bid r l n h P) a
      rw [bid,amount] at d
      dsimp only
      have f := Finset.sum_le_sum (s:=Finset.univ) (fun o _ =>
        mul_le_mul_of_nonneg_left (ih a o (child P a o) (child π a o)) (l.pos h a o).le)
      unfold opt at f
      linarith

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem optimal_move (h : H) (P : Tariff A O) (π : Policy A O W)
    (e : wins h (.ask r l n) P π) :
    pick (bid r l n h P) (π []).buy=best (bid r l n h P) := by
  have f := e.2
  rw [opt,desk,bellman,loss] at f
  apply le_antisymm (picked _ _)
  cases z : (π []).buy with
  | none =>
    rw [z,floor_score] at f
    rw [pick]
    nlinarith
  | some a =>
    rw [z] at f
    have d := Finset.sum_le_sum (s:=Finset.univ) (fun o _ =>
      mul_le_mul_of_nonneg_left (floor_loss h (n a o) (child P a o) (child π a o))
        (l.pos h a o).le)
    rw [pick,bid,amount]
    unfold opt at d
    linarith

theorem halt (h : H) (π : Policy A O W) (e : wins h (.ask r l n) (top 1) π) :
    (π []).buy=none := by
  have d := optimal_move r l n h (top 1) π e
  cases z : (π []).buy with
  | none => rfl
  | some a =>
    rw [z,pick] at d
    exact False.elim ((costly r l n h a).not_ge ((rest _).trans_eq d.symm))

end Recovery

#print axioms Recovery.floor_loss
#print axioms Recovery.optimal_move
#print axioms Recovery.halt
