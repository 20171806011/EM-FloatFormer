import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

-- Peak
noncomputable section
namespace Holes

variable {A : Type} [Fintype A]

def pick (u : A → ℝ) : Option A → ℝ
  | none => 0
  | some a => u a

def best (u : A → ℝ) := Finset.univ.sup' Finset.univ_nonempty (pick u)

theorem picked (u : A → ℝ) (a : Option A) : pick u a ≤ best u :=
  Finset.le_sup' (pick u) (Finset.mem_univ _)

theorem rest (u : A → ℝ) : 0 ≤ best u := picked u none
theorem offer (u : A → ℝ) (a : A) : u a ≤ best u := picked u (some a)

theorem best_le {u : A → ℝ} {x : ℝ} (p : 0 ≤ x) (q : ∀ a, u a ≤ x) : best u ≤ x := by
  apply Finset.sup'_le
  rintro (_|a) _
  · exact p
  exact q a

theorem maximizer (u : A → ℝ) : ∃ a, pick u a=best u := by
  obtain ⟨a,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (pick u)
  exact ⟨a,e.symm⟩

theorem best_mono {u v : A → ℝ} (g : ∀ a, u a ≤ v a) : best u ≤ best v :=
  best_le (rest v) (fun a => (g a).trans (offer v a))

theorem best_clamp (u : A → ℝ) : best (fun a => max 0 (u a))=best u :=
  le_antisymm (best_le (rest u) (fun a => max_le (rest u) (offer u a)))
    (best_mono (fun _ => le_max_right _ _))

theorem best_shift (u : A → ℝ) {t : ℝ} (p : 0 ≤ t) :
    best (fun a => u a-t)=max 0 (best u-t) := by
  apply le_antisymm
  · exact best_le (le_max_left _ _) (fun a =>
      le_trans (sub_le_sub_right (offer u a) t) (le_max_right _ _))
  refine max_le (rest _) ?_
  rw [sub_le_iff_le_add]
  exact best_le (add_nonneg (rest _) p) (fun a => sub_le_iff_le_add.mp
    (offer (fun i => u i-t) a))

theorem clip_pos {x : ℝ} (h : 0 < max 0 x) : 0 < x :=
  (lt_max_iff.mp h).resolve_left (lt_irrefl _)

theorem clip_sub (x : ℝ) {t : ℝ} (p : 0 ≤ t) :
    max 0 (max 0 x - t) = max 0 (x-t) := by
  rcases le_total 0 x with q|q
  · rw [max_eq_right q]
  rw [max_eq_left q,max_eq_left (show 0-t ≤ 0 by linarith),
    max_eq_left (show x-t ≤ 0 by linarith)]

end Holes
end

-- Market
noncomputable section
namespace Holes

variable {H A O W : Type}

structure Desk (H W : Type) where
  p : H → ℝ
  lo : ∀ h, 0 ≤ p h
  hi : ∀ h, p h ≤ 1
  valid : H → W → Prop
  possible : ∀ h, ∃ w, valid h w

structure Law (H A O : Type) [Fintype O] where
  q : H → A → O → ℝ
  nonneg : ∀ h a o, 0 ≤ q h a o
  total : ∀ h a, ∑ o, q h a o=1

inductive Tree (H A O W : Type) [Fintype O]
  | endAt (r : Desk H W)
  | ask (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

abbrev Script (A O B : Type) := List (A × O) → B
abbrev Tariff (A O : Type) := Script A O (A → ℝ)

def child {B : Type} (P : Script A O B) (a : A) (o : O) : Script A O B :=
  fun w => P ((a,o)::w)
def stitch {B : Type} (root : B) (Q : A → O → Script A O B) : Script A O B
  | [] => root
  | (a,o)::w => Q a o w

def price (P : Tariff A O) (a : A) := max 0 (P [] a)
def free : Tariff A O := fun _ _ => 0
def top (t : ℝ) : Tariff A O := stitch (fun _ => t) (fun _ _ => free)

theorem price_free (a : A) : price (free (O:=O)) a=0 := by simp [price,free]
theorem price_top {t : ℝ} (p : 0 ≤ t) (a : A) : price (top (O:=O) t) a=t := max_eq_right p

theorem below {B : Type} (f : B) (Q : A → O → Script A O B) (a : A) (o : O) :
    child (stitch f Q) a o=Q a o := rfl

def brier (p d : ℝ) := (1-p)*d^2+p*(1-d)^2
def risk (r : Desk H W) (h : H) := r.p h*(1-r.p h)

theorem floor_score (r : Desk H W) (h : H) (d : ℝ) :
    brier (r.p h) d=risk r h+(d-r.p h)^2 := by unfold brier risk; ring

theorem strict_score (r : Desk H W) (h : H) (d : ℝ) :
    brier (r.p h) d=risk r h ↔ d=r.p h := by
  rw [floor_score,add_eq_left,sq_eq_zero_iff,sub_eq_zero]

theorem risk_pos (r : Desk H W) (h : H) : 0 ≤ risk r h :=
  mul_nonneg (r.lo h) (sub_nonneg.mpr (r.hi h))

theorem risk_small (r : Desk H W) (h : H) : risk r h < 1 := by
  unfold risk
  nlinarith [sq_nonneg (r.p h-1/2)]

variable [Fintype O]

def desk : Tree H A O W → Desk H W
  | .endAt r => r
  | .ask r _ _ => r

theorem prob_le (l : Law H A O) (h : H) (a : A) (o : O) : l.q h a o ≤ 1 :=
  (Finset.single_le_sum (f:=l.q h a) (fun t _ => (l.nonneg h a t))
    (Finset.mem_univ o)).trans_eq (l.total h a)

variable [Fintype A]

def gain (h : H) : Tree H A O W → Tariff A O → ℝ
  | .endAt _, _ => 0
  | .ask r l n, P => best fun a =>
      risk r h - (∑ o, l.q h a o * (risk (desk (n a o)) h -
        gain h (n a o) (child P a o))) - price P a

def amount (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)
    (h : H) (P : Tariff A O) (a : A) :=
  risk r h - ∑ o, l.q h a o * (risk (desk (n a o)) h - gain h (n a o) (child P a o))

def bid (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)
    (h : H) (P : Tariff A O) (a : A) :=
  amount r l n h P a-price P a

def opt (h : H) (t : Tree H A O W) (P : Tariff A O) :=
  risk (desk t) h - gain h t P

theorem bellman (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)
    (h : H) (P : Tariff A O) : gain h (.ask r l n) P = best (bid r l n h P) := rfl

end Holes
end

-- Bounds
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]


theorem gain_nonneg (h : H) (t : Tree H A O W) (P : Tariff A O) : 0 ≤ gain h t P := by
  cases t
  · exact le_rfl
  exact rest _

theorem opt_nonneg (h : H) (t : Tree H A O W) (P : Tariff A O) : 0 ≤ opt h t P := by
  induction t generalizing P with
  | endAt r => simpa [opt,desk,gain] using risk_pos r h
  | ask r l n ih =>
    unfold opt
    rw [desk,bellman,sub_nonneg]
    apply best_le (risk_pos r h)
    intro a
    have e := Finset.sum_nonneg (s:=Finset.univ) (fun o _ =>
      mul_nonneg (l.nonneg h a o) (ih a o (child P a o)))
    exact (sub_le_self _ (show 0 ≤ price P a from le_max_left _ _)).trans (sub_le_self _ e)

theorem gain_max (h : H) (t : Tree H A O W) (P : Tariff A O) :
    gain h t P ≤ gain h t free := by
  induction t generalizing P with
  | endAt r => exact le_rfl
  | ask r l n ih =>
    rw [bellman,bellman]
    apply best_mono
    intro a
    unfold bid amount
    rw [price_free,sub_zero]
    apply le_trans (sub_le_self _ (show 0 ≤ price P a from le_max_left _ _))
    apply sub_le_sub_left
    exact Finset.sum_le_sum (fun o _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_left (ih a o (child P a o)) _) (l.nonneg _ _ _))

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem amount_max (h : H) (P : Tariff A O) (a : A) :
    amount r l n h P a ≤ amount r l n h free a := by
  apply sub_le_sub_left
  exact Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (gain_max h (n a o) (child P a o)) _) (l.nonneg _ _ _))

theorem amount_small (h : H) (P : Tariff A O) (a : A) :
    amount r l n h P a < 1 := by
  apply lt_of_le_of_lt _ (risk_small r h)
  apply sub_le_self
  exact Finset.sum_nonneg (fun o _ => mul_nonneg
    (l.nonneg _ _ _) (opt_nonneg h (n a o) (child P a o)))

theorem shift_gain (h : H) (t : Tree H A O W) {u : ℝ} (p : 0 ≤ u) :
    gain h t (top u)=max 0 (gain h t free-u) := by
  cases t with
  | endAt s => simp [gain, max_eq_left (show -u ≤ 0 by linarith)]
  | ask s q m =>
    rw [bellman,bellman,← best_shift _ p]
    congr 1
    funext a
    rw [bid,bid,price_free,price_top p,sub_zero]; rfl

theorem costly (h : H) (a : A) : bid r l n h (top 1) a < 0 := by
  rw [bid,price_top zero_le_one,sub_neg]
  exact amount_small _ _ _ _ _ _

end Holes
end

-- Policy
noncomputable section
namespace Holes

variable {H A O W : Type}


structure Move (A W : Type) where
  buy : Option A
  say : ℝ
  send : W

abbrev Policy (A O W : Type) := Script A O (Move A W)

variable [Fintype O]

def allowed (h : H) : Tree H A O W → Policy A O W → Prop
  | .endAt r, π => r.valid h (π []).send
  | .ask r l n, π => match (π []).buy with
    | none => r.valid h (π []).send
    | some a => ∀ o, 0 < l.q h a o → allowed h (n a o) (child π a o)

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
        mul_le_mul_of_nonneg_left (ih a o (child P a o) (child π a o)) (l.nonneg h a o))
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
        (l.nonneg h a o))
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

end Holes
end

-- Actions
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]


theorem mandated (t : Tree H A O W) (h : H) (π : Policy A O W)
    (b : wins h t (top 1) π) :
    (π []).say=(desk t).p h ∧ (desk t).valid h (π []).send := by
  obtain ⟨v,u⟩ := b
  have e := gain_nonneg h t (top 1)
  unfold opt at u
  cases t with
  | endAt r =>
    rw [desk,loss,gain,sub_zero] at u
    exact ⟨(strict_score _ _ _).mp u,v⟩
  | ask r l n =>
    have a := halt r l n h π ⟨v,u⟩
    rw [allowed,a] at v
    rw [loss,a] at u
    change brier _ _ = _ at u
    rw [desk] at u
    refine ⟨(strict_score _ _ _).mp (le_antisymm (u.le.trans (sub_le_self _ e)) ?_),v⟩
    rw [floor_score]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Holes
end

-- Threshold
noncomputable section
namespace Holes

variable {H A O W : Type}

open scoped Classical

def isolate (P : Tariff A O) (a : A) (x : ℝ) : Tariff A O :=
  stitch (fun b => if b=a then x else 1) (child P)

theorem isolate_price (P : Tariff A O) (a : A) {x : ℝ} (p : 0 ≤ x) :
    price (isolate P a x) a=x := by
  simp only [price,isolate,stitch,ite_true,max_eq_right p]

variable [Fintype O] [Fintype A]
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem isolated_bid (h : H) (P : Tariff A O) (a : A) {x : ℝ} (p : 0 ≤ x) :
    bid r l n h (isolate P a x) a=amount r l n h P a-x := by
  rw [bid,isolate_price _ _ p]; rfl

theorem isolated_other (h : H) (P : Tariff A O) {a b : A} (e : b ≠ a) (x : ℝ) :
    bid r l n h (isolate P a x) b < 0 := by
  have f : price (isolate P a x) b=1 := by simp [price,isolate,stitch,e]
  rw [bid,f,sub_neg]; exact amount_small _ _ _ _ _ _

theorem must_buy (h : H) (P : Tariff A O) (a : A) {x : ℝ} (p : 0 ≤ x)
    (b : x < max 0 (amount r l n h P a)) {π : Policy A O W}
    (v : wins h (.ask r l n) (isolate P a x) π) : (π []).buy=some a := by
  have y := optimal_move _ _ _ _ _ _ v
  have z : 0 < bid r l n h (isolate P a x) a := by
    rw [isolated_bid _ _ _ _ _ _ p,sub_pos]
    exact (lt_max_iff.mp b).resolve_left p.not_gt
  have u := z.trans_le (offer _ a)
  rw [← y] at u
  cases e : (π []).buy with
  | none => rw [e,pick] at u; exact False.elim (lt_irrefl _ u)
  | some c =>
    by_cases t : c=a
    · rw [t]
    rw [e,pick] at u
    exact False.elim ((isolated_other r l n h P t x).not_ge u.le)

theorem must_stop (h : H) (P : Tariff A O) (a : A) {x : ℝ}
    (b : max 0 (amount r l n h P a) < x) {π : Policy A O W}
    (v : wins h (.ask r l n) (isolate P a x) π) : (π []).buy=none := by
  have y := optimal_move _ _ _ _ _ _ v
  have z : 0 < x := (le_max_left _ _).trans_lt b
  have u := (rest _).trans_eq y.symm
  cases e : (π []).buy with
  | none => rfl
  | some c =>
    rw [e,pick] at u
    by_cases t : c=a
    · rw [t,isolated_bid r l n _ _ _ z.le,sub_nonneg] at u
      exact False.elim ((le_max_right _ _).trans_lt b |>.not_ge u)
    exact False.elim ((isolated_other r l n h P t x).not_ge u)

theorem local_threshold {S : Set H} (e : localWin S (.ask r l n)) {h k : H}
    (u : h ∈ S) (v : k ∈ S) (P : Tariff A O) (a : A) :
    max 0 (amount r l n h P a)=max 0 (amount r l n k P a) := by
  have no {i j : H} (s : i ∈ S) (t : j ∈ S)
      (b : max 0 (amount r l n i P a) < max 0 (amount r l n j P a)) : False := by
    let x := (max 0 (amount r l n i P a)+max 0 (amount r l n j P a))/2
    have f : max 0 (amount r l n i P a)<x := by unfold x; linarith
    have g : x<max 0 (amount r l n j P a) := by unfold x; linarith
    obtain ⟨π,y⟩ := e (isolate P a x)
    have z := must_stop _ _ _ i P a f (y i s)
    rw [must_buy _ _ _ j P a ((le_max_left _ _).trans f.le) g (y j t)] at z
    contradiction
  exact le_antisymm (le_of_not_gt (no v u)) (le_of_not_gt (no u v))

end Holes
end

#print axioms Holes.picked
#print axioms Holes.rest
#print axioms Holes.offer
#print axioms Holes.best_le
#print axioms Holes.maximizer
#print axioms Holes.best_mono
#print axioms Holes.best_clamp
#print axioms Holes.best_shift
#print axioms Holes.clip_pos
#print axioms Holes.clip_sub
#print axioms Holes.price_free
#print axioms Holes.price_top
#print axioms Holes.below
#print axioms Holes.floor_score
#print axioms Holes.strict_score
#print axioms Holes.risk_pos
#print axioms Holes.risk_small
#print axioms Holes.prob_le
#print axioms Holes.bellman
#print axioms Holes.gain_nonneg
#print axioms Holes.opt_nonneg
#print axioms Holes.gain_max
#print axioms Holes.amount_max
#print axioms Holes.amount_small
#print axioms Holes.shift_gain
#print axioms Holes.costly
#print axioms Holes.floor_loss
#print axioms Holes.optimal_move
#print axioms Holes.halt
#print axioms Holes.mandated
#print axioms Holes.isolate_price
#print axioms Holes.isolated_bid
#print axioms Holes.isolated_other
#print axioms Holes.must_buy
#print axioms Holes.must_stop
#print axioms Holes.local_threshold
