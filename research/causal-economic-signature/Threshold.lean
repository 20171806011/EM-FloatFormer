import Actions
noncomputable section
namespace Recovery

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

end Recovery

#print axioms Recovery.isolate_price
#print axioms Recovery.isolated_bid
#print axioms Recovery.isolated_other
#print axioms Recovery.must_buy
#print axioms Recovery.must_stop
#print axioms Recovery.local_threshold
