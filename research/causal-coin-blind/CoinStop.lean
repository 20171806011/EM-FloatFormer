import CoinCompare
import CoinThree

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {t m n : ℕ}

/-- A stopping test may inspect the whole word, but it does not change the
writer or reader. Depth zero forces a stop. All costs include word mass. -/
def stopped (D : Device S) (f : Word → Bool) : ℕ → Word → ℝ
  | 0, x => loss D mix truth x
  | n+1, x => if f x then loss D mix truth x else
      stopped D f n (x ++ [false]) + stopped D f n (x ++ [true])

def ceilingCost (D : Device S) : ℕ → Word → ℝ
  | 0, x => loss D mix truth x
  | n+1, x => max (loss D mix truth x)
      (ceilingCost D n (x ++ [false]) + ceilingCost D n (x ++ [true]))

def premium (D : Device S) (n : ℕ) (x : Word) :=
  ceilingCost D n x - loss D mix truth x

def extra (D : Device S) (t n : ℕ) := nodes t (premium D n) []
def stopRisk (D : Device S) (f : Word → Bool) (t n : ℕ) := nodes t (stopped D f n) []

theorem node_sub (F G : Word → ℝ) (x : Word) (n : ℕ) :
    nodes n (fun y => F y - G y) x = nodes n F x - nodes n G x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [nodes,ih,ih,nodes,nodes]; ring

theorem node_cat (F : Word → ℝ) (x : Word) (m n : ℕ) :
    nodes (m+n) F x = nodes m (nodes n F) x := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,nodes]
  | succ m ih => rw [Nat.succ_add,nodes,ih,ih,nodes]

theorem premium_nn (D : Device S) (n : ℕ) (x : Word) : 0 ≤ premium D n x := by
  apply sub_nonneg.mpr
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem ceiling_mono (D : Device S) (x : Word) (e : m ≤ n) :
    ceilingCost D m x ≤ ceilingCost D n x := by
  induction m generalizing n x with
  | zero => exact sub_nonneg.mp (premium_nn D _ x)
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [ceilingCost,ceilingCost]
      exact max_le_max le_rfl (add_le_add (ih _ (by omega)) (ih _ (by omega)))

theorem extra_mono (D : Device S) (t : ℕ) (e : m ≤ n) : extra D t m ≤ extra D t n :=
  node_order (fun x _ => sub_le_sub_right (ceiling_mono D x e) _)

theorem extra_zero (D : Device S) (t : ℕ) : extra D t 0 = 0 := by
  rw [extra]
  unfold premium
  rw [node_sub]
  exact sub_self _

theorem past_sum (D : Device S) (t n : ℕ) :
    nodes t (ceilingCost D n) [] = risk D mix truth t + extra D t n := by
  rw [extra]
  unfold premium
  rw [node_sub,risk]
  ring

theorem ceiling_wait (D : Device S) (x : Word) (m n : ℕ) :
    nodes m (ceilingCost D n) x ≤ ceilingCost D (m+n) x := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,nodes]
  | succ m ih =>
    rw [Nat.succ_add,nodes,ceilingCost]
    exact le_trans (add_le_add (ih _) (ih _)) (le_max_right _ _)

theorem stop_le (D : Device S) (f : Word → Bool) (n : ℕ) (x : Word) :
    stopped D f n x ≤ ceilingCost D n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stopped,ceilingCost]
    split
    · exact le_max_left _ _
    exact le_trans (add_le_add (ih _) (ih _)) (le_max_right _ _)

theorem delay_le (D : Device S) (f : Word → Bool) {u : ℕ} (l : t ≤ u) (n : ℕ) :
    stopRisk D f u n ≤ risk D mix truth t + extra D t (u-t+n) := by
  rw [← past_sum,stopRisk]
  conv_lhs => rw [← Nat.add_sub_of_le l,node_cat]
  apply node_order
  intro x _
  exact le_trans (node_order (fun y _ => stop_le _ _ _ y)) (ceiling_wait D x _ _)

theorem stop_now (D : Device S) (f : Word → Bool) (t : ℕ) :
    stopRisk D f t 0 = risk D mix truth t := rfl

end Needle

#print axioms Needle.node_sub
#print axioms Needle.node_cat
#print axioms Needle.premium_nn
#print axioms Needle.ceiling_mono
#print axioms Needle.extra_mono
#print axioms Needle.extra_zero
#print axioms Needle.past_sum
#print axioms Needle.ceiling_wait
#print axioms Needle.stop_le
#print axioms Needle.delay_le
#print axioms Needle.stop_now
