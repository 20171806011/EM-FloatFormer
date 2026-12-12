import CoinSnapshot

noncomputable section
namespace Needle

/-- Markov continuation, conditional on a preceding observed bit. -/
def mark (prev : Bool) : Word → ℝ
  | [] => 1
  | b :: w => pbit prev b * mark b w

def lastFrom (prev : Bool) : Word → Bool
  | [] => prev
  | b :: w => lastFrom b w

def chain (x : Word) := (mark false x + mark true x)/2
def nextMark (x : Word) := if x.length = 0 then (1:ℝ)/2 else pbit (lastFrom false x) true

theorem mark_cat (i : Bool) (x y : Word) :
    mark i (x ++ y) = mark i x * mark (lastFrom i x) y := by
  induction x generalizing i with
  | nil => simp [mark,lastFrom]
  | cons b x h => simp [mark,lastFrom,h,mul_assoc]

theorem chain_cons (b : Bool) (w : Word) : chain (b :: w) = mark b w / 2 := by
  cases b <;> norm_num [chain,mark,pbit] <;> ring

theorem stationary (x : Word) : chain (false :: x) + chain (true :: x) = chain x := by
  rw [chain_cons,chain_cons,chain]
  ring

theorem mark_balance (i : Bool) : Balanced (mark i) := by
  refine ⟨rfl,?_,fun x => ?_⟩
  · intro x
    induction x generalizing i with
    | nil => norm_num [mark]
    | cons b x ih => exact mul_pos (coin_pos _ _) (ih b)
  rw [mark_cat,mark_cat]
  cases lastFrom i x <;> norm_num [mark,pbit] <;> ring

theorem chain_balance : Balanced chain := by
  refine ⟨by norm_num [chain,mark],fun x => ?_,fun x => ?_⟩
  · exact div_pos (add_pos ((mark_balance _).2.1 _) ((mark_balance _).2.1 _)) (by norm_num)
  unfold chain
  linarith only [(mark_balance false).2.2 x,(mark_balance true).2.2 x]

theorem markov_rule (x : Word) : chain (x ++ [true]) = chain x * nextMark x := by
  cases x with
  | nil => norm_num [chain,mark,pbit,nextMark]
  | cons b x =>
    rw [List.cons_append,chain_cons,chain_cons,mark_cat]
    simp only [nextMark,List.length_cons,Nat.succ_ne_zero,ite_false,lastFrom,mark]
    ring

def tracker : Device Bool where
  start := false
  write _ _ b := b
  read t s := if t = 0 then 1/2 else pbit s true
  valid t s := by cases s <;> unfold pbit <;> split_ifs <;> norm_num

theorem tracker_walk (x : Word) (t : ℕ) (b : Bool) :
    walk tracker t b x = lastFrom b x := by
  induction x generalizing b t with
  | nil => rfl
  | cons c x h => exact h (t+1) c

theorem tracker_exact (x : Word) : out tracker x = nextMark x := by
  rw [out,state,tracker_walk]
  rfl

theorem tracker_mean (t : ℕ) : risk tracker chain nextMark t = 0 := by
  have z (x : Word) : nodes t (loss tracker chain nextMark) x = 0 := by
    induction t generalizing x with
    | zero => simp [nodes,loss,tracker_exact]
    | succ t ih => simp only [nodes,ih,add_zero]
  exact z []

variable {S : Type} [Fintype S] {D : Device S} {T : ℕ}

theorem small_equal (g : Fintype.card S ≤ 1) (x y : Word) (l : x.length = y.length) :
    out D x = out D y := by
  rw [out,out,l,Fintype.card_le_one_iff.mp g (state D x) (state D y)]

theorem nonempty_device (A : Device S) : 1 ≤ Fintype.card S :=
  Fintype.card_pos_iff.mpr ⟨A.start⟩

/-- Even in mean, one state fails the first nontrivial cut. -/
theorem chain_width (w T : ℕ) (p : 0 < T) :
    (UniformRoom w nextMark T (1/16) ↔ 2 ≤ w) ∧
    (MeanRoom w chain nextMark T (1/16) ↔ 2 ≤ w) := by
  constructor
  · constructor
    · rintro ⟨A,s,F,h,g⟩
      by_contra! k
      have x := abs_le.mp (g [false] (by simp;omega))
      have y := abs_le.mp (g [true] (by simp;omega))
      rw [small_equal (D := F) (by omega) [false] [true] rfl] at x
      norm_num [nextMark,lastFrom,pbit] at x y
      linarith
    intro h
    exact ⟨Bool,inferInstance,tracker,by simpa using h,fun x _ => by
      rw [tracker_exact,sub_self,abs_zero];norm_num⟩
  constructor
  · rintro ⟨A,s,F,h,g⟩
    by_contra! k
    have x := g 1 p
    norm_num [risk,nodes,loss,chain,mark,nextMark,lastFrom,pbit] at x
    rw [small_equal (D := F) (by omega) [false] [true] rfl] at x
    have l := le_abs_self (out F [true]-1/4)
    have r := neg_le_abs (out F [true]-3/4)
    linarith
  intro h
  exact ⟨Bool,inferInstance,tracker,by simpa using h,fun t _ => by rw [tracker_mean];norm_num⟩

end Needle

#print axioms Needle.mark_cat
#print axioms Needle.chain_cons
#print axioms Needle.stationary
#print axioms Needle.mark_balance
#print axioms Needle.chain_balance
#print axioms Needle.markov_rule
#print axioms Needle.tracker_walk
#print axioms Needle.tracker_exact
#print axioms Needle.tracker_mean
#print axioms Needle.small_equal
#print axioms Needle.nonempty_device
#print axioms Needle.chain_width
