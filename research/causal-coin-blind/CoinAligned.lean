import CoinRank
import CoinCompare

noncomputable section
namespace Needle

variable {μ : Word → ℝ} {t n : ℕ}

/-- Both past and future have prescribed lengths. -/
def BlockFactors (μ : Word → ℝ) (t n k : ℕ) :=
  ∃ L R : Word → Fin k → ℝ, ∀ x y : Word, x.length = t → y.length = n →
      future μ x y = ∑ i, L x i * R y i

def BlockTwo (μ : Word → ℝ) (t n : ℕ) :=
  BlockFactors μ t n 2 ∧ ∀ k, BlockFactors μ t n k → 2 ≤ k

theorem law_total (q : Balanced μ) (x z : Word) (n : ℕ) :
    nodes n (future μ x) z = future μ x z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [nodes,ih,ih,future,future,future,← add_div,← List.append_assoc,← List.append_assoc,
      q.2.2]

theorem empty_test (q : Balanced μ) (x : Word) : future μ x [] = 1 := by
  rw [future,List.append_nil,div_self (q.2.1 _).ne']

theorem rank_at_cut (q : Balanced μ) (r : RankTwo (future μ)) {x y : Word}
    (u : x.length = t) (v : y.length = t)
    (a : future μ x [true] ≠ future μ y [true]) (n : ℕ) :
    BlockTwo μ t (n+1) := by
  constructor
  · obtain ⟨L,R,b⟩ := r.1
    exact ⟨L,R,fun x y _ _ => b x y⟩
  rintro k ⟨L,R,b⟩
  by_contra! w
  have d (i j : Word) (s : i.length = n+1) (z : j.length = n+1) :
      future μ x i * future μ y j = future μ y i * future μ x j := by
    rw [b x i u s,b y j v z,b y i v s,b x j u z]
    have g : k = 0 ∨ k = 1 := by omega
    rcases g with g|g
    · subst k
      simp
    subst k
    simp only [Fin.sum_univ_one]
    ring
  have h (i : Word) (s : i.length = n+1) : future μ x i = future μ y i := by
    have e := nodes_congr (F := fun j => future μ x i * future μ y j)
      (G := fun j => future μ y i * future μ x j) (n+1) [] (fun j l => d i j s (by simpa using l))
    rwa [node_scale,node_scale,law_total q,law_total q,empty_test q,empty_test q,mul_one,mul_one] at e
  have e := nodes_congr (F := future μ x) (G := future μ y) n [true]
    (fun i l => h i (by simpa [Nat.add_comm] using l))
  rw [law_total q,law_total q] at e
  exact a e

theorem last_constant (b i : Bool) (t : ℕ) :
    lastFrom i (List.replicate (t+1) b) = b := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ,lastFrom,ih]

theorem aligned_blocks (t n : ℕ) :
    BlockTwo mix (t+1) (n+1) ∧ BlockTwo chain (t+1) (n+1) := by
  let x := List.replicate (t+1) false
  let y := List.replicate (t+1) true
  have l : x.length = t+1 := List.length_replicate
  have k : y.length = t+1 := List.length_replicate
  constructor
  · apply rank_at_cut mix_balance aligned_rank.1 l k _ n
    rw [future,future,← true_probability,← true_probability,truth,truth]
    have p := curve_mono (show score x ≤ -1 by simp [x,score,repeated,bit])
    have q := curve_mono (show 1 ≤ score y by simp [y,score,repeated,bit];omega)
    have a : curve (-1) < curve 1 := by norm_num [curve,posterior,odds]
    exact ne_of_lt (p.trans_lt (a.trans_le q))
  apply rank_at_cut chain_balance aligned_rank.2 l k _ n
  rw [future,future,markov_rule,markov_rule,
    mul_div_cancel_left₀ _ (chain_balance.2.1 x).ne',
    mul_div_cancel_left₀ _ (chain_balance.2.1 y).ne']
  norm_num [nextMark,x,y,last_constant,pbit]

end Needle

#print axioms Needle.law_total
#print axioms Needle.empty_test
#print axioms Needle.rank_at_cut
#print axioms Needle.last_constant
#print axioms Needle.aligned_blocks
