import CoinMarkov
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Needle

/-- Real linear predictive rank. A scalar real coordinate carries
arbitrary precision. It is not a finite alphabet symbol. -/
def Factors (A : Word → Word → ℝ) (n : ℕ) :=
  ∃ L R : Word → Fin n → ℝ, ∀ x y, A x y = ∑ i, L x i * R y i

def RankTwo (A : Word → Word → ℝ) :=
  Factors A 2 ∧ ∀ n : ℕ, Factors A n → 2 ≤ n

def hankel (μ : Word → ℝ) (x y : Word) := μ (x ++ y)
def future (μ : Word → ℝ) (x y : Word) := μ (x ++ y) / μ x

theorem minor (A : Word → Word → ℝ) (h : Factors A 2) {i j k l : Word}
    (d : A i k * A j l ≠ A i l * A j k) : RankTwo A := by
  refine ⟨h,?_⟩
  rintro n ⟨L,R,f⟩
  by_contra! w
  apply d
  rw [f,f,f,f]
  have g : n = 0 ∨ n = 1 := by omega
  rcases g with g|g
  · subst n
    simp
  subst n
  simp only [Fin.sum_univ_one]
  ring

theorem conditional_rank {μ : Word → ℝ} (p : Balanced μ) (r : RankTwo (hankel μ)) :
    RankTwo (future μ) := by
  constructor
  · obtain ⟨L,R,k⟩ := r.1
    refine ⟨fun x i => L x i/μ x,R,fun x y => ?_⟩
    simp only [future,← show hankel μ x y = μ (x++y) from rfl,k x y,Fin.sum_univ_two,add_div,div_mul_eq_mul_div]
  rintro n ⟨L,R,k⟩
  apply r.2 n
  refine ⟨fun x i => μ x * L x i,R,fun x y => ?_⟩
  simp only [mul_assoc,← Finset.mul_sum,← k x y,hankel,future]
  rw [mul_div_cancel₀ _ (p.2.1 x).ne']

theorem mixture_rank : RankTwo (hankel mix) := by
  apply minor _ _ (i := []) (k := []) (j := [true]) (l := [true])
  · norm_num [hankel,mix,iid,pbit]
  let rowL (x : Word) (i : Fin 2) := if i = 0 then iid false x/2 else iid true x/2
  let colR (y : Word) (i : Fin 2) := if i = 0 then iid false y else iid true y
  refine ⟨rowL,colR,fun x y => ?_⟩
  norm_num [rowL,colR,Fin.sum_univ_two,hankel,mix,iid_cat]
  ring

theorem markov_rank : RankTwo (hankel chain) := by
  apply minor _ _ (i := []) (k := []) (j := [true]) (l := [true])
  · norm_num [hankel,chain,mark,pbit]
  let rowL (x : Word) (i : Fin 2) := if x = [] then (1:ℝ)/2 else
    if lastFrom false x = decide (i ≠ 0) then chain x else 0
  let colR (y : Word) (i : Fin 2) := if i = 0 then mark false y else mark true y
  refine ⟨rowL,colR,fun x y => ?_⟩
  cases x with
  | nil =>
    norm_num [rowL,colR,Fin.sum_univ_two,hankel,chain]
    ring
  | cons b x =>
    simp only [Fin.sum_univ_two,rowL,colR,hankel,List.cons_append,lastFrom,chain_cons,mark_cat]
    cases lastFrom b x <;> norm_num <;> ring

theorem aligned_rank : RankTwo (future mix) ∧ RankTwo (future chain) :=
  ⟨conditional_rank mix_balance mixture_rank,conditional_rank chain_balance markov_rank⟩

end Needle

#print axioms Needle.minor
#print axioms Needle.conditional_rank
#print axioms Needle.mixture_rank
#print axioms Needle.markov_rank
#print axioms Needle.aligned_rank
