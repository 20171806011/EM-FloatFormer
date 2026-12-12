import DecisionDual
import CellLottery

open Finset
noncomputable section
namespace Active

section Bridge
variable {I S A O Q D Y : Type} [Fintype S] [Fintype O]
  [Fintype Q] [Fintype Y]

/-- Physical rows with hidden states, terminal question and hidden truth. -/
structure Plant (I S A O Q Y : Type) where
  K : ℕ → I → S → A → O → S → ℝ
  L : I → S → Q → Y → ℝ

variable (P : Plant I S A O Q Y)
  (loss : Q → Y → D → ℝ)

def compile : System I S A O Q D where
  K := P.K
  c i s q d := ∑ y, P.L i s q y * loss q y d

def stepX (n : ℕ) (x : I → S → ℝ) (a : A) (o : O) (i : I) (t : S) :=
  ∑ s, x i s * P.K n i s a o t

def joint : (n : ℕ) → (I → S → ℝ) → I → Word A n → Word O n → Q → Y → ℝ
  | 0, x, i, _, _, q, y => ∑ s, x i s * P.L i s q y
  | n+1, x, i, w, u, q, y =>
    joint n (stepX P (n+1) x w.1 u.1) i w.2 u.2 q y

def skeleton : (n : ℕ) → Plan A O Q D n → Tree A O n
  | 0, _ => ()
  | n+1, f => (f.1, fun o => skeleton n (f.2 o))

def answer : (n : ℕ) → Plan A O Q D n → Word O n → Q → D
  | 0, f, _, q => f q
  | n+1, f, u, q => answer n (f.2 u.1) u.2 q

def traces (n : ℕ) (x : I → S → ℝ) (i : I) (w : Word A n)
    (z : Word O n × Q × Y) := joint P n x i w z.1 z.2.1 z.2.2

def price (n : ℕ) (f : Plan A O Q D n) (z : Word O n × Q × Y) :=
  loss z.2.1 z.2.2 (answer n f z.1 z.2.1)

theorem risk_trace (n : ℕ) (x : I → S → ℝ) (i : I) (f : Plan A O Q D n) :
    let _o := wordFin O n
    risk (compile P loss) n x f i =
      ∑ z, traces P n x i (route n (skeleton n f) z.1) z * price loss n f z := by
  induction n generalizing x with
  | zero =>
    intro _o
    simp only [risk,leaf,compile,Fintype.sum_prod_type,traces,price,joint,answer]
    have hu : Fintype.card (Word O 0) = 1 := Fintype.card_unit
    rw [sum_const,card_univ,hu,one_smul]
    apply sum_congr rfl
    intro q _
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => sum_congr rfl (fun s _ => by ring))
  | succ n ih =>
    intro _o
    let _on := wordFin O n
    rw [risk,Fintype.sum_prod_type]
    change _ = ∑ u : O × Word O n, ∑ t : Q × Y,
      traces P (n+1) x i (route (n+1) (skeleton (n+1) f) u) (u,t) *
      price loss (n+1) f (u,t)
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro o _
    have h := ih (stepX P (n+1) x f.1 o) (f.2 o)
    dsimp only at h
    rw [Fintype.sum_prod_type] at h
    exact h


theorem mass_trace (hK : ∀ n i s a, (∑ o, ∑ t, P.K n i s a o t) = 1)
    (hL : ∀ i s, (∑ q, ∑ y, P.L i s q y) = 1)
    (n : ℕ) (x : I → S → ℝ) (i : I) (t : Tree A O n) :
    let _o := wordFin O n
    (∑ z, traces P n x i (route n t z.1) z) = ∑ s, x i s := by
  induction n generalizing x with
  | zero =>
    intro _o
    simp only [Fintype.sum_prod_type,traces,joint]
    have hu : Fintype.card (Word O 0) = 1 := Fintype.card_unit
    rw [sum_const,card_univ,hu,one_smul]
    simp_rw [sum_comm (s := (univ : Finset Y)) (t := (univ : Finset S))]
    rw [sum_comm]
    simp only [← mul_sum,hL,mul_one]
  | succ n ih =>
    intro _o
    let _on := wordFin O n
    rw [Fintype.sum_prod_type]
    change (∑ u : O × Word O n, ∑ z : Q × Y,
      traces P (n+1) x i (route (n+1) t u) (u,z)) = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ o, ∑ s, stepX P (n+1) x t.1 o i s := by
        apply sum_congr rfl
        intro o _
        have h := ih (stepX P (n+1) x t.1 o) (t.2 o)
        dsimp only at h
        rw [Fintype.sum_prod_type] at h
        exact h
      _ = _ := by
        unfold stepX
        conv_lhs =>
          arg 2
          ext o
          rw [sum_comm]
        rw [sum_comm]
        simp only [← mul_sum,hK,mul_one]

omit [Fintype O] [Fintype Q] [Fintype Y] in
theorem traces_nonneg (hK : ∀ n i s a o t, 0 ≤ P.K n i s a o t)
    (hL : ∀ i s q y, 0 ≤ P.L i s q y)
    (n : ℕ) (x : I → S → ℝ) (hx : ∀ i s, 0 ≤ x i s)
    (i : I) (w : Word A n) (z : Word O n × Q × Y) : 0 ≤ traces P n x i w z := by
  induction n generalizing x with
  | zero => exact sum_nonneg (fun s _ => mul_nonneg (hx i s) (hL _ _ _ _))
  | succ n ih =>
    exact ih (stepX P (n+1) x w.1 z.1.1)
      (fun j t => sum_nonneg (fun s _ => mul_nonneg (hx j s) (hK _ _ _ _ _ _)))
      w.2 (z.1.2,z.2)

theorem transfer_kernels [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
    (hK0 : ∀ n i s a o t, 0 ≤ P.K n i s a o t)
    (hL0 : ∀ i s q y, 0 ≤ P.L i s q y)
    (hK : ∀ n i s a, (∑ o, ∑ t, P.K n i s a o t) = 1)
    (hL : ∀ i s, (∑ q, ∑ y, P.L i s q y) = 1)
    (hl : ∀ q y d, 0 ≤ loss q y d ∧ loss q y d ≤ 1)
    (n : ℕ) (x : I → S → ℝ) (hx0 : ∀ i s, 0 ≤ x i s)
    (hx : ∀ i, (∑ s, x i s) = 1)
    (d : Word A n → ℝ) (f : I → Plan A O Q D n) :
    let _o := wordFin O n
    let R := fun i j => risk (compile P loss) n x (f j) i
    let g := min 1 (cap (Fintype.card O) n 1 d)
    (∀ i j w, tv (traces P n x i w) (traces P n x j w) ≤ d w) →
    ∃ p : I → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ i, (∑ j, p j * R i j) - R i i ≤ g * (1 - 1 / (Fintype.card I : ℝ)) := by
  intro _o R g hd
  have h := adaptive_cell n (traces P n x) (fun j => skeleton n (f j)) Prod.fst
    (fun j => price loss n (f j)) (fun _ _ => hl _ _ _)
    (traces_nonneg P hK0 hL0 n x hx0)
    (fun i j => (mass_trace P hK hL n x i _).trans (hx i)) d hd
  unfold R
  simp_rw [risk_trace]
  exact h

end Bridge

end Active

#print axioms Active.risk_trace
#print axioms Active.mass_trace
#print axioms Active.traces_nonneg
#print axioms Active.transfer_kernels
