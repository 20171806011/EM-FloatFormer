import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset

noncomputable section
namespace Active
open scoped Classical
section Dual
variable {I J : Type} [Fintype I] [Fintype J]


def simplex (J : Type) [Fintype J] : Set (J → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1}

theorem simple_convex (J : Type) [Fintype J] : Convex ℝ (simplex J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,← mul_sum,
      hx.2,hy.2,mul_one,hab]

theorem simple_compact (J : Type) [Fintype J] : IsCompact (simplex J) := by
  have hc : IsClosed (simplex J) := by
    have hsum : Continuous (fun p : J → ℝ => ∑ j, p j) :=
      continuous_finsetSum univ (fun j _ => continuous_apply j)
    exact isClosed_Ici.inter (isClosed_eq hsum continuous_const)
  have sub : simplex J ⊆ Set.Icc (0 : J → ℝ) 1 := by
    intro p hp
    exact ⟨hp.1,fun j => le_trans
      (single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ j)) hp.2.le⟩
  exact isCompact_Icc.of_isClosed_subset hc sub

theorem single_simple (j : J) : Pi.single j 1 ∈ simplex J := by
  constructor
  · intro i
    rw [Pi.single_apply]
    split <;> simp
  · exact Fintype.sum_pi_single' j (1:ℝ)

def mixMap (R : I → J → ℝ) : (J → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun p i := ∑ j, p j * R i j
  map_add' p q := by
    ext i
    simp [add_mul,sum_add_distrib]
  map_smul' c p := by
    ext i
    simp [mul_sum,mul_assoc]

omit [Fintype I] in
theorem mix_continuous (R : I → J → ℝ) : Continuous (mixMap R) := by
  exact continuous_pi fun i => continuous_finsetSum univ
    (fun j _ => (continuous_apply j).mul continuous_const)

theorem coordinates (f : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have eq : x = ∑ i, x i • (Pi.single i (1:ℝ)) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [eq]
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])

omit [Fintype I] in
theorem separator_nonneg {f : (I → ℝ) →L[ℝ] ℝ} {b : I → ℝ} {u : ℝ}
    (h : ∀ x ∈ Set.Iic b, f x < u) (i : I) : 0 ≤ f (Pi.single i 1) := by
  by_contra! hc
  let e : I → ℝ := Pi.single i 1
  have hd : 0 < -f e := neg_pos.mpr hc
  let r := (u - f b) / (-f e)
  have hr : 0 ≤ r := (div_pos (sub_pos.mpr (h b Set.self_mem_Iic)) hd).le
  have he : 0 ≤ e := by
    intro j
    simp [e, Pi.single_apply]
    split <;> simp
  have H := h (b - r • e) (sub_le_self _ (smul_nonneg hr he))
  rw [map_sub,map_smul,smul_eq_mul] at H
  have eq : r * -f e = u - f b := div_mul_cancel₀ _ hd.ne'
  linarith

theorem mixed_iff (R : I → J → ℝ) (b : I → ℝ) :
    (∃ p ∈ simplex J, ∀ i, (∑ j, p j * R i j) ≤ b i) ↔
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
        ∃ j, (∑ i, w i * R i j) ≤ ∑ i, w i * b i := by
  constructor
  · rintro ⟨p,hp,hR⟩ w hw
    by_contra! hc
    have h1 : (∑ i, w i * b i) < ∑ j, p j * (∑ i, w i * R i j) := by
      have hpos : ∃ j ∈ univ, 0 < p j := by
        by_contra! hz
        have H := sum_nonpos (s := univ) (fun j hj => hz j hj)
        rw [hp.2] at H
        linarith
      obtain ⟨j,hj,hpos'⟩ := hpos
      calc
        _ = ∑ j, p j * (∑ i, w i * b i) := by rw [← sum_mul,hp.2,one_mul]
        _ < _ := sum_lt_sum
          (fun k _ => mul_le_mul_of_nonneg_left (hc k).le (hp.1 k))
          ⟨j,hj,mul_lt_mul_of_pos_left (hc j) hpos'⟩
    have h2 : (∑ j, p j * (∑ i, w i * R i j)) ≤ ∑ i, w i * b i := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      calc
        _ = w i * ∑ j, p j * R i j := by
          rw [mul_sum]
          exact sum_congr rfl (fun j _ => by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hR i) (hw i)
    exact h1.not_ge h2
  · intro h
    by_contra no
    have disj : Disjoint (Set.Iic b) (mixMap R '' simplex J) := by
      rw [Set.disjoint_left]
      rintro _ hyp ⟨p,hp,rfl⟩
      exact no ⟨p,hp,hyp⟩
    obtain ⟨f,u,v,hlo,hu,hhi⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic b) isClosed_Iic ((simple_convex J).linear_image (mixMap R))
      ((simple_compact J).image (mix_continuous R)) disj
    obtain ⟨j,hj⟩ := h _ (separator_nonneg hlo)
    have hh := hhi _ ⟨Pi.single j 1,single_simple j,rfl⟩
    have eq : mixMap R (Pi.single j 1) = (fun i => R i j) := by
      ext i
      simp [mixMap,Pi.single_apply]
    rw [eq,coordinates] at hh
    have hl := hlo b Set.self_mem_Iic
    rw [coordinates] at hl
    linarith

end Dual


section Bellman
variable {I S A O Q D : Type}
  [Fintype I] [Fintype S] [Fintype A] [Nonempty A] [Fintype O]
  [Fintype Q] [Fintype D] [Nonempty D]

/-- Time is indexed by the number of measurements remaining.
    The terminal table integrates the query and answer law against each report loss. -/
structure System (I S A O Q D : Type) where
  K : ℕ → I → S → A → O → S → ℝ
  c : I → S → Q → D → ℝ

abbrev Plan (A O Q D : Type) : ℕ → Type :=
  Nat.rec (Q → D) (fun _ X => A × (O → X))

@[instance_reducible] def planFin (A O Q D : Type) [Fintype A] [Fintype O]
    [Fintype Q] [Fintype D] : (n : ℕ) → Fintype (Plan A O Q D n)
  | 0 => inferInstanceAs (Fintype (Q → D))
  | n+1 =>
    let _ip := planFin A O Q D n
    inferInstanceAs (Fintype (A × (O → Plan A O Q D n)))

def lowest {L : Type} [Fintype L] [Nonempty L] (f : L → ℝ) :=
  univ.inf' univ_nonempty f

theorem lowest_spec {L : Type} [Fintype L] [Nonempty L] (f : L → ℝ) :
    (∀ i, lowest f ≤ f i) ∧ ∃ i, f i = lowest f := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨fun j => inf'_le f (mem_univ j),i,hi.symm⟩

variable (M : System I S A O Q D)

def update (n : ℕ) (x : I → S → ℝ) (a : A) (o : O) (i : I) (t : S) :=
  ∑ s, x i s * M.K n i s a o t

def leaf (x : I → S → ℝ) (i : I) (q : Q) (d : D) :=
  ∑ s, x i s * M.c i s q d

def risk : (n : ℕ) → (I → S → ℝ) → Plan A O Q D n → I → ℝ
  | 0, x, f, i => ∑ q, leaf M x i q (f q)
  | n+1, x, t, i => ∑ o, risk n (update M (n+1) x t.1 o) (t.2 o) i

def value (w : I → ℝ) : ℕ → (I → S → ℝ) → ℝ
  | 0, x => ∑ q, lowest (fun d => ∑ i, w i * leaf M x i q d)
  | n+1, x => lowest (fun a => ∑ o, value w n (update M (n+1) x a o))

theorem value_spec (w : I → ℝ) (n : ℕ) (x : I → S → ℝ) :
    (∀ f : Plan A O Q D n, value M w n x ≤ ∑ i, w i * risk M n x f i) ∧
    ∃ f : Plan A O Q D n, value M w n x = ∑ i, w i * risk M n x f i := by
  induction n generalizing x with
  | zero =>
    have h (q : Q) := lowest_spec (fun d => ∑ i, w i * leaf M x i q d)
    constructor
    · intro f
      simp only [value,risk,mul_sum]
      rw [sum_comm (s := (univ : Finset I))]
      exact sum_le_sum (fun q _ => (h q).1 (f q))
    · choose f hf using (fun q => (h q).2)
      refine ⟨f,?_⟩
      simp only [value,risk,mul_sum]
      rw [sum_comm (s := (univ : Finset I))]
      exact sum_congr rfl (fun q _ => (hf q).symm)
  | succ n ih =>
    obtain ⟨hl,a,ha⟩ := lowest_spec
      (fun a => ∑ o, value M w n (update M (n+1) x a o))
    constructor
    · rintro ⟨b,g⟩
      simp only [value,risk,mul_sum]
      rw [sum_comm (s := (univ : Finset I))]
      exact le_trans (hl b) (sum_le_sum (fun o _ => (ih _).1 (g o)))
    · choose f hf using (fun o => (ih (update M (n+1) x a o)).2)
      refine ⟨(a,f),?_⟩
      simp only [value,risk,mul_sum]
      rw [sum_comm (s := (univ : Finset I))]
      exact ha.symm.trans (sum_congr rfl (fun o _ => hf o))

theorem thresholds_iff (n : ℕ) (x : I → S → ℝ) (b : I → ℝ) :
    let _plans := planFin A O Q D n
    (∃ p ∈ simplex (Plan A O Q D n),
      ∀ i, (∑ f, p f * risk M n x f i) ≤ b i) ↔
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → value M w n x ≤ ∑ i, w i * b i := by
  intro _plans
  rw [mixed_iff (fun i f => risk M n x f i)]
  constructor
  · intro h w hw
    obtain ⟨f,hf⟩ := h w hw
    exact le_trans ((value_spec M w n x).1 f) hf
  · intro h w hw
    obtain ⟨f,hf⟩ := (value_spec M w n x).2
    exact ⟨f,hf.ge.trans (h w hw)⟩

theorem shared_exact_iff (n : ℕ) (x : I → S → ℝ) (b : I → ℝ)
    (lb : ∀ (f : Plan A O Q D n) i, b i ≤ risk M n x f i) :
    (∃ f : Plan A O Q D n, ∀ i, risk M n x f i = b i) ↔
      value M (fun _ => 1) n x = ∑ i, b i := by
  obtain ⟨low,f,hf⟩ := value_spec M (fun _ => 1) n x
  simp only [one_mul] at low hf
  constructor
  · rintro ⟨g,hg⟩
    rw [hf]
    refine le_antisymm ?_ (sum_le_sum (fun i _ => lb f i))
    rw [← hf]
    exact le_trans (low g) (sum_congr rfl (fun i _ => hg i)).le
  · intro h
    refine ⟨f,fun i => ?_⟩
    have he : (∑ j, (risk M n x f j - b j)) = 0 := by rw [sum_sub_distrib,← hf,h,sub_self]
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (lb f j))).mp he i (mem_univ i))

end Bellman

end Active

#print axioms Active.simple_convex
#print axioms Active.simple_compact
#print axioms Active.single_simple
#print axioms Active.mix_continuous
#print axioms Active.coordinates
#print axioms Active.separator_nonneg
#print axioms Active.mixed_iff
#print axioms Active.lowest_spec
#print axioms Active.value_spec
#print axioms Active.thresholds_iff
#print axioms Active.shared_exact_iff
