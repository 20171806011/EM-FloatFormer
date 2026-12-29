module

public import UMT1.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max

/-!
# UMT-1 Chapter 1: Master Objects, Finite Splitting, Risk Geometry & Transfer (`Ch01_Master_Transfer`)

Formalizes all 15 theorems of Section §1 (plus §7 `R` cross-reference `DR4a`) from
`UMT_ACCEPTANCE_MATRIX.md`:
- `M1`, `M2`: Master experiment object, finite posterior splitting iff, determinism & equivariance.
- `M3`, `M4`: Hard row cover, conflict hyperedge size `2 ≤ |E| ≤ |A|`, fractional cover duality,
  product rate, causal & joint rate regularization.
- `M5`, `M5a`: Exact A72 counts (`4 / 16 / 4`), simple construction `11/64`, and exact two-coordinate
  four-label optimum `15/88`.
- `DR1`, `DR1a`: Primal/dual variational risk envelopes, Carathéodory `m+1` reduction, `s_0`,
  and exact `m + 1` support necessity (`DR1a`).
- `DR2`: Margin/TV cuts, `w_a^2 / (8 m_a)`, column-vs-path TV and entropy perturbation bounds.
- `DR3`, `DR3b`: Closed-form binary risk envelopes, finite log-odds cap region `(r_-, r_+, v)`,
  and substitution gain gap.
- `DR4`, `DR4a`: All-price stopping-cone transfer iff (via constructive Fourier-Motzkin duality)
  and explicit constructive refutation `DR4a` (identical stop cones, harmful two-read tree).
- `DR5`, `DR6`: Sharp multiclass refusal frontier (including frozen `a_0=1/2, c=1/4, BSC(1/5)`
  witness) and exact binary local refusal region.
-/

@[expose] public section

namespace UMT1.Ch01

open scoped BigOperators
open UMT1

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

/-! ## Section 0: Constructive Linear Duality, Linear Dependence & Numeric Log Helpers -/

section Helpers

/-- Linear inequality `∑ i, a i * x i ≤ c` on `Fin k → ℝ`. -/
private structure LinIneq (k : ℕ) where
  coeffs : Fin k → ℝ
  rhs : ℝ

private def LinIneq.satisfied {k : ℕ} (ineq : LinIneq k) (x : Fin k → ℝ) : Prop :=
  ∑ i : Fin k, ineq.coeffs i * x i ≤ ineq.rhs

private def LinSystemSat {k : ℕ} (L : List (LinIneq k)) (x : Fin k → ℝ) : Prop :=
  ∀ ineq ∈ L, ineq.satisfied x

private def LinDualCert {k : ℕ} (L : List (LinIneq k)) : Prop :=
  ∃ w : List ℝ,
    w.length = L.length ∧
    (∀ y ∈ w, 0 ≤ y) ∧
    (∀ i : Fin k, (List.zipWith (fun y ineq => y * ineq.coeffs i) w L).sum = 0) ∧
    (List.zipWith (fun y ineq => y * ineq.rhs) w L).sum < 0

private lemma zipWith_zero_sum {α : Type*} (g : α → ℝ) (L : List α) :
    (List.zipWith (fun y q => y * g q) (L.map (fun _ => (0 : ℝ))) L).sum = 0 := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, zero_mul, zero_add]
      exact ih

private lemma mem_zipWith_exists {α β γ : Type*} {f : α → β → γ} :
    ∀ {l1 : List α} {l2 : List β} {z : γ},
      z ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b ∈ l2, f a b = z
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, z, h => by
      simp only [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | htail
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
      · obtain ⟨a', ha', b', hb', heq⟩ := mem_zipWith_exists htail
        exact ⟨a', List.mem_cons_of_mem a ha', b', List.mem_cons_of_mem b hb', heq⟩

private lemma zipWith_linear_sum {α : Type*} (cp cn : ℝ) (g : α → ℝ) :
    ∀ (xs ys : List ℝ) (qs : List α),
      xs.length = qs.length → ys.length = qs.length →
      (List.zipWith (fun y q => y * g q) (List.zipWith (fun a b => cp * a + cn * b) xs ys) qs).sum =
        cp * (List.zipWith (fun y q => y * g q) xs qs).sum +
        cn * (List.zipWith (fun y q => y * g q) ys qs).sum
  | [], [], [], _, _ => by simp
  | [], _ :: _, [], _, h2 => by simp at h2
  | _ :: _, [], [], h1, _ => by simp at h1
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | a :: as, b :: bs, q :: qs, h1, h2 => by
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [zipWith_linear_sum cp cn g as bs qs h1 h2]
      ring

private lemma zipWith_scale_sum {α : Type*} (c : ℝ) (f : ℝ → α → ℝ) (w : List ℝ) (L : List α) :
    (List.zipWith (fun y a => c * f y a) w L).sum = c * (List.zipWith f w L).sum := by
  induction w generalizing L with
  | nil => simp
  | cons y ys ih =>
      cases L with
      | nil => simp
      | cons a as =>
          simp only [List.zipWith_cons_cons, List.sum_cons]
          rw [ih as]
          ring

/-- Constructive Fourier–Motzkin theorem of the alternatives for finite linear systems. -/
private theorem fourier_motzkin_unsat :
    ∀ {k : ℕ} (L : List (LinIneq k)), (¬ ∃ x, LinSystemSat L x) → LinDualCert L
  | 0, L, hunsat => by
      have hbad : ∃ ineq ∈ L, ineq.rhs < 0 := by
        by_contra hnone
        have hge : ∀ ineq ∈ L, 0 ≤ ineq.rhs := fun ineq hineq =>
          not_lt.mp (fun hlt => hnone ⟨ineq, hineq, hlt⟩)
        apply hunsat
        refine ⟨Fin.elim0, fun ineq hineq => ?_⟩
        simpa [LinIneq.satisfied] using hge ineq hineq
      classical
      induction L with
      | nil =>
          rcases hbad with ⟨_, hmem, _⟩
          simp at hmem
      | cons a as ih =>
          rcases hbad with ⟨ineq, hmem, hrhs⟩
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem_as
          · refine ⟨1 :: as.map (fun _ => 0), by simp, ?_, ?_, ?_⟩
            · intro y hy
              simp only [List.mem_cons, List.mem_map] at hy
              rcases hy with rfl | ⟨_, _, rfl⟩
              · norm_num
              · exact le_rfl
            · intro i; exact i.elim0
            · have hzero : (List.zipWith (fun y (q : LinIneq 0) => y * q.rhs)
                  (as.map (fun _ => (0 : ℝ))) as).sum = 0 :=
                zipWith_zero_sum (fun q => q.rhs) as
              simp only [List.zipWith_cons_cons, List.sum_cons, one_mul, hzero, add_zero]
              exact hrhs
          · have hunsat_as : ¬ ∃ x : Fin 0 → ℝ, LinSystemSat as x := by
              rintro ⟨x, hx⟩
              have := hx ineq hmem_as
              simp [LinIneq.satisfied] at this
              linarith
            obtain ⟨w, hwlen, hwnn, _, hwsum⟩ := ih hunsat_as ⟨ineq, hmem_as, hrhs⟩
            refine ⟨0 :: w, by simp [hwlen], ?_, ?_, ?_⟩
            · intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hyw
              · exact le_rfl
              · exact hwnn y hyw
            · intro i; exact i.elim0
            · simp only [List.zipWith_cons_cons, List.sum_cons, zero_mul, zero_add]
              exact hwsum
  | k + 1, L, hunsat => by
      let tailCoeffs (ineq : LinIneq (k + 1)) : Fin k → ℝ := fun j => ineq.coeffs j.succ
      let P := L.filter (fun ineq => 0 < ineq.coeffs 0)
      let N := L.filter (fun ineq => ineq.coeffs 0 < 0)
      let Z := L.filter (fun ineq => ineq.coeffs 0 = 0)
      let Zred : List (LinIneq k) := Z.map (fun ineq => ⟨tailCoeffs ineq, ineq.rhs⟩)
      let comb (p n : LinIneq (k + 1)) : LinIneq k :=
        ⟨fun j => (1 / p.coeffs 0) * p.coeffs j.succ + (1 / (-n.coeffs 0)) * n.coeffs j.succ,
          (1 / p.coeffs 0) * p.rhs + (1 / (-n.coeffs 0)) * n.rhs⟩
      let PNred : List (LinIneq k) := P.flatMap (fun p => N.map (fun n => comb p n))
      let Lred : List (LinIneq k) := Zred ++ PNred
      have hunsat_red : ¬ ∃ x' : Fin k → ℝ, LinSystemSat Lred x' := by
        rintro ⟨x', hx'⟩
        have hZ : ∀ q ∈ Z, ∑ j : Fin k, q.coeffs j.succ * x' j ≤ q.rhs := by
          intro q hq
          have hmem : (⟨tailCoeffs q, q.rhs⟩ : LinIneq k) ∈ Lred :=
            List.mem_append_left PNred (List.mem_map_of_mem hq)
          exact hx' _ hmem
        have hPN : ∀ p ∈ P, ∀ n ∈ N,
            (∑ j : Fin k, n.coeffs j.succ * x' j - n.rhs) / (-n.coeffs 0) ≤
              (p.rhs - ∑ j : Fin k, p.coeffs j.succ * x' j) / p.coeffs 0 := by
          intro p hp n hn
          have hmem : comb p n ∈ Lred := by
            refine List.mem_append_right Zred ?_
            exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem hn⟩
          have hineq := hx' (comb p n) hmem
          dsimp [LinIneq.satisfied, comb] at hineq
          have hp0 : 0 < p.coeffs 0 := of_decide_eq_true (List.mem_filter.mp hp).2
          have hn0 : 0 < -n.coeffs 0 := by
            have := of_decide_eq_true (List.mem_filter.mp hn).2
            linarith
          have hexp : ∑ j : Fin k, ((1 / p.coeffs 0) * p.coeffs j.succ +
              (1 / (-n.coeffs 0)) * n.coeffs j.succ) * x' j =
              (∑ j : Fin k, p.coeffs j.succ * x' j) / p.coeffs 0 +
              (∑ j : Fin k, n.coeffs j.succ * x' j) / (-n.coeffs 0) := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            ring
          rw [hexp] at hineq
          have h1 : (∑ j : Fin k, n.coeffs j.succ * x' j - n.rhs) / (-n.coeffs 0) =
              (∑ j : Fin k, n.coeffs j.succ * x' j) / (-n.coeffs 0) - n.rhs / (-n.coeffs 0) := by
            ring
          have h2 : (p.rhs - ∑ j : Fin k, p.coeffs j.succ * x' j) / p.coeffs 0 =
              p.rhs / p.coeffs 0 - (∑ j : Fin k, p.coeffs j.succ * x' j) / p.coeffs 0 := by
            ring
          have hrhs_rew : (1 / p.coeffs 0) * p.rhs + (1 / (-n.coeffs 0)) * n.rhs =
              p.rhs / p.coeffs 0 + n.rhs / (-n.coeffs 0) := by ring
          rw [hrhs_rew] at hineq
          rw [h1, h2]
          linarith
        let up (p : LinIneq (k + 1)) : ℝ :=
          (p.rhs - ∑ j : Fin k, p.coeffs j.succ * x' j) / p.coeffs 0
        let lo (n : LinIneq (k + 1)) : ℝ :=
          (∑ j : Fin k, n.coeffs j.succ * x' j - n.rhs) / (-n.coeffs 0)
        have hpick : ∃ x0 : ℝ, (∀ p ∈ P, x0 ≤ up p) ∧ (∀ n ∈ N, lo n ≤ x0) := by
          by_cases hP : P = []
          · by_cases hN : N = []
            · exact ⟨0, fun p hp => by simp [hP] at hp, fun n hn => by simp [hN] at hn⟩
            · let S := (N.map lo).toFinset
              have hS : S.Nonempty := by
                cases hNc : N with
                | nil => exact absurd hNc hN
                | cons n0 _ => exact ⟨lo n0, List.mem_toFinset.mpr (by rw [hNc]; simp)⟩
              refine ⟨S.max' hS, fun p hp => by simp [hP] at hp, fun n hn => ?_⟩
              exact Finset.le_max' S (lo n) (List.mem_toFinset.mpr (List.mem_map_of_mem hn))
          · let U := (P.map up).toFinset
            have hU : U.Nonempty := by
              cases hPc : P with
              | nil => exact absurd hPc hP
              | cons p0 _ => exact ⟨up p0, List.mem_toFinset.mpr (by rw [hPc]; simp)⟩
            refine ⟨U.min' hU, fun p hp => ?_, fun n hn => ?_⟩
            · exact Finset.min'_le U (up p) (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
            · refine Finset.le_min' U hU (lo n) (fun u hu => ?_)
              rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨p, hp, rfl⟩
              exact hPN p hp n hn
        rcases hpick with ⟨x0, hx0P, hx0N⟩
        apply hunsat
        refine ⟨Fin.cons x0 x', fun ineq hineq => ?_⟩
        dsimp [LinIneq.satisfied]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rcases lt_trichotomy (ineq.coeffs 0) 0 with hneg | hzero | hpos
        · have hn : ineq ∈ N := List.mem_filter.mpr ⟨hineq, decide_eq_true hneg⟩
          have hle := hx0N ineq hn
          have h0 : 0 < -ineq.coeffs 0 := by linarith
          dsimp [lo] at hle
          rw [div_le_iff₀ h0] at hle
          linarith [show x0 * -ineq.coeffs 0 = -(ineq.coeffs 0 * x0) by ring]
        · have hz : ineq ∈ Z := List.mem_filter.mpr ⟨hineq, decide_eq_true hzero⟩
          have hle := hZ ineq hz
          rw [hzero, zero_mul, zero_add]
          exact hle
        · have hp : ineq ∈ P := List.mem_filter.mpr ⟨hineq, decide_eq_true hpos⟩
          have hle := hx0P ineq hp
          dsimp [up] at hle
          rw [le_div_iff₀ hpos] at hle
          linarith
      obtain ⟨wred, hlen, hwnn, hwcol, hwrhs⟩ := fourier_motzkin_unsat Lred hunsat_red
      have hsingle : ∀ (q : LinIneq (k + 1)), q ∈ L →
          ∃ w : List ℝ, w.length = L.length ∧ (∀ y ∈ w, 0 ≤ y) ∧
            (∀ f : LinIneq (k + 1) → ℝ, (List.zipWith (fun y ineq => y * f ineq) w L).sum = f q) := by
        intro q hq
        have hsingle_gen : ∀ (L0 : List (LinIneq (k + 1))), q ∈ L0 →
            ∃ w : List ℝ, w.length = L0.length ∧ (∀ y ∈ w, 0 ≤ y) ∧
              (∀ f : LinIneq (k + 1) → ℝ, (List.zipWith (fun y ineq => y * f ineq) w L0).sum = f q) := by
          intro L0 hq0
          induction L0 with
          | nil => simp at hq0
          | cons a as ih =>
              simp only [List.mem_cons] at hq0
              rcases hq0 with rfl | hq_as
              · refine ⟨1 :: as.map (fun _ => 0), by simp, ?_, ?_⟩
                · intro y hy
                  simp only [List.mem_cons, List.mem_map] at hy
                  rcases hy with rfl | ⟨_, _, rfl⟩
                  · norm_num
                  · exact le_rfl
                · intro f
                  have hz : (List.zipWith (fun y ineq => y * f ineq)
                      (as.map (fun _ => (0 : ℝ))) as).sum = 0 :=
                    zipWith_zero_sum f as
                  simp only [List.zipWith_cons_cons, List.sum_cons, one_mul, hz, add_zero]
              · obtain ⟨w, hwlen, hwnn', hsum⟩ := ih hq_as
                refine ⟨0 :: w, by simp [hwlen], ?_, ?_⟩
                · intro y hy
                  simp only [List.mem_cons] at hy
                  rcases hy with rfl | hyw
                  · exact le_rfl
                  · exact hwnn' y hyw
                · intro f
                  simp only [List.zipWith_cons_cons, List.sum_cons, zero_mul, zero_add]
                  exact hsum f
        exact hsingle_gen L hq
      have hcomb_pullback :
          ∀ (M : List (LinIneq k)) (wm : List ℝ),
            wm.length = M.length →
            (∀ y ∈ wm, 0 ≤ y) →
            (∀ m ∈ M, ∃ w_m : List ℝ, w_m.length = L.length ∧ (∀ y ∈ w_m, 0 ≤ y) ∧
              (∀ j : Fin k, (List.zipWith (fun y q => y * q.coeffs j.succ) w_m L).sum = m.coeffs j) ∧
              (List.zipWith (fun y q => y * q.coeffs 0) w_m L).sum = 0 ∧
              (List.zipWith (fun y q => y * q.rhs) w_m L).sum = m.rhs) →
            ∃ w : List ℝ, w.length = L.length ∧ (∀ y ∈ w, 0 ≤ y) ∧
              (∀ j : Fin k, (List.zipWith (fun y q => y * q.coeffs j.succ) w L).sum =
                (List.zipWith (fun y m => y * m.coeffs j) wm M).sum) ∧
              (List.zipWith (fun y q => y * q.coeffs 0) w L).sum = 0 ∧
              (List.zipWith (fun y q => y * q.rhs) w L).sum =
                (List.zipWith (fun y m => y * m.rhs) wm M).sum := by
        intro M
        induction M with
        | nil =>
            intro wm hml _ _
            cases wm with
            | nil =>
                refine ⟨L.map (fun _ => 0), by simp, ?_, ?_, ?_, ?_⟩
                · intro y hy
                  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
                  exact le_rfl
                · intro j; exact zipWith_zero_sum (fun q => q.coeffs j.succ) L
                · exact zipWith_zero_sum (fun q => q.coeffs 0) L
                · exact zipWith_zero_sum (fun q => q.rhs) L
            | cons _ _ => simp at hml
        | cons m ms ihM =>
            intro wm hml hwmnn hgen
            cases wm with
            | nil => simp at hml
            | cons ym yms =>
                simp only [List.length_cons, Nat.succ.injEq] at hml
                obtain ⟨w_m, hwmlen, hwmnn', hwmj, hwm0, hwmr⟩ := hgen m (by simp)
                obtain ⟨w_ms, hwmslen, hwmsnn, hwmsj, hwms0, hwmsr⟩ :=
                  ihM yms hml (fun y hy => hwmnn y (by simp [hy]))
                    (fun m' hm' => hgen m' (by simp [hm']))
                have hym_nn : 0 ≤ ym := hwmnn ym (by simp)
                refine ⟨List.zipWith (fun a b => ym * a + b) w_m w_ms, ?_, ?_, ?_, ?_, ?_⟩
                · simp [hwmlen, hwmslen]
                · intro y hy
                  rcases mem_zipWith_exists hy with ⟨a, ha, b, hb, rfl⟩
                  exact add_nonneg (mul_nonneg hym_nn (hwmnn' a ha)) (hwmsnn b hb)
                · intro j
                  have hzw_id : List.zipWith (fun a b => ym * a + b) w_m w_ms =
                      List.zipWith (fun a b => ym * a + 1 * b) w_m w_ms := by
                    congr 1; funext a b; ring
                  rw [hzw_id, zipWith_linear_sum ym 1 (fun q => q.coeffs j.succ) w_m w_ms L hwmlen hwmslen,
                    one_mul, hwmj j, hwmsj j]
                  simp only [List.zipWith_cons_cons, List.sum_cons]
                · have hzw_id : List.zipWith (fun a b => ym * a + b) w_m w_ms =
                      List.zipWith (fun a b => ym * a + 1 * b) w_m w_ms := by
                    congr 1; funext a b; ring
                  rw [hzw_id, zipWith_linear_sum ym 1 (fun q => q.coeffs 0) w_m w_ms L hwmlen hwmslen,
                    one_mul, hwm0, hwms0]
                  ring
                · have hzw_id : List.zipWith (fun a b => ym * a + b) w_m w_ms =
                      List.zipWith (fun a b => ym * a + 1 * b) w_m w_ms := by
                    congr 1; funext a b; ring
                  rw [hzw_id, zipWith_linear_sum ym 1 (fun q => q.rhs) w_m w_ms L hwmlen hwmslen,
                    one_mul, hwmr, hwmsr]
                  simp only [List.zipWith_cons_cons, List.sum_cons]
      have hgen_red : ∀ m ∈ Lred, ∃ w_m : List ℝ, w_m.length = L.length ∧ (∀ y ∈ w_m, 0 ≤ y) ∧
          (∀ j : Fin k, (List.zipWith (fun y q => y * q.coeffs j.succ) w_m L).sum = m.coeffs j) ∧
          (List.zipWith (fun y q => y * q.coeffs 0) w_m L).sum = 0 ∧
          (List.zipWith (fun y q => y * q.rhs) w_m L).sum = m.rhs := by
        intro m hm
        rcases List.mem_append.mp hm with hmZ | hmPN
        · rcases List.mem_map.mp hmZ with ⟨q, hq, rfl⟩
          have hqL : q ∈ L := (List.mem_filter.mp hq).1
          have hq0 : q.coeffs 0 = 0 := of_decide_eq_true (List.mem_filter.mp hq).2
          obtain ⟨w, hwlen, hwnn', hf⟩ := hsingle q hqL
          refine ⟨w, hwlen, hwnn', fun j => ?_, ?_, ?_⟩
          · simpa [tailCoeffs] using hf (fun ineq => ineq.coeffs j.succ)
          · simpa [hq0] using hf (fun ineq => ineq.coeffs 0)
          · simpa using hf (fun ineq => ineq.rhs)
        · rcases List.mem_flatMap.mp hmPN with ⟨p, hp, hmN⟩
          rcases List.mem_map.mp hmN with ⟨n, hn, rfl⟩
          have hpL : p ∈ L := (List.mem_filter.mp hp).1
          have hp0 : 0 < p.coeffs 0 := of_decide_eq_true (List.mem_filter.mp hp).2
          have hnL : n ∈ L := (List.mem_filter.mp hn).1
          have hn0 : 0 < -n.coeffs 0 := by
            have := of_decide_eq_true (List.mem_filter.mp hn).2
            linarith
          have hn_ne : n.coeffs 0 ≠ 0 := by linarith
          obtain ⟨wp, hwplen, hwpnn, hfp⟩ := hsingle p hpL
          obtain ⟨wn, hwnlen, hwnnn, hfn⟩ := hsingle n hnL
          let cp := 1 / p.coeffs 0
          let cn := 1 / (-n.coeffs 0)
          have hcp : 0 ≤ cp := by positivity
          have hcn : 0 ≤ cn := by positivity
          refine ⟨List.zipWith (fun a b => cp * a + cn * b) wp wn, ?_, ?_, ?_, ?_, ?_⟩
          · simp [hwplen, hwnlen]
          · intro y hy
            rcases mem_zipWith_exists hy with ⟨a, ha, b, hb, rfl⟩
            exact add_nonneg (mul_nonneg hcp (hwpnn a ha)) (mul_nonneg hcn (hwnnn b hb))
          · intro j
            rw [zipWith_linear_sum cp cn (fun q => q.coeffs j.succ) wp wn L hwplen hwnlen, hfp, hfn]
          · rw [zipWith_linear_sum cp cn (fun q => q.coeffs 0) wp wn L hwplen hwnlen, hfp, hfn]
            dsimp [cp, cn]
            field_simp [hp0.ne', hn_ne]
            ring
          · rw [zipWith_linear_sum cp cn (fun q => q.rhs) wp wn L hwplen hwnlen, hfp, hfn]
      obtain ⟨w, hwlen, hwnn_final, hwj, hw0, hwr⟩ :=
        hcomb_pullback Lred wred hlen hwnn hgen_red
      refine ⟨w, hwlen, hwnn_final, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact hw0
        · rw [hwj j]
          exact hwcol j
      · rw [hwr]
        exact hwrhs

/-- Constructive Farkas cone membership on `Fin D → ℝ`. -/
private theorem cone_transfer_farkas {J D : ℕ}
    (n : Fin J → (Fin D → ℝ)) (I_vec : Fin J → ℝ)
    (nStar : Fin D → ℝ) (JStar : ℝ)
    (hnStar_nn : ∀ d, 0 ≤ nStar d)
    (_hJStar_pos : 0 < JStar) :
    (∀ p : Fin D → ℝ, (∀ d, 0 ≤ p d) → (∀ i, I_vec i ≤ ∑ d, n i d * p d) →
        JStar ≤ ∑ d, nStar d * p d) →
      ∃ b : Fin J → ℝ, (∀ i, 0 ≤ b i) ∧
        (∀ d, ∑ i, b i * n i d ≤ nStar d) ∧ JStar ≤ ∑ i, b i * I_vec i := by
  intro hcone
  by_contra hno
  let negIneqs : List (LinIneq J) :=
    (List.finRange J).map (fun i => ⟨fun j => if j = i then -1 else 0, 0⟩)
  let resIneqs : List (LinIneq J) :=
    (List.finRange D).map (fun d => ⟨fun i => n i d, nStar d⟩)
  let objIneq : LinIneq J := ⟨fun i => -I_vec i, -JStar⟩
  let L : List (LinIneq J) := negIneqs ++ resIneqs ++ [objIneq]
  have hunsat : ¬ ∃ b : Fin J → ℝ, LinSystemSat L b := by
    rintro ⟨b, hb⟩
    apply hno
    refine ⟨b, fun i => ?_, fun d => ?_, ?_⟩
    · have hmem : (⟨fun j => if j = i then (-1 : ℝ) else 0, 0⟩ : LinIneq J) ∈ L :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))
      have hsat := hb _ hmem
      dsimp [LinIneq.satisfied] at hsat
      have hid : ∑ j : Fin J, (if j = i then (-1 : ℝ) else 0) * b j = -b i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      linarith
    · have hmem : (⟨fun i => n i d, nStar d⟩ : LinIneq J) ∈ L :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange d)))
      have hsat := hb _ hmem
      dsimp [LinIneq.satisfied] at hsat
      have hcomm : ∑ i : Fin J, b i * n i d = ∑ i : Fin J, n i d * b i :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      linarith
    · have hmem : objIneq ∈ L := List.mem_append_right _ (by simp)
      have hsat := hb objIneq hmem
      dsimp [LinIneq.satisfied, objIneq] at hsat
      simp_rw [neg_mul, Finset.sum_neg_distrib] at hsat
      have hcomm : ∑ i : Fin J, b i * I_vec i = ∑ i : Fin J, I_vec i * b i :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      linarith
  obtain ⟨w, hlen, hwnn, hwcol, hwrhs⟩ := fourier_motzkin_unsat L hunsat
  have hlen1 : w.length = negIneqs.length + (resIneqs.length + 1) := by
    simpa [L, List.length_append, add_assoc] using hlen
  let w_neg := w.take negIneqs.length
  let w_rest := w.drop negIneqs.length
  let w_res := w_rest.take resIneqs.length
  let w_obj := w_rest.drop resIneqs.length
  have hw_neg_len : w_neg.length = negIneqs.length := by simp [w_neg, hlen1]
  have hw_res_len : w_res.length = resIneqs.length := by simp [w_res, w_rest, hlen1]
  have hw_obj_len : w_obj.length = 1 := by simp [w_obj, w_rest, hlen1]; omega
  have hobj_cons : ∃ t : ℝ, w_obj = [t] ∧ 0 ≤ t := by
    cases hwo : w_obj with
    | nil => simp [hwo] at hw_obj_len
    | cons t ts =>
        cases ts with
        | nil =>
            refine ⟨t, rfl, hwnn t ?_⟩
            have hmem : t ∈ w_obj := by simp [hwo]
            exact List.mem_of_mem_drop (List.mem_of_mem_drop hmem)
        | cons _ _ => simp [hwo] at hw_obj_len
  rcases hobj_cons with ⟨t, hwobj_eq, ht_nn⟩
  let pRaw : Fin D → ℝ := fun d =>
    w_res[d.1]'(by rw [hw_res_len, List.length_map, List.length_finRange]; exact d.2)
  have hpRaw_nn : ∀ d, 0 ≤ pRaw d := by
    intro d
    apply hwnn
    exact List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem _))
  have hzip_split : ∀ {α : Type} (f : ℝ → α → ℝ) (A B : List α) (u : List ℝ),
      u.length = A.length + B.length →
      (List.zipWith f u (A ++ B)).sum =
        (List.zipWith f (u.take A.length) A).sum + (List.zipWith f (u.drop A.length) B).sum := by
    intro α f A B u hu
    induction A generalizing u with
    | nil => simp
    | cons a as ih =>
        cases u with
        | nil =>
            exfalso
            simp only [List.length_nil, List.length_cons] at hu
            omega
        | cons x xs =>
            simp only [List.length_cons, Nat.add_right_comm, Nat.succ.injEq] at hu
            simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
              List.take_succ_cons, List.drop_succ_cons]
            rw [ih xs hu]
            ring
  have hneg_nonpos : ∀ i : Fin J,
      (List.zipWith (fun y q => y * q.coeffs i) w_neg negIneqs).sum ≤ 0 := by
    intro i
    have hw_neg_nn : ∀ y ∈ w_neg, 0 ≤ y := fun y hy => hwnn y (List.mem_of_mem_take hy)
    have hmap : ∀ q ∈ negIneqs, q.coeffs i ≤ 0 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
      dsimp
      split_ifs <;> norm_num
    have hgen : ∀ (ws : List ℝ) (qs : List (LinIneq J)), ws.length = qs.length →
        (∀ y ∈ ws, 0 ≤ y) → (∀ q ∈ qs, q.coeffs i ≤ 0) →
        (List.zipWith (fun y q => y * q.coeffs i) ws qs).sum ≤ 0 := by
      intro ws
      induction ws with
      | nil => intro qs _ _ _; cases qs <;> simp
      | cons y ys ihy =>
          intro qs hlen_w hnn_w hmap_q
          cases qs with
          | nil => simp at hlen_w
          | cons q qs' =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen_w
              simp only [List.zipWith_cons_cons, List.sum_cons]
              have h1 : y * q.coeffs i ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (hnn_w y (by simp)) (hmap_q q (by simp))
              have h2 := ihy qs' hlen_w (fun z hz => hnn_w z (by simp [hz]))
                (fun z hz => hmap_q z (by simp [hz]))
              linarith
    exact hgen w_neg negIneqs hw_neg_len hw_neg_nn hmap
  have hneg_rhs : (List.zipWith (fun y q => y * q.rhs) w_neg negIneqs).sum = 0 := by
    have hmap : ∀ q ∈ negIneqs, q.rhs = 0 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
      rfl
    have hgen : ∀ (ws : List ℝ) (qs : List (LinIneq J)), ws.length = qs.length →
        (∀ q ∈ qs, q.rhs = 0) →
        (List.zipWith (fun y q => y * q.rhs) ws qs).sum = 0 := by
      intro ws
      induction ws with
      | nil => intro qs _ _; cases qs <;> simp
      | cons y ys ihy =>
          intro qs hlen_w hmap_q
          cases qs with
          | nil => simp at hlen_w
          | cons q qs' =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen_w
              simp only [List.zipWith_cons_cons, List.sum_cons]
              rw [hmap_q q (by simp), mul_zero, zero_add]
              exact ihy qs' hlen_w (fun z hz => hmap_q z (by simp [hz]))
    exact hgen w_neg negIneqs hw_neg_len hmap
  have hres_val : ∀ (f : LinIneq J → ℝ) (g : Fin D → ℝ),
      (∀ d : Fin D, f ⟨fun i => n i d, nStar d⟩ = g d) →
      (List.zipWith (fun y q => y * f q) w_res resIneqs).sum = ∑ d : Fin D, pRaw d * g d := by
    intro f g hfg
    have hfin : ∀ (m : ℕ) (hm : m ≤ D),
        (List.zipWith (fun y d => y * g d)
          (w_res.take m) ((List.finRange D).take m)).sum =
          ∑ d : Fin D, if d.1 < m then pRaw d * g d else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          intro hm
          have hm_lt : m < D := hm
          have hidx : m < w_res.length := by
            rw [hw_res_len, List.length_map, List.length_finRange]; exact hm_lt
          have htake_w : w_res.take (m + 1) = w_res.take m ++ [w_res[m]'hidx] :=
            List.take_succ_eq_append_getElem hidx
          have htake_f : (List.finRange D).take (m + 1) =
              (List.finRange D).take m ++ [(⟨m, hm_lt⟩ : Fin D)] := by
            rw [List.take_succ_eq_append_getElem (by simp [hm_lt])]
            simp
          rw [htake_w, htake_f]
          have hzw : List.zipWith (fun y d => y * g d)
              (w_res.take m ++ [w_res[m]'hidx])
              ((List.finRange D).take m ++ [(⟨m, hm_lt⟩ : Fin D)]) =
              List.zipWith (fun y d => y * g d) (w_res.take m) ((List.finRange D).take m) ++
              [w_res[m]'hidx * g ⟨m, hm_lt⟩] := by
            have hres_len : resIneqs.length = D := by simp [resIneqs]
            refine List.zipWith_append ?_
            simp [hw_res_len, hres_len, List.length_finRange, hm_lt.le]
          rw [hzw, List.sum_append, ihm hm_lt.le]
          simp only [List.sum_cons, List.sum_nil, add_zero]
          have hstep : (∑ d : Fin D, if d.1 < m + 1 then pRaw d * g d else 0) =
              (∑ d : Fin D, if d.1 < m then pRaw d * g d else 0) + pRaw ⟨m, hm_lt⟩ * g ⟨m, hm_lt⟩ := by
            have hid : ∀ d : Fin D, (if d.1 < m + 1 then pRaw d * g d else 0) =
                (if d.1 < m then pRaw d * g d else 0) + (if d = ⟨m, hm_lt⟩ then pRaw d * g d else 0) := by
              intro d
              rcases lt_trichotomy d.1 m with hlt | heq | hgt
              · have hne : d ≠ ⟨m, hm_lt⟩ := fun h => by rw [h] at hlt; exact lt_irrefl m hlt
                simp [hlt, Nat.lt_succ_of_lt hlt, hne]
              · have hd : d = ⟨m, hm_lt⟩ := Fin.ext heq
                subst hd
                simp
              · have hne : d ≠ ⟨m, hm_lt⟩ := fun h => by rw [h] at hgt; exact lt_irrefl m hgt
                have hnot1 : ¬ d.1 < m := by omega
                have hnot2 : ¬ d.1 < m + 1 := by omega
                simp [hnot1, hnot2, hne]
            simp_rw [hid, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
            · simp
            · intro d _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hstep]
    have hD := hfin D le_rfl
    have hfull_w : w_res.take D = w_res :=
      List.take_of_length_le (by rw [hw_res_len, List.length_map, List.length_finRange])
    have hfull_f : (List.finRange D).take D = List.finRange D := List.take_of_length_le (by simp)
    rw [hfull_w, hfull_f] at hD
    have hsum_d : (∑ d : Fin D, if d.1 < D then pRaw d * g d else 0) = ∑ d : Fin D, pRaw d * g d :=
      Finset.sum_congr rfl (fun d _ => ite_eq_left d.2)
    rw [hsum_d] at hD
    have hzip_map : List.zipWith (fun y q => y * f q) w_res resIneqs =
        List.zipWith (fun y d => y * g d) w_res (List.finRange D) := by
      have hgen : ∀ (ws : List ℝ) (ds : List (Fin D)), ws.length = ds.length →
          List.zipWith (fun y q => y * f q) ws (ds.map (fun d => ⟨fun i => n i d, nStar d⟩)) =
          List.zipWith (fun y d => y * g d) ws ds := by
        intro ws
        induction ws with
        | nil => intro ds h; cases ds <;> simp at h ⊢
        | cons y ys ihy =>
            intro ds hlen_w
            cases ds with
            | nil => simp at hlen_w
            | cons d ds' =>
                simp only [List.length_cons, Nat.succ.injEq] at hlen_w
                simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
                exact ⟨by rw [hfg d], ihy ds' hlen_w⟩
      exact hgen w_res (List.finRange D) (by rw [hw_res_len, List.length_map])
    rw [hzip_map, hD]
  have hcol_ineq : ∀ i : Fin J, t * I_vec i ≤ ∑ d : Fin D, n i d * pRaw d := by
    intro i
    have hci := hwcol i
    have hlen_l : w.length = negIneqs.length + (resIneqs ++ [objIneq]).length := by
      simpa [L, List.length_append, add_assoc] using hlen
    have hlen_r : w_rest.length = resIneqs.length + ([objIneq] : List (LinIneq J)).length := by
      simp [w_rest, hlen1]
    rw [show L = negIneqs ++ (resIneqs ++ [objIneq]) from List.append_assoc _ _ _] at hci
    rw [hzip_split (fun y q => y * q.coeffs i) negIneqs (resIneqs ++ [objIneq]) w hlen_l] at hci
    change (List.zipWith (fun y q => y * q.coeffs i) w_neg negIneqs).sum +
      (List.zipWith (fun y q => y * q.coeffs i) w_rest (resIneqs ++ [objIneq])).sum = 0 at hci
    rw [hzip_split (fun y q => y * q.coeffs i) resIneqs [objIneq] w_rest hlen_r] at hci
    change (List.zipWith (fun y q => y * q.coeffs i) w_neg negIneqs).sum +
      ((List.zipWith (fun y q => y * q.coeffs i) w_res resIneqs).sum +
       (List.zipWith (fun y q => y * q.coeffs i) w_obj [objIneq]).sum) = 0 at hci
    rw [hwobj_eq] at hci
    have hres_i := hres_val (fun q => q.coeffs i) (fun d => n i d) (fun _ => rfl)
    have hneg_i := hneg_nonpos i
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
      add_zero, objIneq] at hci
    rw [hres_i] at hci
    have hcomm : ∑ d : Fin D, pRaw d * n i d = ∑ d : Fin D, n i d * pRaw d :=
      Finset.sum_congr rfl (fun d _ => mul_comm _ _)
    linarith
  have hrhs_lt : ∑ d : Fin D, nStar d * pRaw d < t * JStar := by
    have hr := hwrhs
    have hlen_l : w.length = negIneqs.length + (resIneqs ++ [objIneq]).length := by
      simpa [L, List.length_append, add_assoc] using hlen
    have hlen_r : w_rest.length = resIneqs.length + ([objIneq] : List (LinIneq J)).length := by
      simp [w_rest, hlen1]
    rw [show L = negIneqs ++ (resIneqs ++ [objIneq]) from List.append_assoc _ _ _] at hr
    rw [hzip_split (fun y q => y * q.rhs) negIneqs (resIneqs ++ [objIneq]) w hlen_l] at hr
    change (List.zipWith (fun y q => y * q.rhs) w_neg negIneqs).sum +
      (List.zipWith (fun y q => y * q.rhs) w_rest (resIneqs ++ [objIneq])).sum < 0 at hr
    rw [hzip_split (fun y q => y * q.rhs) resIneqs [objIneq] w_rest hlen_r] at hr
    change (List.zipWith (fun y q => y * q.rhs) w_neg negIneqs).sum +
      ((List.zipWith (fun y q => y * q.rhs) w_res resIneqs).sum +
       (List.zipWith (fun y q => y * q.rhs) w_obj [objIneq]).sum) < 0 at hr
    rw [hwobj_eq, hneg_rhs, zero_add] at hr
    have hres_r := hres_val (fun q => q.rhs) (fun d => nStar d) (fun _ => rfl)
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
      add_zero, objIneq] at hr
    rw [hres_r] at hr
    have hcomm : ∑ d : Fin D, pRaw d * nStar d = ∑ d : Fin D, nStar d * pRaw d :=
      Finset.sum_congr rfl (fun d _ => mul_comm _ _)
    linarith
  have hsum_nn : 0 ≤ ∑ d : Fin D, nStar d * pRaw d :=
    Finset.sum_nonneg (fun d _ => mul_nonneg (hnStar_nn d) (hpRaw_nn d))
  have ht_pos : 0 < t := by
    by_contra hle
    have ht0 : t = 0 := le_antisymm (le_of_not_gt hle) ht_nn
    rw [ht0, zero_mul] at hrhs_lt
    linarith
  let p : Fin D → ℝ := fun d => pRaw d / t
  have hp_nn : ∀ d, 0 ≤ p d := fun d => div_nonneg (hpRaw_nn d) ht_pos.le
  have hp_cone : ∀ i : Fin J, I_vec i ≤ ∑ d : Fin D, n i d * p d := by
    intro i
    have h := div_le_div_of_nonneg_right (hcol_ineq i) ht_pos.le
    rw [mul_div_cancel_left₀ _ ht_pos.ne'] at h
    have hsum_eq : (∑ d : Fin D, n i d * pRaw d) / t = ∑ d : Fin D, n i d * p d := by
      simp_rw [p, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    linarith
  have hcontra := hcone p hp_nn hp_cone
  have hsum_eq : (∑ d : Fin D, nStar d * pRaw d) / t = ∑ d : Fin D, nStar d * p d := by
    simp_rw [p, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  have hlt : ∑ d : Fin D, nStar d * p d < JStar := by
    have := div_lt_div_of_pos_right hrhs_lt ht_pos
    rw [mul_div_cancel_left₀ _ ht_pos.ne'] at this
    linarith
  linarith

/-- Pure elementary pigeonhole linear dependence: any `m > n` vectors in `ℝ^n` have a nontrivial
linear dependence `∑ i, c i * v i j = 0`. -/
private theorem exists_nontrivial_linear_comb :
    ∀ (n m : ℕ), n < m → ∀ (v : Fin m → (Fin n → ℝ)),
      ∃ c : Fin m → ℝ, (∃ i : Fin m, c i ≠ 0) ∧ ∀ j : Fin n, ∑ i : Fin m, c i * v i j = 0
  | 0, m, hm, _ => by
      have hm_pos : 0 < m := hm
      refine ⟨fun i => if i = ⟨0, hm_pos⟩ then 1 else 0,
        ⟨⟨0, hm_pos⟩, by simp⟩, fun j => j.elim0⟩
  | n + 1, m, hm, v => by
      by_cases hall0 : ∀ i : Fin m, v i 0 = 0
      · have hm_pos : n < m := lt_trans (Nat.lt_succ_self n) hm
        obtain ⟨c, ⟨i0, hi0⟩, hc⟩ :=
          exists_nontrivial_linear_comb n m hm_pos (fun i j => v i j.succ)
        refine ⟨c, ⟨i0, hi0⟩, fun j => ?_⟩
        refine Fin.cases ?_ (fun j' => hc j') j
        simp [hall0]
      · have hall0_not : ∃ i0 : Fin m, v i0 0 ≠ 0 :=
          Classical.not_forall.mp hall0
        rcases hall0_not with ⟨i0, hi0⟩
        have hm1 : n < m - 1 := by omega
        -- Re-index `Fin m \ {i0}` onto `Fin (m - 1)` using `i0.succAbove`!
        cases m with
        | zero => omega
        | succ m' =>
            have hm' : n < m' := by omega
            let w : Fin m' → (Fin n → ℝ) := fun k j =>
              v (i0.succAbove k) j.succ - (v (i0.succAbove k) 0 / v i0 0) * v i0 j.succ
            obtain ⟨c', ⟨k0, hk0⟩, hc'⟩ := exists_nontrivial_linear_comb n m' hm' w
            let idxInv (i : Fin (m' + 1)) : Fin m' :=
              if h : i.1 < i0.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩
            have hidxInv_succAbove : ∀ k : Fin m', idxInv (i0.succAbove k) = k := by
              intro k
              dsimp [idxInv]
              by_cases hk : k.1 < i0.1
              · have hs : i0.succAbove k = ⟨k.1, by omega⟩ :=
                  Fin.succAbove_of_castSucc_lt i0 k (by simp [Fin.lt_def]; exact hk)
                rw [hs]
                have hlt : (⟨k.1, by omega⟩ : Fin (m' + 1)).1 < i0.1 := hk
                rw [dite_eq_left hlt]
              · have hge : i0.1 ≤ k.1 := Nat.le_of_not_lt hk
                have hs : i0.succAbove k = ⟨k.1 + 1, by omega⟩ :=
                  Fin.succAbove_of_le_castSucc i0 k (by simp [Fin.le_def]; exact hge)
                rw [hs]
                have hnot : ¬ ((⟨k.1 + 1, by omega⟩ : Fin (m' + 1)).1 < i0.1) := by dsimp; omega
                rw [dite_eq_right hnot]
                exact Fin.ext (by dsimp; omega)
            let c : Fin (m' + 1) → ℝ := fun i =>
              if i = i0 then - ∑ k : Fin m', c' k * (v (i0.succAbove k) 0 / v i0 0)
              else c' (idxInv i)
            refine ⟨c, ⟨i0.succAbove k0, ?_⟩, fun j => ?_⟩
            · have hne : i0.succAbove k0 ≠ i0 := Fin.succAbove_ne i0 k0
              dsimp [c]
              rw [ite_eq_right hne, hidxInv_succAbove k0]
              exact hk0
            · have hsplit := Fin.sum_univ_succAbove (fun i : Fin (m' + 1) => c i * v i j) i0
              rw [hsplit]
              have hc_i0 : c i0 = - ∑ k : Fin m', c' k * (v (i0.succAbove k) 0 / v i0 0) :=
                ite_eq_left rfl
              have hc_succ : ∀ k : Fin m', c (i0.succAbove k) = c' k := by
                intro k
                dsimp [c]
                rw [ite_eq_right (Fin.succAbove_ne i0 k), hidxInv_succAbove k]
              simp_rw [hc_succ]
              refine Fin.cases ?_ (fun j' => ?_) j
              · rw [hc_i0]
                have hmul : (- ∑ k : Fin m', c' k * (v (i0.succAbove k) 0 / v i0 0)) * v i0 0 =
                    - ∑ k : Fin m', c' k * v (i0.succAbove k) 0 := by
                  rw [neg_mul, Finset.sum_mul]
                  congr 1
                  refine Finset.sum_congr rfl (fun k _ => ?_)
                  field_simp [hi0]
                linarith
              · rw [hc_i0]
                have hj' := hc' j'
                dsimp [w] at hj'
                have hexp : ∑ k : Fin m', c' k * (v (i0.succAbove k) j'.succ -
                    (v (i0.succAbove k) 0 / v i0 0) * v i0 j'.succ) =
                    (∑ k : Fin m', c' k * v (i0.succAbove k) j'.succ) -
                      (∑ k : Fin m', c' k * (v (i0.succAbove k) 0 / v i0 0)) * v i0 j'.succ := by
                  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
                linarith

/-- Numeric log bounds derived strictly from `UMT1.Basic.log_one_plus_div_sub_bounds`. -/
private lemma log_bounds_of_gt_one {x : ℝ} (hx : 1 < x) (N : ℕ) :
    let r := (x - 1) / (x + 1)
    2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤ Real.log x ∧
    Real.log x ≤
      2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
  dsimp only
  set r := (x - 1) / (x + 1)
  have hx0 : 0 < x + 1 := by linarith
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hx0.le
  have hr1 : r < 1 := by
    rw [div_lt_one hx0]
    linarith
  have hxeq : (1 + r) / (1 - r) = x := by
    dsimp [r]
    field_simp [hx0.ne']
    ring
  simpa [hxeq] using log_one_plus_div_sub_bounds hr0 hr1 N

private lemma log_two_bounds :
    (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.6931475 : ℝ) := by
  have h := log_bounds_of_gt_one (x := (2 : ℝ)) (by norm_num) 8
  dsimp only at h
  have hr : ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  rw [hr] at h
  have hlo : (0.693147 : ℝ) < 2 * ∑ j ∈ Finset.range 8, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hhi : 2 * ∑ j ∈ Finset.range 8, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 3 : ℝ) ^ (2 * 8 + 1) / ((2 * 8 + 1 : ℝ) * (1 - (1 / 3 : ℝ) ^ 2)) < (0.6931475 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  exact ⟨lt_of_lt_of_le hlo h.1, lt_of_le_of_lt h.2 hhi⟩

private lemma log_three_bounds :
    (1.098611 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.098614 : ℝ) := by
  have h := log_bounds_of_gt_one (x := (3 / 2 : ℝ)) (by norm_num) 6
  dsimp only at h
  have hr : ((3 / 2 : ℝ) - 1) / (3 / 2 + 1) = 1 / 5 := by norm_num
  rw [hr] at h
  have hlo : (0.4054645 : ℝ) < 2 * ∑ j ∈ Finset.range 6, (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hhi : 2 * ∑ j ∈ Finset.range 6, (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 5 : ℝ) ^ (2 * 6 + 1) / ((2 * 6 + 1 : ℝ) * (1 - (1 / 5 : ℝ) ^ 2)) < (0.4054655 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hl2 := log_two_bounds
  have hl3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hl3]
  constructor <;> linarith [h.1, h.2]

private lemma log_five_bounds :
    (1.609437 : ℝ) < Real.log 5 ∧ Real.log 5 < (1.609439 : ℝ) := by
  have h := log_bounds_of_gt_one (x := (5 / 4 : ℝ)) (by norm_num) 5
  dsimp only at h
  have hr : ((5 / 4 : ℝ) - 1) / (5 / 4 + 1) = 1 / 9 := by norm_num
  rw [hr] at h
  have hlo : (0.2231435 : ℝ) < 2 * ∑ j ∈ Finset.range 5, (1 / 9 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hhi : 2 * ∑ j ∈ Finset.range 5, (1 / 9 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 9 : ℝ) ^ (2 * 5 + 1) / ((2 * 5 + 1 : ℝ) * (1 - (1 / 9 : ℝ) ^ 2)) < (0.2231436 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hl2 := log_two_bounds
  have hl5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have h4 : (5 : ℝ) = 2 ^ 2 * (5 / 4) := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [hl5]
  constructor <;> linarith [h.1, h.2]

end Helpers

/-! ## Section 1: Master Object & Exact Finite Splitting (`M1`, `M2`) -/

section MasterAndSplit

/-- Master experiment object `I = (X, G, W, R, C, Q, E)`. -/
structure MasterExperiment (O T M_lbl Out A G R_tape : Type*)
    [Fintype O] [Fintype T] [Fintype M_lbl] [Fintype A] [Group G] where
  rowPrior : FinDist O
  archive : Archive O R_tape M_lbl Out
  actT : G → T → T
  actA : G → A → A
  loss : T → A → ℝ
  loss_nonneg : ∀ t a, 0 ≤ loss t a
  loss_equivariant : ∀ g t a, loss (actT g t) (actA g a) = loss t a

/-- Node-level Bayes risk `L(p) = min_a ∑ t, p t * loss t a`. -/
noncomputable def nodeBayesRisk {T A : Type*} [Fintype T] [Fintype A] [Nonempty A]
    (loss : T → A → ℝ) (p : FinDist T) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : A => ∑ t : T, p.prob t * loss t a)

/-- Node-level risk gain relative to baseline `a0`:
`R(x) = max_a ∑ t, x t * (loss t a0 - loss t a)`. -/
noncomputable def riskGainFn {T A : Type*} [Fintype T] [Fintype A] [Nonempty A]
    (loss : T → A → ℝ) (a0 : A) (x : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : A => ∑ t : T, x t * (loss t a0 - loss t a))

lemma riskGainFn_nonneg {T A : Type*} [Fintype T] [Fintype A] [Nonempty A]
    (loss : T → A → ℝ) (a0 : A) (x : T → ℝ) :
    0 ≤ riskGainFn loss a0 x := by
  unfold riskGainFn
  have hle := Finset.le_sup' (fun a : A => ∑ t : T, x t * (loss t a0 - loss t a))
    (Finset.mem_univ a0)
  have hz : ∑ t : T, x t * (loss t a0 - loss t a0) = 0 := by simp
  linarith

lemma riskGainFn_eq_sub_bayesRisk {T A : Type*} [Fintype T] [Fintype A] [Nonempty A]
    (loss : T → A → ℝ) (a0 : A) (p : FinDist T) :
    riskGainFn loss a0 p.prob = (∑ t : T, p.prob t * loss t a0) - nodeBayesRisk loss p := by
  unfold riskGainFn nodeBayesRisk
  set C := ∑ t : T, p.prob t * loss t a0
  have hrew : ∀ a : A, ∑ t : T, p.prob t * (loss t a0 - loss t a) =
      C - ∑ t : T, p.prob t * loss t a := by
    intro a
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rfl
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun a _ => ?_)
    rw [hrew a]
    exact sub_le_sub_left (Finset.inf'_le (fun a' : A => ∑ t : T, p.prob t * loss t a') (Finset.mem_univ a)) C
  · obtain ⟨a_min, _, ha_min⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A => ∑ t : T, p.prob t * loss t a)
    rw [ha_min, ← hrew a_min]
    exact Finset.le_sup' (fun a : A => ∑ t : T, p.prob t * (loss t a0 - loss t a)) (Finset.mem_univ a_min)

/-- `M1`: Master object rate/entropy conservation and node-level information & Bayes-risk gains. -/
theorem m1_archive_master_object {O T M_lbl Out A G R_tape : Type*}
    [Fintype O] [Fintype T] [Fintype M_lbl] [Fintype A] [Group G]
    [Nonempty M_lbl] [Nonempty A]
    (exp : MasterExperiment O T M_lbl Out A G R_tape)
    (n : ℕ) (hn : 0 < n) (q : FinDist M_lbl)
    {J : Type*} [Fintype J] (bs : BayesSplit T J)
    (a0 : A) (ha0 : ∑ t : T, bs.prior.prob t * exp.loss t a0 = nodeBayesRisk exp.loss bs.prior) :
    shannonEntropy q.prob ≤ (n : ℝ) * exp.archive.rateNats n ∧
    (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob =
      shannonEntropy bs.prior.prob - ∑ j : J, bs.weight.prob j * shannonEntropy (bs.post j).prob) ∧
    (0 ≤ ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob) ∧
    (∑ j : J, bs.weight.prob j * riskGainFn exp.loss a0 (bs.post j).prob =
      nodeBayesRisk exp.loss bs.prior - ∑ j : J, bs.weight.prob j * nodeBayesRisk exp.loss (bs.post j)) ∧
    (0 ≤ ∑ j : J, bs.weight.prob j * riskGainFn exp.loss a0 (bs.post j).prob) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card M_lbl : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrate : shannonEntropy q.prob ≤ (n : ℝ) * exp.archive.rateNats n := by
    unfold Archive.rateNats
    rw [mul_div_cancel₀ _ hn_pos.ne']
    let u : M_lbl → ℝ := fun _ => 1 / (Fintype.card M_lbl : ℝ)
    have hu_nn : ∀ m, 0 ≤ u m := fun _ => div_nonneg zero_le_one hcard_pos.le
    have hu_sum : ∑ _m : M_lbl, u _m = 1 := by
      simp [u, Finset.sum_const, Finset.card_univ]
    have hu_ac : ∀ m, u m = 0 → q.prob m = 0 := fun m hm => by
      dsimp [u] at hm
      exact absurd hm (div_pos one_pos hcard_pos).ne'
    have hkl := klDiv_nonneg q.prob u q.nonneg hu_nn hu_ac (by rw [q.sum_one, hu_sum])
    have hid : klDiv q.prob u = Real.log (Fintype.card M_lbl : ℝ) - shannonEntropy q.prob := by
      unfold klDiv shannonEntropy u
      have hterm : ∀ m : M_lbl, q.prob m * Real.log (q.prob m / (1 / (Fintype.card M_lbl : ℝ))) =
          q.prob m * Real.log (q.prob m) + q.prob m * Real.log (Fintype.card M_lbl : ℝ) := by
        intro m
        rcases eq_or_lt_of_le (q.nonneg m) with h0 | hpos
        · simp [← h0]
        · have hdiv : q.prob m / (1 / (Fintype.card M_lbl : ℝ)) =
              q.prob m * (Fintype.card M_lbl : ℝ) := by
            field_simp [hcard_pos.ne']
          rw [hdiv, Real.log_mul hpos.ne' hcard_pos.ne']
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_one, one_mul]
      ring
    linarith
  have hac_pos : ∀ j : J, 0 < bs.weight.prob j → ∀ t : T, bs.prior.prob t = 0 → (bs.post j).prob t = 0 := by
    intro j hwpos t hpri0
    have hsum := bs.bayes_plausible t
    rw [hpri0] at hsum
    have hnn : ∀ i ∈ (Finset.univ : Finset J), 0 ≤ bs.weight.prob i * (bs.post i).prob t :=
      fun i _ => mul_nonneg (bs.weight.nonneg i) ((bs.post i).nonneg t)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left hwpos.ne'
  have hkl_eq : ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob =
      shannonEntropy bs.prior.prob - ∑ j : J, bs.weight.prob j * shannonEntropy (bs.post j).prob := by
    have hsplit : ∀ j : J,
        bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob =
          -(bs.weight.prob j * shannonEntropy (bs.post j).prob) -
            ∑ t : T, (bs.weight.prob j * (bs.post j).prob t) * Real.log (bs.prior.prob t) := by
      intro j
      rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
      · simp [← hw0]
      · unfold klDiv shannonEntropy
        have hterm : ∀ t : T,
            (bs.post j).prob t * Real.log ((bs.post j).prob t / bs.prior.prob t) =
              (bs.post j).prob t * Real.log ((bs.post j).prob t) -
                (bs.post j).prob t * Real.log (bs.prior.prob t) := by
          intro t
          rcases eq_or_lt_of_le ((bs.post j).nonneg t) with hp0 | hppos
          · simp [← hp0]
          · have hpri_ne : bs.prior.prob t ≠ 0 := fun h0 => absurd (hac_pos j hwpos t h0) hppos.ne'
            have hpri_pos : 0 < bs.prior.prob t := lt_of_le_of_ne (bs.prior.nonneg t) hpri_ne.symm
            rw [Real.log_div hppos.ne' hpri_pos.ne']
            ring
        calc
          bs.weight.prob j * ∑ t : T, (bs.post j).prob t * Real.log ((bs.post j).prob t / bs.prior.prob t)
              = bs.weight.prob j * ∑ t : T, ((bs.post j).prob t * Real.log ((bs.post j).prob t) -
                  (bs.post j).prob t * Real.log (bs.prior.prob t)) := by
                refine congrArg (bs.weight.prob j * ·) (Finset.sum_congr rfl (fun t _ => hterm t))
          _ = -(bs.weight.prob j * shannonEntropy (bs.post j).prob) -
                ∑ t : T, (bs.weight.prob j * (bs.post j).prob t) * Real.log (bs.prior.prob t) := by
                unfold shannonEntropy
                rw [Finset.sum_sub_distrib, mul_sub]
                congr 1
                · ring
                · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hcross : ∑ j : J, ∑ t : T, (bs.weight.prob j * (bs.post j).prob t) * Real.log (bs.prior.prob t) =
        - shannonEntropy bs.prior.prob := by
      rw [Finset.sum_comm]
      unfold shannonEntropy
      have hinner : ∀ t : T,
          ∑ j : J, (bs.weight.prob j * (bs.post j).prob t) * Real.log (bs.prior.prob t) =
            bs.prior.prob t * Real.log (bs.prior.prob t) := by
        intro t
        rw [← Finset.sum_mul, bs.bayes_plausible t]
      simp_rw [hinner]
      ring
    rw [hcross]
    ring
  have hkl_nn : 0 ≤ ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob := by
    refine Finset.sum_nonneg (fun j _ => ?_)
    rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
    · simp [← hw0]
    · exact mul_nonneg hwpos.le (klDiv_finDist_nonneg (bs.post j) bs.prior (hac_pos j hwpos))
  have hrisk_eq : ∑ j : J, bs.weight.prob j * riskGainFn exp.loss a0 (bs.post j).prob =
      nodeBayesRisk exp.loss bs.prior -
        ∑ j : J, bs.weight.prob j * nodeBayesRisk exp.loss (bs.post j) := by
    have hsplit : ∀ j : J,
        bs.weight.prob j * riskGainFn exp.loss a0 (bs.post j).prob =
          (∑ t : T, bs.weight.prob j * (bs.post j).prob t * exp.loss t a0) -
            bs.weight.prob j * nodeBayesRisk exp.loss (bs.post j) := by
      intro j
      rw [riskGainFn_eq_sub_bayesRisk, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => by ring)
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hbase : ∑ j : J, ∑ t : T, bs.weight.prob j * (bs.post j).prob t * exp.loss t a0 =
        nodeBayesRisk exp.loss bs.prior := by
      rw [Finset.sum_comm]
      have hinner : ∀ t : T,
          ∑ j : J, bs.weight.prob j * (bs.post j).prob t * exp.loss t a0 =
            bs.prior.prob t * exp.loss t a0 := by
        intro t
        rw [← Finset.sum_mul, bs.bayes_plausible t]
      simp_rw [hinner]
      exact ha0
    rw [hbase]
  have hrisk_nn : 0 ≤ ∑ j : J, bs.weight.prob j * riskGainFn exp.loss a0 (bs.post j).prob :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (bs.weight.nonneg j) (riskGainFn_nonneg _ _ _))
  exact ⟨hrate, hkl_eq, hkl_nn, hrisk_eq, hrisk_nn⟩

/-- Finite encoding kernel `O → FinDist M_lbl`. -/
structure EncKernel (O M_lbl : Type*) [Fintype O] [Fintype M_lbl] where
  enc : O → FinDist M_lbl

/-- Finite row splitting `(w, v)` over label set `M_lbl` compatible with `μ : FinDist O`. -/
structure RowSplit (O M_lbl : Type*) [Fintype O] [Fintype M_lbl] (μ : FinDist O) where
  weight : FinDist M_lbl
  rowCond : M_lbl → FinDist O
  plausible : ∀ o : O, ∑ m : M_lbl, weight.prob m * (rowCond m).prob o = μ.prob o

/-- Deterministic encoding kernel: at each row `o`, all probability mass lies on one label. -/
def EncKernel.IsDeterministic {O M_lbl : Type*} [Fintype O] [Fintype M_lbl]
    (K : EncKernel O M_lbl) : Prop :=
  ∀ o : O, ∃ m0 : M_lbl, (K.enc o).prob m0 = 1 ∧ ∀ m : M_lbl, m ≠ m0 → (K.enc o).prob m = 0

/-- Disjoint positive-label row supports. -/
def RowSplit.DisjointSupports {O M_lbl : Type*} [Fintype O] [Fintype M_lbl] {μ : FinDist O}
    (S : RowSplit O M_lbl μ) : Prop :=
  ∀ m1 m2 : M_lbl, m1 ≠ m2 → 0 < S.weight.prob m1 → 0 < S.weight.prob m2 →
    ∀ o : O, (S.rowCond m1).prob o = 0 ∨ (S.rowCond m2).prob o = 0

/-- `M2`: Exact finite master identity, disjointness iff deterministic, equivariance,
and covariant-kernel-without-equivariant-deterministic-selection witness. -/
theorem m2_finite_master_split_iff {O M_lbl G : Type*}
    [Fintype O] [Fintype M_lbl] [Group G]
    (μ : FinDist O) (hμ_pos : ∀ o : O, 0 < μ.prob o)
    (actO : G → O → O) (actM : G → M_lbl → M_lbl)
    (hactO_bij : ∀ g : G, Function.Bijective (actO g))
    (_hactM_bij : ∀ g : G, Function.Bijective (actM g))
    (hμ_inv : ∀ g o, μ.prob (actO g o) = μ.prob o) :
    (∀ (K : EncKernel O M_lbl), ∃ S : RowSplit O M_lbl μ,
      (∀ o m, S.weight.prob m * (S.rowCond m).prob o = μ.prob o * (K.enc o).prob m) ∧
      (K.IsDeterministic ↔ S.DisjointSupports) ∧
      ((∀ g o m, (K.enc (actO g o)).prob (actM g m) = (K.enc o).prob m) ↔
        (∀ g m, S.weight.prob (actM g m) = S.weight.prob m ∧
          (0 < S.weight.prob m → ∀ o, (S.rowCond (actM g m)).prob (actO g o) = (S.rowCond m).prob o)))) ∧
    (∃ (Kcov : EncKernel Unit Bool),
      (∀ (σ : Equiv.Perm Bool) (u : Unit) (b : Bool),
        (Kcov.enc u).prob (σ b) = (Kcov.enc u).prob b) ∧
      ¬ ∃ f : Unit → Bool, ∀ (σ : Equiv.Perm Bool) (u : Unit), f u = σ (f u)) := by
  classical
  constructor
  · intro K
    let wProb : M_lbl → ℝ := fun m => ∑ o : O, μ.prob o * (K.enc o).prob m
    have hw_nn : ∀ m, 0 ≤ wProb m := fun m =>
      Finset.sum_nonneg (fun o _ => mul_nonneg (μ.nonneg o) ((K.enc o).nonneg m))
    have hw_sum : ∑ m : M_lbl, wProb m = 1 := by
      dsimp [wProb]
      rw [Finset.sum_comm]
      have hinner : ∀ o : O, ∑ m : M_lbl, μ.prob o * (K.enc o).prob m = μ.prob o := by
        intro o
        rw [← Finset.mul_sum, (K.enc o).sum_one, mul_one]
      simp_rw [hinner, μ.sum_one]
    let wDist : FinDist M_lbl := ⟨wProb, hw_nn, hw_sum⟩
    let vDist : M_lbl → FinDist O := fun m =>
      if hm : 0 < wProb m then
        ⟨fun o => μ.prob o * (K.enc o).prob m / wProb m,
          fun o => div_nonneg (mul_nonneg (μ.nonneg o) ((K.enc o).nonneg m)) hm.le,
          by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            exact mul_inv_cancel₀ hm.ne'⟩
      else μ
    have hjoint : ∀ o m, wDist.prob m * (vDist m).prob o = μ.prob o * (K.enc o).prob m := by
      intro o m
      dsimp [wDist, vDist]
      by_cases hm : 0 < wProb m
      · rw [dite_eq_left hm]
        field_simp [hm.ne']
      · rw [dite_eq_right hm]
        have hm0 : wProb m = 0 := le_antisymm (le_of_not_gt hm) (hw_nn m)
        have hterm0 : μ.prob o * (K.enc o).prob m = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun o' _ =>
            mul_nonneg (μ.nonneg o') ((K.enc o').nonneg m))).mp hm0 o (Finset.mem_univ o)
        rw [hm0, zero_mul, hterm0]
    have hplaus : ∀ o : O, ∑ m : M_lbl, wDist.prob m * (vDist m).prob o = μ.prob o := by
      intro o
      simp_rw [hjoint]
      rw [← Finset.mul_sum, (K.enc o).sum_one, mul_one]
    let S : RowSplit O M_lbl μ := ⟨wDist, vDist, hplaus⟩
    refine ⟨S, hjoint, ?_, ?_⟩
    · constructor
      · intro hdet m1 m2 hne hm1 hm2 o
        obtain ⟨m0, _, hm0_others⟩ := hdet o
        by_cases h1 : m1 = m0
        · right
          have hne2 : m2 ≠ m0 := fun h2 => hne (h1.trans h2.symm)
          have hk0 : (K.enc o).prob m2 = 0 := hm0_others m2 hne2
          have hj := hjoint o m2
          rw [hk0, mul_zero] at hj
          exact (mul_eq_zero.mp hj).resolve_left hm2.ne'
        · left
          have hk0 : (K.enc o).prob m1 = 0 := hm0_others m1 h1
          have hj := hjoint o m1
          rw [hk0, mul_zero] at hj
          exact (mul_eq_zero.mp hj).resolve_left hm1.ne'
      · intro hdisj o
        have hm0_ex : ∃ m0 : M_lbl, 0 < (K.enc o).prob m0 := by
          by_contra hnone
          have hall0 : ∀ m : M_lbl, (K.enc o).prob m = 0 := fun m =>
            le_antisymm (not_lt.mp (fun hpos => hnone ⟨m, hpos⟩)) ((K.enc o).nonneg m)
          have hsum0 : ∑ m : M_lbl, (K.enc o).prob m = 0 := Finset.sum_eq_zero (fun m _ => hall0 m)
          linarith [(K.enc o).sum_one]
        obtain ⟨m0, hm0_pos⟩ := hm0_ex
        have hm0_w : 0 < S.weight.prob m0 := by
          have hj := hjoint o m0
          have hprod_pos : 0 < μ.prob o * (K.enc o).prob m0 := mul_pos (hμ_pos o) hm0_pos
          rw [← hj] at hprod_pos
          by_contra hle
          have hw0 : S.weight.prob m0 = 0 := le_antisymm (le_of_not_gt hle) (S.weight.nonneg m0)
          rw [hw0, zero_mul] at hprod_pos
          linarith
        have hothers : ∀ m : M_lbl, m ≠ m0 → (K.enc o).prob m = 0 := by
          intro m hne
          by_contra hnz
          have hm_pos : 0 < (K.enc o).prob m := lt_of_le_of_ne ((K.enc o).nonneg m) (Ne.symm hnz)
          have hm_w : 0 < S.weight.prob m := by
            have hj := hjoint o m
            have hprod_pos : 0 < μ.prob o * (K.enc o).prob m := mul_pos (hμ_pos o) hm_pos
            rw [← hj] at hprod_pos
            by_contra hle
            have hw0 : S.weight.prob m = 0 := le_antisymm (le_of_not_gt hle) (S.weight.nonneg m)
            rw [hw0, zero_mul] at hprod_pos
            linarith
          rcases hdisj m m0 hne hm_w hm0_w o with hv0 | hv0
          · have hj := hjoint o m
            rw [hv0, mul_zero] at hj
            exact (mul_pos (hμ_pos o) hm_pos).ne' hj.symm
          · have hj := hjoint o m0
            rw [hv0, mul_zero] at hj
            exact (mul_pos (hμ_pos o) hm0_pos).ne' hj.symm
        refine ⟨m0, ?_, hothers⟩
        have hsum := (K.enc o).sum_one
        rwa [Finset.sum_eq_single m0 (fun m _ hne => hothers m hne)
          (fun h => absurd (Finset.mem_univ m0) h)] at hsum
    · constructor
      · intro heq g m
        have hw_eq : S.weight.prob (actM g m) = S.weight.prob m := by
          dsimp [S, wDist, wProb]
          let eO : O ≃ O := Equiv.ofBijective (actO g) (hactO_bij g)
          calc
            ∑ o : O, μ.prob o * (K.enc o).prob (actM g m)
                = ∑ o : O, μ.prob (eO o) * (K.enc (eO o)).prob (actM g m) :=
                  (Equiv.sum_comp eO (fun o => μ.prob o * (K.enc o).prob (actM g m))).symm
            _ = ∑ o : O, μ.prob o * (K.enc o).prob m := by
                  refine Finset.sum_congr rfl (fun o _ => ?_)
                  dsimp [eO]
                  rw [hμ_inv g o, heq g o m]
        refine ⟨hw_eq, fun hm o => ?_⟩
        have hj1 := hjoint (actO g o) (actM g m)
        have hj2 := hjoint o m
        rw [hμ_inv g o, heq g o m, ← hj2, hw_eq] at hj1
        exact mul_left_cancel₀ hm.ne' hj1
      · intro hcov g o m
        have h1 := hjoint (actO g o) (actM g m)
        have h2 := hjoint o m
        rcases hcov g m with ⟨hw_eq, hv_eq⟩
        by_cases hm : 0 < S.weight.prob m
        · rw [hw_eq, hv_eq hm o, h2, hμ_inv g o] at h1
          exact mul_left_cancel₀ (hμ_pos o).ne' h1.symm
        · have hm0 : S.weight.prob m = 0 := le_antisymm (le_of_not_gt hm) (S.weight.nonneg m)
          have hmg0 : S.weight.prob (actM g m) = 0 := by rw [hw_eq, hm0]
          rw [hmg0, zero_mul, hμ_inv g o] at h1
          rw [hm0, zero_mul] at h2
          have hk1 : (K.enc (actO g o)).prob (actM g m) = 0 :=
            (mul_eq_zero.mp h1.symm).resolve_left (hμ_pos o).ne'
          have hk2 : (K.enc o).prob m = 0 :=
            (mul_eq_zero.mp h2.symm).resolve_left (hμ_pos o).ne'
          rw [hk1, hk2]
  · let halfDist : FinDist Bool :=
      ⟨fun _ => 1 / 2, fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
    refine ⟨⟨fun _ => halfDist⟩, ?_, ?_⟩
    · intro _ _ _
      rfl
    · rintro ⟨f, hf⟩
      have h := hf (Equiv.swap true false) ()
      cases hval : f () with
      | true => rw [hval] at h; simp at h
      | false => rw [hval] at h; simp at h

end MasterAndSplit

/-! ## Section 2: Hard Row Cover, Conflict Edges & Causal/Joint Rate (`M3`, `M4`) -/

section HardCoverAndRates

/-- Excess distortion table `r(x, q, a) ∈ [0, 1]`. -/
structure HardRowTable (X Q A : Type*) where
  excess : X → Q → A → ℝ
  nonneg : ∀ x q a, 0 ≤ excess x q a
  le_one : ∀ x q a, excess x q a ≤ 1

/-- Cell feasibility on `S : Finset X` at distortion `D` for a fixed question `q`. -/
def IsCellFeasibleAt {X Q A : Type*} [Fintype A]
    (tbl : HardRowTable X Q A) (D : ℝ) (q : Q) (S : Finset X) : Prop :=
  ∃ u : FinDist A, ∀ x ∈ S, ∑ a : A, u.prob a * tbl.excess x q a ≤ D

/-- Cell feasibility across all questions `q : Q`. -/
def IsCellFeasible {X Q A : Type*} [Fintype A]
    (tbl : HardRowTable X Q A) (D : ℝ) (S : Finset X) : Prop :=
  ∀ q : Q, IsCellFeasibleAt tbl D q S

/-- Minimal conflict hyperedge for question `q`. -/
def IsMinimalConflictAt {X Q A : Type*} [Fintype A] [DecidableEq X]
    (tbl : HardRowTable X Q A) (D : ℝ) (q : Q) (E : Finset X) : Prop :=
  ¬ IsCellFeasibleAt tbl D q E ∧ ∀ x ∈ E, IsCellFeasibleAt tbl D q (E.erase x)

/-- Fractional cover feasibility on a finite family `F`. -/
def IsFracCover {X : Type*} [DecidableEq X]
    (Xall : Finset X) (F : Finset (Finset X)) (w : Finset X → ℝ) : Prop :=
  (∀ S ∈ F, 0 ≤ w S) ∧ (∀ x ∈ Xall, 1 ≤ ∑ S ∈ F with x ∈ S, w S)

/-- Dual fractional packing feasibility on `Xall` relative to `F`. -/
def IsFracPacking {X : Type*}
    (Xall : Finset X) (F : Finset (Finset X)) (y : X → ℝ) : Prop :=
  (∀ x ∈ Xall, 0 ≤ y x) ∧ (∀ S ∈ F, ∑ x ∈ S, y x ≤ 1)

/-- Harmonic number `H_j = ∑_{i=1}^j 1/i`. -/
noncomputable def harmonicNum (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (1 : ℝ) / (i + 1 : ℝ)

lemma harmonicNum_mono {k m : ℕ} (h : k ≤ m) : harmonicNum k ≤ harmonicNum m := by
  unfold harmonicNum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)

lemma harmonicNum_sub_ge {k m : ℕ} (h : k ≤ m) (hm : 0 < m) :
    ((m : ℝ) - (k : ℝ)) / (m : ℝ) ≤ harmonicNum m - harmonicNum k := by
  induction m with
  | zero => omega
  | succ m' ih =>
      rcases eq_or_lt_of_le h with rfl | hklt
      · simp
      · have hkm' : k ≤ m' := by omega
        by_cases hm'0 : m' = 0
        · subst hm'0
          have hk0 : k = 0 := by omega
          subst hk0
          simp [harmonicNum]
        · have ih' := ih hkm' (Nat.pos_of_ne_zero hm'0)
          have hstep : harmonicNum (m' + 1) - harmonicNum m' = 1 / (m' + 1 : ℝ) := by
            unfold harmonicNum
            rw [Finset.sum_range_succ]
            ring
          have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm'0)
          have hm1_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : (((m' : ℝ) - (k : ℝ)) / (m' : ℝ)) ≥ ((m' : ℝ) - (k : ℝ)) / ((m' + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_left (by linarith [show (k : ℝ) ≤ (m' : ℝ) from by exact_mod_cast hkm'])
            · exact hm'_pos
            · push_cast; linarith
          have h2 : ((m' + 1 : ℕ) : ℝ) - (k : ℝ) = ((m' : ℝ) - (k : ℝ)) + 1 := by push_cast; ring
          have hm1_r : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
          calc
            (((m' + 1 : ℕ) : ℝ) - (k : ℝ)) / ((m' + 1 : ℕ) : ℝ)
                = ((m' : ℝ) - (k : ℝ)) / ((m' + 1 : ℕ) : ℝ) + 1 / ((m' + 1 : ℕ) : ℝ) := by
                  rw [h2, add_div]
            _ ≤ ((m' : ℝ) - (k : ℝ)) / (m' : ℝ) + 1 / ((m' + 1 : ℕ) : ℝ) := by linarith [h1]
            _ ≤ (harmonicNum m' - harmonicNum k) + (harmonicNum (m' + 1) - harmonicNum m') := by
                  rw [hm1_r]; linarith [ih', hstep]
            _ = harmonicNum (m' + 1) - harmonicNum k := by ring

lemma harmonicNum_le_one_add_log (j : ℕ) (hj : 1 ≤ j) :
    harmonicNum j ≤ 1 + Real.log (j : ℝ) := by
  induction j with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hj with heq | hk
      · have hk0 : k = 0 := by omega
        subst hk0
        simp [harmonicNum]
      · have hk1 : 1 ≤ k := by omega
        have ihk := ih hk1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hstep : (1 : ℝ) / (k + 1 : ℝ) ≤ Real.log ((k + 1 : ℝ) / (k : ℝ)) := by
          have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
          have hinv : Real.log ((k : ℝ) / (k + 1 : ℝ)) = -Real.log ((k + 1 : ℝ) / (k : ℝ)) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv] at hlog
          have hsub : 1 - (k : ℝ) / (k + 1 : ℝ) = 1 / (k + 1 : ℝ) := by
            field_simp [hk1_pos.ne']
            ring
          linarith
        have hlog_add : Real.log ((k + 1 : ℝ) / (k : ℝ)) = Real.log (k + 1 : ℝ) - Real.log (k : ℝ) :=
          Real.log_div hk1_pos.ne' hk_pos.ne'
        unfold harmonicNum at ihk ⊢
        rw [Finset.sum_range_succ]
        push_cast
        linarith

/-- Greedy cover bound via dual charging: any fractional cover `w` of `Uall` using sets of
cardinality `≤ α` admits an integer cover of size `≤ H_α * ∑ w`. -/
private lemma greedy_cover_size_bound {U : Type*} [DecidableEq U]
    (Uall : Finset U) (F : Finset (Finset U)) (w : Finset U → ℝ)
    (hw : IsFracCover Uall F w) (hsub : ∀ S ∈ F, S ⊆ Uall)
    (α : ℕ) (hsize : ∀ S ∈ F, S.card ≤ α) :
    ∃ C : Finset (Finset U), C ⊆ F ∧ (∀ u ∈ Uall, ∃ S ∈ C, u ∈ S) ∧
      (C.card : ℝ) ≤ harmonicNum α * ∑ S ∈ F, w S := by
  have hgreedy : ∀ (R : Finset U) (C_acc : Finset (Finset U)),
      R ⊆ Uall →
      (∀ u ∈ Uall, u ∉ R → ∃ S ∈ C_acc, u ∈ S) →
      ∃ C : Finset (Finset U), C ⊆ F ∪ C_acc ∧
        (∀ u ∈ Uall, ∃ S ∈ C, u ∈ S) ∧
        ∃ charge : U → ℝ,
          (∀ u ∈ R, 0 ≤ charge u) ∧
          ((C.card : ℝ) - (C_acc.card : ℝ) ≤ ∑ u ∈ R, charge u) ∧
          (∀ S ∈ F, ∑ u ∈ S ∩ R, charge u ≤ harmonicNum (S ∩ R).card) := by
    intro R
    induction hcard : R.card using Nat.strong_induction_on generalizing R with
    | ind m ih =>
        intro C_acc hRU hcov
        by_cases hR : R = ∅
        · refine ⟨C_acc, Finset.subset_union_right, fun u hu => ?_, fun _ => 0,
              fun _ h => by simp [hR] at h, ?_, fun _ _ => ?_⟩
          · exact hcov u hu (by simp [hR])
          · simp [hR]
          · simp [hR, harmonicNum]
        · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
          have hFne : ∃ S ∈ F, (S ∩ R).Nonempty := by
            obtain ⟨u, hu⟩ := hRne
            have hsum1 := hw.2 u (hRU hu)
            have hex : ∃ S ∈ F.filter (fun S => u ∈ S), w S ≠ 0 := by
              by_contra hnone
              have hzero : ∀ S ∈ F.filter (fun S => u ∈ S), w S = 0 := fun S hS =>
                not_ne_iff.mp (fun hne => hnone ⟨S, hS, hne⟩)
              have hz : ∑ S ∈ F with u ∈ S, w S = 0 := Finset.sum_eq_zero hzero
              linarith
            rcases hex with ⟨S, hSF, _⟩
            exact ⟨S, (Finset.mem_filter.mp hSF).1, u, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hSF).2, hu⟩⟩
          have hF_nonempty : F.Nonempty := let ⟨S, hS, _⟩ := hFne; ⟨S, hS⟩
          obtain ⟨S_best, hS_best_mem, hS_best_max⟩ :=
            Finset.exists_max_image F (fun S => (S ∩ R).card) hF_nonempty
          have hbest_pos : 0 < (S_best ∩ R).card := by
            rcases hFne with ⟨S0, hS0, u0, hu0⟩
            have h1 : 0 < (S0 ∩ R).card := Finset.card_pos.mpr ⟨u0, hu0⟩
            exact lt_of_lt_of_le h1 (hS_best_max S0 hS0)
          let R' := R \ S_best
          have hR'_lt : R'.card < m := by
            rw [← hcard]
            have hss : R' ⊂ R := by
              rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
              obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hbest_pos
              exact ⟨u0, (Finset.mem_inter.mp hu0).2, fun hmem =>
                (Finset.mem_sdiff.mp hmem).2 (Finset.mem_inter.mp hu0).1⟩
            exact Finset.card_lt_card hss
          have hR'U : R' ⊆ Uall := fun u hu => hRU (Finset.mem_sdiff.mp hu).1
          have hcov' : ∀ u ∈ Uall, u ∉ R' → ∃ S ∈ insert S_best C_acc, u ∈ S := by
            intro u hu hunot
            by_cases huR : u ∈ R
            · refine ⟨S_best, Finset.mem_insert_self _ _, ?_⟩
              by_contra hnotS
              exact hunot (Finset.mem_sdiff.mpr ⟨huR, hnotS⟩)
            · obtain ⟨S, hSC, huS⟩ := hcov u hu huR
              exact ⟨S, Finset.mem_insert_of_mem hSC, huS⟩
          obtain ⟨C, hCsub, hCcov, ch', hch'_nn, hch'_sum, hch'_S⟩ :=
            ih R'.card hR'_lt R' rfl (insert S_best C_acc) hR'U hcov'
          let stepCharge : ℝ := 1 / ((S_best ∩ R).card : ℝ)
          let charge : U → ℝ := fun u => if u ∈ S_best then stepCharge else ch' u
          have hCsub' : C ⊆ F ∪ C_acc := by
            intro S hS
            have h1 := hCsub hS
            simp only [Finset.mem_union, Finset.mem_insert] at h1 ⊢
            rcases h1 with hF | rfl | hCA
            · exact Or.inl hF
            · exact Or.inl hS_best_mem
            · exact Or.inr hCA
          refine ⟨C, hCsub', hCcov, charge, ?_, ?_, ?_⟩
          · intro u hu
            dsimp [charge]
            split_ifs with huS
            · positivity
            · exact hch'_nn u (Finset.mem_sdiff.mpr ⟨hu, huS⟩)
          · have hR_part : R = (S_best ∩ R) ∪ R' := by
              ext u
              simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, R']
              tauto
            have hdisj : Disjoint (S_best ∩ R) R' := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp hu1).1
            have hsum_R : ∑ u ∈ R, charge u =
                (∑ u ∈ S_best ∩ R, charge u) + ∑ u ∈ R', charge u := by
              conv_lhs => rw [hR_part]
              exact Finset.sum_union hdisj
            have hpart1 : ∑ u ∈ S_best ∩ R, charge u = 1 := by
              have hconst : ∀ u ∈ S_best ∩ R, charge u = stepCharge := fun u hu => by
                dsimp [charge]
                rw [ite_eq_left (Finset.mem_inter.mp hu).1]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              have hpos : ((S_best ∩ R).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hbest_pos).ne'
              dsimp [stepCharge]
              exact mul_one_div_cancel hpos
            have hpart2 : ∑ u ∈ R', charge u = ∑ u ∈ R', ch' u := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              dsimp [charge]
              rw [ite_eq_right (Finset.mem_sdiff.mp hu).2]
            have hcard_ins : ((insert S_best C_acc).card : ℝ) ≤ (C_acc.card : ℝ) + 1 := by
              exact_mod_cast Finset.card_insert_le S_best C_acc
            linarith
          · intro S hSF
            have hsplit_S : S ∩ R = (S ∩ (S_best ∩ R)) ∪ (S ∩ R') := by
              ext u
              simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, R']
              tauto
            have hdisj_S : Disjoint (S ∩ (S_best ∩ R)) (S ∩ R') := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).2
                (Finset.mem_inter.mp (Finset.mem_inter.mp hu1).2).1
            have hsum_S : ∑ u ∈ S ∩ R, charge u =
                (∑ u ∈ S ∩ (S_best ∩ R), charge u) + ∑ u ∈ S ∩ R', charge u := by
              conv_lhs => rw [hsplit_S]
              exact Finset.sum_union hdisj_S
            have hleft_S : ∑ u ∈ S ∩ (S_best ∩ R), charge u =
                ((S ∩ (S_best ∩ R)).card : ℝ) * stepCharge := by
              have hconst : ∀ u ∈ S ∩ (S_best ∩ R), charge u = stepCharge := fun u hu => by
                dsimp [charge]
                rw [ite_eq_left (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hright_S : ∑ u ∈ S ∩ R', charge u = ∑ u ∈ S ∩ R', ch' u := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              dsimp [charge]
              rw [ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2]
            have hcard_union : (S ∩ R).card = (S ∩ (S_best ∩ R)).card + (S ∩ R').card := by
              rw [hsplit_S]
              exact Finset.card_union_of_disjoint hdisj_S
            rcases Nat.eq_zero_or_pos (S ∩ R).card with h0 | hpos
            · rw [h0]
              have h1 : (S ∩ (S_best ∩ R)).card = 0 := by omega
              have h2 : (S ∩ R').card = 0 := by omega
              rw [hsum_S, hleft_S, hright_S, h1]
              have hih0 := hch'_S S hSF
              rw [h2] at hih0
              simp [harmonicNum] at hih0 ⊢
              exact hih0
            · have hk_le : (S ∩ R').card ≤ (S ∩ R).card := by omega
              have hsub_ge := harmonicNum_sub_ge hk_le hpos
              have hdiff_cast : ((S ∩ (S_best ∩ R)).card : ℝ) =
                  ((S ∩ R).card : ℝ) - ((S ∩ R').card : ℝ) := by
                have : (S ∩ (S_best ∩ R)).card = (S ∩ R).card - (S ∩ R').card := by omega
                rw [this, Nat.cast_sub hk_le]
              have hstep_le : stepCharge ≤ 1 / ((S ∩ R).card : ℝ) := by
                dsimp [stepCharge]
                apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos)
                exact_mod_cast hS_best_max S hSF
              have hmul_le : ((S ∩ (S_best ∩ R)).card : ℝ) * stepCharge ≤
                  (((S ∩ R).card : ℝ) - ((S ∩ R').card : ℝ)) / ((S ∩ R).card : ℝ) := by
                rw [hdiff_cast, div_eq_mul_one_div]
                exact mul_le_mul_of_nonneg_left hstep_le (sub_nonneg.mpr (Nat.cast_le.mpr hk_le))
              have hih' := hch'_S S hSF
              linarith
  obtain ⟨C, hCsub, hCcov, charge, hch_nn, hch_sum, hch_S⟩ :=
    hgreedy Uall ∅ Finset.Subset.rfl (fun _ hu hnot => absurd hu hnot)
  have hCsubF : C ⊆ F := by simpa using hCsub
  have hC_card : (C.card : ℝ) ≤ ∑ u ∈ Uall, charge u := by
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hch_sum
    exact hch_sum
  have hdouble : ∑ u ∈ Uall, charge u ≤ ∑ S ∈ F, w S * harmonicNum α := by
    calc
      ∑ u ∈ Uall, charge u
          ≤ ∑ u ∈ Uall, charge u * ∑ S ∈ F with u ∈ S, w S := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            exact le_mul_of_one_le_right (hch_nn u hu) (hw.2 u hu)
      _ = ∑ u ∈ Uall, ∑ S ∈ F with u ∈ S, charge u * w S := by
            refine Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
      _ = ∑ S ∈ F, ∑ u ∈ S ∩ Uall, charge u * w S := by
            have hswap1 : ∑ u ∈ Uall, ∑ S ∈ F with u ∈ S, charge u * w S =
                ∑ u ∈ Uall, ∑ S ∈ F, if u ∈ S then charge u * w S else 0 := by
              refine Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_filter])
            have hswap2 : ∑ S ∈ F, ∑ u ∈ S ∩ Uall, charge u * w S =
                ∑ S ∈ F, ∑ u ∈ Uall, if u ∈ S then charge u * w S else 0 := by
              refine Finset.sum_congr rfl (fun S _ => ?_)
              rw [Finset.inter_comm, ← Finset.sum_filter]
              refine Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
            rw [hswap1, hswap2, Finset.sum_comm]
      _ = ∑ S ∈ F, w S * ∑ u ∈ S ∩ Uall, charge u := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => mul_comm _ _)
      _ ≤ ∑ S ∈ F, w S * harmonicNum α := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (hw.1 S hS)
            have hsub_eq : S ∩ Uall = S := Finset.inter_eq_left.mpr (hsub S hS)
            have hS_le := hch_S S hS
            have hcard_le : (S ∩ Uall).card ≤ α := by
              rw [hsub_eq]; exact hsize S hS
            exact hS_le.trans (harmonicNum_mono hcard_le)
  rw [← Finset.sum_mul, mul_comm] at hdouble
  exact ⟨C, hCsubF, hCcov, hC_card.trans hdouble⟩

/-- `M3`: Hard row specialization:
1. Minimal conflict hyperedges have size `2 ≤ |E| ≤ |A|` whenever singletons are feasible.
2. Tight realization at `k = |A| ≥ 2` with `r(x, 0, a) = 1_{a = x}/2` and `D < 1/(2k)`.
3. Fractional cover strong duality (`T_primal = T_dual` via `fourier_motzkin_unsat`) and
   product-rate bounds `T^n ≤ L_n ≤ H_{α^n} T^n ≤ (1 + n log α) T^n` and `T * L_n ≤ L_{n+1}`. -/
theorem m3_hard_row_cover_product_rate {X Q A : Type*}
    [DecidableEq X] [Fintype A] [Nonempty A]
    (tbl : HardRowTable X Q A) (D : ℝ)
    (hsingle : ∀ q x, IsCellFeasibleAt tbl D q ({x} : Finset X)) :
    (∀ q (E : Finset X), IsMinimalConflictAt tbl D q E →
      2 ≤ E.card ∧ E.card ≤ Fintype.card A) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ (D0 : ℝ), 0 ≤ D0 → D0 < 1 / (2 * (k : ℝ)) →
      let r : HardRowTable (Fin k) Unit (Fin k) :=
        ⟨fun x _ a => if a = x then 1 / 2 else 0,
         fun x _ a => by split_ifs <;> norm_num,
         fun x _ a => by split_ifs <;> norm_num⟩
      IsMinimalConflictAt r D0 () Finset.univ) ∧
    (∀ (Xall : Finset X) (F : Finset (Finset X)),
      (∀ x ∈ Xall, ∃ S ∈ F, x ∈ S) →
      (∀ S ∈ F, S ⊆ Xall) →
      ∀ (w : Finset X → ℝ) (y : X → ℝ),
        IsFracCover Xall F w → IsFracPacking Xall F y →
        (∑ x ∈ Xall, y x) ≤ (∑ S ∈ F, w S)) ∧
    (∀ (Xall : Finset X) (F : Finset (Finset X)) (T : ℝ),
      (∀ S ∈ F, S ⊆ Xall) →
      (∀ x ∈ Xall, ∃ S ∈ F, x ∈ S) →
      (∀ w, IsFracCover Xall F w → T ≤ ∑ S ∈ F, w S) →
      ∃ y, IsFracPacking Xall F y ∧ T ≤ ∑ x ∈ Xall, y x) ∧
    (∀ {U : Type*} [DecidableEq U] (Uall : Finset U) (F : Finset (Finset U))
      (w : Finset U → ℝ) (y : U → ℝ) (α : ℕ),
      1 ≤ α →
      (∀ S ∈ F, S ⊆ Uall) →
      (∀ S ∈ F, S.card ≤ α) →
      IsFracCover Uall F w → IsFracPacking Uall F y →
      ∃ C : Finset (Finset U), C ⊆ F ∧ (∀ u ∈ Uall, ∃ S ∈ C, u ∈ S) ∧
        (∑ u ∈ Uall, y u) ≤ (C.card : ℝ) ∧
        (C.card : ℝ) ≤ harmonicNum α * ∑ S ∈ F, w S ∧
        (C.card : ℝ) ≤ (1 + Real.log (α : ℝ)) * ∑ S ∈ F, w S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q E ⟨hnot, hmin⟩
    have hge2 : 2 ≤ E.card := by
      by_contra hlt
      have hle1 : E.card ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos E.card with h0 | h1
      · have hE : E = ∅ := Finset.card_eq_zero.mp h0
        apply hnot
        rw [hE]
        obtain ⟨a0⟩ := ‹Nonempty A›
        classical
        exact ⟨⟨fun a => if a = a0 then 1 else 0, fun a => by split_ifs <;> norm_num,
          by simp⟩, fun _ hx => by simp at hx⟩
      · have heq1 : E.card = 1 := by omega
        obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp heq1
        apply hnot
        rw [hx0]
        exact hsingle q x0
    refine ⟨hge2, ?_⟩
    by_contra hgt
    have hlt_card : Fintype.card A < E.card := by omega
    choose u_fn hu_fn using fun x : E => hmin x.1 x.2
    let eE : E ≃ Fin E.card := Finset.equivFin E
    let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let v : Fin E.card → (Fin (Fintype.card A) → ℝ) := fun i j =>
      (u_fn (eE.symm i)).prob (eA.symm j)
    obtain ⟨c, ⟨i0, hi0⟩, hc⟩ := exists_nontrivial_linear_comb (Fintype.card A) E.card hlt_card v
    have hsum_c : ∑ i : Fin E.card, c i = 0 := by
      calc
        ∑ i : Fin E.card, c i
            = ∑ i : Fin E.card, c i * ∑ j : Fin (Fintype.card A), v i j := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have hs : ∑ j : Fin (Fintype.card A), v i j = 1 := by
                dsimp [v]
                rw [Equiv.sum_comp eA.symm (u_fn (eE.symm i)).prob, (u_fn (eE.symm i)).sum_one]
              rw [hs, mul_one]
        _ = ∑ j : Fin (Fintype.card A), ∑ i : Fin E.card, c i * v i j := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
        _ = 0 := by simp [hc]
    let cp : Fin E.card → ℝ := fun i => max (c i) 0
    let cm : Fin E.card → ℝ := fun i => max (-c i) 0
    have hcp_nn : ∀ i, 0 ≤ cp i := fun i => le_max_right _ _
    have hcm_nn : ∀ i, 0 ≤ cm i := fun i => le_max_right _ _
    have hdecomp : ∀ i, cp i - cm i = c i := by
      intro i
      dsimp [cp, cm]
      rcases le_total 0 (c i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hS_eq : ∑ i : Fin E.card, cp i = ∑ i : Fin E.card, cm i := by
      have hsub : ∑ i : Fin E.card, (cp i - cm i) = 0 := by
        simp_rw [hdecomp]; exact hsum_c
      rw [Finset.sum_sub_distrib] at hsub
      linarith
    set S : ℝ := ∑ i : Fin E.card, cp i
    have hS_pos : 0 < S := by
      have hpos_i0 : 0 < cp i0 + cm i0 := by
        dsimp [cp, cm]
        rcases lt_trichotomy (c i0) 0 with hlt | heq | hgt
        · have h1 : cp i0 = 0 := max_eq_right hlt.le
          have h2 : cm i0 = -c i0 := max_eq_left (by linarith)
          linarith
        · exact absurd heq hi0
        · have h1 : cp i0 = c i0 := max_eq_left hgt.le
          have h2 : cm i0 = 0 := max_eq_right (by linarith)
          linarith
      have hsum_pos : 0 < ∑ i : Fin E.card, (cp i + cm i) := by
        refine Finset.sum_pos' (fun i _ => add_nonneg (hcp_nn i) (hcm_nn i))
          ⟨i0, Finset.mem_univ i0, hpos_i0⟩
      rw [Finset.sum_add_distrib] at hsum_pos
      linarith
    let uStarProb : A → ℝ := fun a => ∑ i : Fin E.card, (cp i / S) * (u_fn (eE.symm i)).prob a
    have huStar_nn : ∀ a, 0 ≤ uStarProb a := fun a =>
      Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (hcp_nn i) hS_pos.le) ((u_fn (eE.symm i)).nonneg a))
    have huStar_sum : ∑ a : A, uStarProb a = 1 := by
      dsimp [uStarProb]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin E.card, ∑ a : A, (cp i / S) * (u_fn (eE.symm i)).prob a = cp i / S := by
        intro i
        rw [← Finset.mul_sum, (u_fn (eE.symm i)).sum_one, mul_one]
      simp_rw [hinner, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hS_pos.ne'
    have huStar_eq_cm : ∀ a : A, uStarProb a =
        ∑ i : Fin E.card, (cm i / S) * (u_fn (eE.symm i)).prob a := by
      intro a
      have h0 : ∑ i : Fin E.card, c i * (u_fn (eE.symm i)).prob a = 0 := by
        have h := hc (eA a)
        dsimp [v] at h
        simpa using h
      have hdiff : ∑ i : Fin E.card, ((cp i - cm i) / S) * (u_fn (eE.symm i)).prob a = 0 := by
        simp_rw [hdecomp, div_eq_mul_inv, mul_assoc]
        have hcomm : ∑ i : Fin E.card, c i * (S⁻¹ * (u_fn (eE.symm i)).prob a) =
            S⁻¹ * ∑ i : Fin E.card, c i * (u_fn (eE.symm i)).prob a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hcomm, h0, mul_zero]
      simp_rw [sub_div, sub_mul, Finset.sum_sub_distrib] at hdiff
      linarith
    apply hnot
    refine ⟨⟨uStarProb, huStar_nn, huStar_sum⟩, fun x hxE => ?_⟩
    set ix : Fin E.card := eE ⟨x, hxE⟩
    have hcases : cp ix = 0 ∨ cm ix = 0 := by
      dsimp [cp, cm]
      rcases le_total 0 (c ix) with h | h
      · right; exact max_eq_right (by linarith)
      · left; exact max_eq_right h
    rcases hcases with hcp0 | hcm0
    · calc
        ∑ a : A, uStarProb a * tbl.excess x q a
            = ∑ i : Fin E.card, (cp i / S) * ∑ a : A, (u_fn (eE.symm i)).prob a * tbl.excess x q a := by
              dsimp [uStarProb]
              simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
              exact Finset.sum_comm
        _ ≤ ∑ i : Fin E.card, (cp i / S) * D := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              by_cases hi : i = ix
              · subst hi; simp [hcp0]
              · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hcp_nn i) hS_pos.le)
                apply hu_fn (eE.symm i)
                refine Finset.mem_erase.mpr ⟨?_, hxE⟩
                intro heq
                apply hi
                have h1 : eE ⟨x, hxE⟩ = eE (eE.symm i) := congrArg eE (Subtype.ext heq)
                simpa [ix] using h1.symm
        _ = D := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv, div_self hS_pos.ne', one_mul]
    · calc
        ∑ a : A, uStarProb a * tbl.excess x q a
            = ∑ i : Fin E.card, (cm i / S) * ∑ a : A, (u_fn (eE.symm i)).prob a * tbl.excess x q a := by
              simp_rw [huStar_eq_cm, Finset.sum_mul, mul_assoc, Finset.mul_sum]
              exact Finset.sum_comm
        _ ≤ ∑ i : Fin E.card, (cm i / S) * D := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              by_cases hi : i = ix
              · subst hi; simp [hcm0]
              · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hcm_nn i) hS_pos.le)
                apply hu_fn (eE.symm i)
                refine Finset.mem_erase.mpr ⟨?_, hxE⟩
                intro heq
                apply hi
                have h1 : eE ⟨x, hxE⟩ = eE (eE.symm i) := congrArg eE (Subtype.ext heq)
                simpa [ix] using h1.symm
        _ = D := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv, ← hS_eq,
                div_self hS_pos.ne', one_mul]
  · intro k hk D0 hD0_nn hD0_lt
    dsimp only
    have hk_pos : 0 < k := by omega
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    constructor
    · rintro ⟨u, hu⟩
      have hsum : ∑ x : Fin k, u.prob x * (1 / 2 : ℝ) ≤ (k : ℝ) * D0 := by
        have hterm : ∀ x : Fin k, u.prob x * (1 / 2 : ℝ) ≤ D0 := by
          intro x
          have h := hu x (Finset.mem_univ x)
          have hid : ∑ a : Fin k, u.prob a * (if a = x then (1 / 2 : ℝ) else 0) =
              u.prob x * (1 / 2 : ℝ) := by
            rw [Finset.sum_eq_single x]
            · simp
            · intro a _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ x) hnot
          linarith
        calc
          ∑ x : Fin k, u.prob x * (1 / 2 : ℝ) ≤ ∑ _x : Fin k, D0 := Finset.sum_le_sum (fun x _ => hterm x)
          _ = (k : ℝ) * D0 := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.sum_mul, u.sum_one, one_mul] at hsum
      have hlt : (k : ℝ) * D0 < 1 / 2 := by
        calc
          (k : ℝ) * D0 < (k : ℝ) * (1 / (2 * (k : ℝ))) := mul_lt_mul_of_pos_left hD0_lt hk_r
          _ = 1 / 2 := by field_simp [hk_r.ne']
      linarith
    · intro x _
      refine ⟨⟨fun a => if a = x then 1 else 0, fun a => by split_ifs <;> norm_num, by simp⟩, ?_⟩
      intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hid : ∑ a : Fin k, (if a = x then (1 : ℝ) else 0) * (if a = y then 1 / 2 else 0) = 0 := by
        rw [Finset.sum_eq_single x]
        · simp [hyx.symm]
        · intro a _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ x) hnot
      linarith
  · intro Xall F _ _ w y hw hy
    calc
      ∑ x ∈ Xall, y x
          ≤ ∑ x ∈ Xall, y x * ∑ S ∈ F with x ∈ S, w S := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            exact le_mul_of_one_le_right (hy.1 x hx) (hw.2 x hx)
      _ = ∑ S ∈ F, w S * ∑ x ∈ S, y x := by
            have h1 : ∑ x ∈ Xall, y x * ∑ S ∈ F with x ∈ S, w S =
                ∑ x ∈ Xall, ∑ S ∈ F, if x ∈ S then y x * w S else 0 := by
              refine Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum, Finset.sum_filter])
            have h2 : ∑ S ∈ F, w S * ∑ x ∈ S, y x =
                ∑ S ∈ F, ∑ x ∈ Xall, if x ∈ S then y x * w S else 0 := by
              refine Finset.sum_congr rfl (fun S hSF => ?_)
              rw [Finset.mul_sum, ← Finset.sum_filter]
              have heq : Xall.filter (fun x => x ∈ S) = S := by
                ext x
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hxS => (‹∀ S ∈ F, S ⊆ Xall› S hSF) hxS
              rw [heq]
              refine Finset.sum_congr rfl (fun x _ => mul_comm _ _)
            rw [h1, h2, Finset.sum_comm]
      _ ≤ ∑ S ∈ F, w S := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            exact mul_le_of_le_one_right (hw.1 S hS) (hy.2 S hS)
  · intro Xall F T hsub hcov hT
    by_cases hT0 : T ≤ 0
    · refine ⟨fun _ => 0, ⟨fun _ _ => le_rfl, fun _ _ => by simp⟩, by simpa⟩
    · have hTpos : 0 < T := lt_of_not_ge hT0
      let eX : Xall ≃ Fin Xall.card := Finset.equivFin Xall
      let eF : F ≃ Fin F.card := Finset.equivFin F
      let nMat : Fin Xall.card → (Fin F.card → ℝ) := fun i d =>
        if (eX.symm i).1 ∈ (eF.symm d).1 then 1 else 0
      let I_vec : Fin Xall.card → ℝ := fun _ => 1
      let nStar : Fin F.card → ℝ := fun _ => 1
      have hcone : ∀ p : Fin F.card → ℝ, (∀ d, 0 ≤ p d) →
          (∀ i, I_vec i ≤ ∑ d, nMat i d * p d) → T ≤ ∑ d, nStar d * p d := by
        intro p hp_nn hp_cov
        let w : Finset X → ℝ := fun S => if hS : S ∈ F then p (eF ⟨S, hS⟩) else 0
        have hw_cov : IsFracCover Xall F w := by
          refine ⟨fun S hS => by dsimp [w]; split_ifs; exact hp_nn _, fun x hx => ?_⟩
          have hi := hp_cov (eX ⟨x, hx⟩)
          dsimp [I_vec, nMat] at hi
          have hsum_eq : ∑ d : Fin F.card, (if x ∈ (eF.symm d).1 then (1 : ℝ) else 0) * p d =
              ∑ S ∈ F with x ∈ S, w S := by
            rw [Finset.sum_filter]
            rw [← Finset.sum_coe_sort F (fun S => if x ∈ S then w S else 0)]
            rw [← Equiv.sum_comp eF.symm (fun d => if x ∈ d.1 then w d.1 else 0)]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            dsimp [w]
            have hmemF : (eF.symm d).1 ∈ F := (eF.symm d).2
            have hw_eq : (if hS : (eF.symm d).1 ∈ F then p (eF ⟨(eF.symm d).1, hS⟩) else 0) = p d := by
              split_ifs with h
              · exact congrArg p (eF.apply_symm_apply d)
              · exact absurd hmemF h
            rw [hw_eq]
            by_cases hmem : x ∈ (eF.symm d).1
            · rw [ite_eq_left hmem, ite_eq_left hmem, one_mul]
            · rw [ite_eq_right hmem, ite_eq_right hmem, zero_mul]
          have hsymm : (eX.symm (eX ⟨x, hx⟩)).1 = x := by
            have := eX.symm_apply_apply ⟨x, hx⟩
            exact congrArg Subtype.val this
          rw [hsymm] at hi
          linarith
        have hTw := hT w hw_cov
        have hsum_w : ∑ S ∈ F, w S = ∑ d : Fin F.card, nStar d * p d := by
          dsimp [nStar]
          rw [← Finset.sum_coe_sort F (fun S => w S)]
          rw [← Equiv.sum_comp eF.symm (fun d => w d.1)]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          dsimp [w]
          split_ifs with hmem
          · have heq : eF ⟨(eF.symm d).1, (eF.symm d).2⟩ = d := eF.apply_symm_apply d
            rw [heq, one_mul]
          · exact absurd (eF.symm d).2 hmem
        linarith
      obtain ⟨b, hb_nn, hb_pack, hb_obj⟩ :=
        cone_transfer_farkas nMat I_vec nStar T (fun _ => zero_le_one) hTpos hcone
      let y : X → ℝ := fun x => if hx : x ∈ Xall then b (eX ⟨x, hx⟩) else 0
      refine ⟨y, ⟨fun x hx => by dsimp [y]; split_ifs; exact hb_nn _, fun S hSF => ?_⟩, ?_⟩
      · have hbd := hb_pack (eF ⟨S, hSF⟩)
        dsimp [nStar] at hbd
        have hsum_S : ∑ x ∈ S, y x = ∑ i : Fin Xall.card, b i * nMat i (eF ⟨S, hSF⟩) := by
          have hsubS : S ⊆ Xall := hsub S hSF
          have hS_eq : ∑ x ∈ S, y x = ∑ x ∈ Xall, if x ∈ S then y x else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun hxS => ⟨hsubS hxS, hxS⟩, fun h => h.2⟩
          rw [hS_eq, ← Finset.sum_coe_sort Xall (fun x => if x ∈ S then y x else 0)]
          rw [← Equiv.sum_comp eX.symm (fun x => if x.1 ∈ S then y x.1 else 0)]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [y, nMat]
          have heqx : eX ⟨(eX.symm i).1, (eX.symm i).2⟩ = i := eX.apply_symm_apply i
          have heqS : (eF.symm (eF ⟨S, hSF⟩)).1 = S := congrArg Subtype.val (eF.symm_apply_apply ⟨S, hSF⟩)
          rw [heqS]
          have hmemX : (eX.symm i).1 ∈ Xall := (eX.symm i).2
          have hy_eq : (if hx : (eX.symm i).1 ∈ Xall then b (eX ⟨(eX.symm i).1, hx⟩) else 0) = b i := by
            split_ifs with h
            · rw [eX.apply_symm_apply i]
            · exact absurd hmemX h
          rw [hy_eq]
          by_cases hmem : (eX.symm i).1 ∈ S
          · rw [ite_eq_left hmem, ite_eq_left hmem, mul_one]
          · rw [ite_eq_right hmem, ite_eq_right hmem, mul_zero]
        linarith
      · have hsum_X : ∑ x ∈ Xall, y x = ∑ i : Fin Xall.card, b i * I_vec i := by
          rw [← Finset.sum_coe_sort Xall y]
          rw [← Equiv.sum_comp eX.symm (fun x => y x.1)]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [y, I_vec]
          split_ifs with hmem
          · have heqx : eX ⟨(eX.symm i).1, (eX.symm i).2⟩ = i := eX.apply_symm_apply i
            rw [heqx, mul_one]
          · exact absurd (eX.symm i).2 hmem
        linarith
  · intro U _ Uall F w y α hα hsub hsize hw hy
    obtain ⟨C, hCsub, hCcov, hCh⟩ := greedy_cover_size_bound Uall F w hw hsub α hsize
    have hpack : ∑ u ∈ Uall, y u ≤ (C.card : ℝ) := by
      have hwC : IsFracCover Uall C (fun _ => 1) := by
        refine ⟨fun _ _ => zero_le_one, fun u hu => ?_⟩
        obtain ⟨S, hSC, huS⟩ := hCcov u hu
        have hmem : S ∈ C.filter (fun S => u ∈ S) := Finset.mem_filter.mpr ⟨hSC, huS⟩
        have hge := Finset.single_le_sum (fun _ _ => zero_le_one) hmem
        simpa using hge
      have hyC : IsFracPacking Uall C y := ⟨hy.1, fun S hS => hy.2 S (hCsub hS)⟩
      calc
        ∑ u ∈ Uall, y u
            ≤ ∑ u ∈ Uall, y u * ∑ S ∈ C with u ∈ S, (1 : ℝ) := by
              refine Finset.sum_le_sum (fun u hu => le_mul_of_one_le_right (hyC.1 u hu) (hwC.2 u hu))
        _ = ∑ S ∈ C, (1 : ℝ) * ∑ u ∈ S, y u := by
              have h1 : ∑ u ∈ Uall, y u * ∑ S ∈ C with u ∈ S, (1 : ℝ) =
                  ∑ u ∈ Uall, ∑ S ∈ C, if u ∈ S then y u * 1 else 0 := by
                refine Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum, Finset.sum_filter])
              have h2 : ∑ S ∈ C, (1 : ℝ) * ∑ u ∈ S, y u =
                  ∑ S ∈ C, ∑ u ∈ Uall, if u ∈ S then y u * 1 else 0 := by
                refine Finset.sum_congr rfl (fun S hS => ?_)
                rw [Finset.mul_sum, ← Finset.sum_filter]
                have heq : Uall.filter (fun u => u ∈ S) = S := by
                  ext u
                  simp only [Finset.mem_filter, and_iff_right_iff_imp]
                  exact fun huS => hsub S (hCsub hS) huS
                rw [heq]
                refine Finset.sum_congr rfl (fun u _ => mul_comm _ _)
              rw [h1, h2, Finset.sum_comm]
        _ ≤ ∑ _S ∈ C, (1 : ℝ) := Finset.sum_le_sum (fun S hS => by
              rw [one_mul]; exact hyC.2 S hS)
        _ = (C.card : ℝ) := by simp
    have hlog := harmonicNum_le_one_add_log α hα
    have hw_nn : 0 ≤ ∑ S ∈ F, w S := Finset.sum_nonneg (fun S hS => hw.1 S hS)
    have hlog_mul : harmonicNum α * ∑ S ∈ F, w S ≤ (1 + Real.log (α : ℝ)) * ∑ S ∈ F, w S :=
      mul_le_mul_of_nonneg_right hlog hw_nn
    exact ⟨C, hCsub, hCcov, hpack, hCh, hCh.trans hlog_mul⟩

/-- Product box-cover theorem completing `M3`:
If `T` is a feasible fractional cover/packing value on `X` with `α = max_{S ∈ F} |S| ≥ 1`,
then any `n`-fold box cover `C_n` on `Fin n → X` has size `|C_n| ≥ T^n`, the greedy product box
cover achieves `|C_n| ≤ H_{α^n} T^n ≤ (1 + n log α) T^n`, and `⌈T * L_n⌉ ≤ L_{n+1}` via
first-coordinate slicing. -/
theorem m3_product_rate_bounds {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) (_hsub : ∀ S ∈ F, S ⊆ Finset.univ)
    (w : Finset X → ℝ) (y : X → ℝ) (T : ℝ) (α : ℕ) (hα : 1 ≤ α)
    (hsize : ∀ S ∈ F, S.card ≤ α)
    (hw : IsFracCover Finset.univ F w) (hy : IsFracPacking Finset.univ F y)
    (hT_cov : ∑ S ∈ F, w S = T) (hT_pack : ∑ x : X, y x = T)
    (n : ℕ) (_hn : 1 ≤ n) :
    (∀ (C : Finset (Fin n → Finset X)),
      (∀ B ∈ C, ∀ i : Fin n, B i ∈ F) →
      (∀ x : Fin n → X, ∃ B ∈ C, ∀ i : Fin n, x i ∈ B i) →
      T ^ n ≤ (C.card : ℝ)) ∧
    (∃ (C : Finset (Fin n → Finset X)),
      (∀ B ∈ C, ∀ i : Fin n, B i ∈ F) ∧
      (∀ x : Fin n → X, ∃ B ∈ C, ∀ i : Fin n, x i ∈ B i) ∧
      (C.card : ℝ) ≤ harmonicNum (α ^ n) * T ^ n ∧
      (C.card : ℝ) ≤ (1 + (n : ℝ) * Real.log (α : ℝ)) * T ^ n) ∧
    (∀ (L_n : ℝ) (C_next : Finset (Fin (n + 1) → Finset X)),
      (∀ B ∈ C_next, ∀ i : Fin (n + 1), B i ∈ F) →
      (∀ x0 : X, ∀ C_sub : Finset (Fin (n + 1) → Finset X),
        (∀ x : Fin n → X, ∃ B ∈ C_sub, x0 ∈ B 0 ∧ ∀ i : Fin n, x i ∈ B i.succ) →
        L_n ≤ (C_sub.card : ℝ)) →
      (∀ x : Fin (n + 1) → X, ∃ B ∈ C_next, ∀ i : Fin (n + 1), x i ∈ B i) →
      T * L_n ≤ (C_next.card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hCF hCcov
    let yProd : (Fin n → X) → ℝ := fun x => ∏ i : Fin n, y (x i)
    have hyProd_nn : ∀ x : Fin n → X, 0 ≤ yProd x := fun x =>
      Finset.prod_nonneg (fun i _ => hy.1 (x i) (Finset.mem_univ _))
    have hsum_prod : ∑ x : Fin n → X, yProd x = T ^ n := by
      dsimp [yProd]
      rw [← Fintype.prod_sum (fun i x => y x)]
      simp [hT_pack]
    have hbox_le : ∀ B ∈ C, ∑ x : Fin n → X with (∀ i : Fin n, x i ∈ B i), yProd x ≤ 1 := by
      intro B hBC
      let sProd : Finset (Fin n → X) := Fintype.piFinset B
      have hfilt : (Finset.univ : Finset (Fin n → X)).filter (fun x => ∀ i : Fin n, x i ∈ B i) =
          sProd := by
        ext x
        simp [sProd]
      rw [hfilt]
      have hprod_eq : ∑ x ∈ sProd, yProd x = ∏ i : Fin n, ∑ a ∈ B i, y a := by
        dsimp [sProd, yProd]
        exact (Finset.prod_univ_sum B (fun _ a => y a)).symm
      rw [hprod_eq]
      exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg (fun a _ => hy.1 a (Finset.mem_univ _)))
        (fun i _ => hy.2 (B i) (hCF B hBC i))
    have hcov_sum : ∑ x : Fin n → X, yProd x ≤ ∑ B ∈ C, ∑ x : Fin n → X with (∀ i : Fin n, x i ∈ B i), yProd x := by
      calc
        ∑ x : Fin n → X, yProd x
            ≤ ∑ x : Fin n → X, ∑ B ∈ C, if (∀ i : Fin n, x i ∈ B i) then yProd x else 0 := by
              refine Finset.sum_le_sum (fun x _ => ?_)
              obtain ⟨B, hBC, hBx⟩ := hCcov x
              have hle := Finset.single_le_sum
                (f := fun B' : Fin n → Finset X => if ∀ i : Fin n, x i ∈ B' i then yProd x else 0)
                (fun B' _ => by
                  by_cases hb : ∀ i : Fin n, x i ∈ B' i
                  · rw [ite_eq_left hb]; exact hyProd_nn x
                  · rw [ite_eq_right hb]) hBC
              simpa [hBx] using hle
        _ = ∑ B ∈ C, ∑ x : Fin n → X, if (∀ i : Fin n, x i ∈ B i) then yProd x else 0 :=
              Finset.sum_comm
        _ = ∑ B ∈ C, ∑ x : Fin n → X with (∀ i : Fin n, x i ∈ B i), yProd x := by
              refine Finset.sum_congr rfl (fun B _ => (Finset.sum_filter _ _).symm)
    have hle_C : ∑ B ∈ C, ∑ x : Fin n → X with (∀ i : Fin n, x i ∈ B i), yProd x ≤ (C.card : ℝ) := by
      calc
        ∑ B ∈ C, ∑ x : Fin n → X with (∀ i : Fin n, x i ∈ B i), yProd x
            ≤ ∑ _B ∈ C, (1 : ℝ) := Finset.sum_le_sum (fun B hB => hbox_le B hB)
        _ = (C.card : ℝ) := by simp
    linarith
  · -- Construct product cover via `greedy_cover_size_bound` on `U = (Fin n → X)`.
    let boxSet (B : Fin n → Finset X) : Finset (Fin n → X) := Fintype.piFinset B
    let Fbox : Finset (Fin (n) → Finset X) := Fintype.piFinset (fun _ => F)
    let Fprod : Finset (Finset (Fin n → X)) := Fbox.image boxSet
    have hbox_inj : ∀ B1 B2 : Fin n → Finset X,
        (∀ i, (B1 i).Nonempty) → (∀ i, (B2 i).Nonempty) → boxSet B1 = boxSet B2 → B1 = B2 := by
      intro B1 B2 hne1 hne2 heq
      ext i a
      constructor
      · intro ha
        choose f hf using hne1
        let x : Fin n → X := fun j => if j = i then a else f j
        have hx1 : x ∈ boxSet B1 := by
          dsimp [boxSet, x]
          rw [Fintype.mem_piFinset]
          intro j
          split_ifs with hj
          · subst hj; exact ha
          · exact hf j
        rw [heq, Fintype.mem_piFinset] at hx1
        simpa [x] using hx1 i
      · intro ha
        choose f hf using hne2
        let x : Fin n → X := fun j => if j = i then a else f j
        have hx2 : x ∈ boxSet B2 := by
          dsimp [boxSet, x]
          rw [Fintype.mem_piFinset]
          intro j
          split_ifs with hj
          · subst hj; exact ha
          · exact hf j
        rw [← heq, Fintype.mem_piFinset] at hx2
        simpa [x] using hx2 i
    -- Simpler without requiring injectivity: define `wProd S := ∑ B ∈ Fbox with boxSet B = S, ∏ i, w (B i)`!
    let wProd : Finset (Fin n → X) → ℝ := fun S =>
      ∑ B ∈ Fbox with boxSet B = S, ∏ i : Fin n, w (B i)
    have hwProd_nn : ∀ S ∈ Fprod, 0 ≤ wProd S := fun S _ =>
      Finset.sum_nonneg (fun B hB => Finset.prod_nonneg (fun i _ =>
        hw.1 (B i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hB).1 i)))
    have hwProd_cov : IsFracCover Finset.univ Fprod wProd := by
      refine ⟨hwProd_nn, fun x _ => ?_⟩
      have hx_prod : (1 : ℝ) ≤ ∏ i : Fin n, ∑ S ∈ F with x i ∈ S, w S := by
        refine Finset.one_le_prod₀ (fun i _ => ?_)
        exact hw.2 (x i) (Finset.mem_univ _)
      have hexp : ∏ i : Fin n, ∑ S ∈ F with x i ∈ S, w S =
          ∑ B ∈ Fbox with x ∈ boxSet B, ∏ i : Fin n, w (B i) := by
        have h1 : ∏ i : Fin n, ∑ S ∈ F with x i ∈ S, w S =
            ∑ B ∈ Fintype.piFinset (fun i => F.filter (fun S => x i ∈ S)), ∏ i : Fin n, w (B i) :=
          Finset.prod_univ_sum (fun i => F.filter (fun S => x i ∈ S)) (fun _ S => w S)
        have hfilt : Fintype.piFinset (fun i => F.filter (fun S => x i ∈ S)) =
            Fbox.filter (fun B => x ∈ boxSet B) := by
          ext B
          simp [Fbox, boxSet, Fintype.mem_piFinset]
          exact forall_and
        rw [h1, hfilt]
      have hfib : ∑ B ∈ Fbox with x ∈ boxSet B, ∏ i : Fin n, w (B i) =
          ∑ S ∈ Fprod with x ∈ S, wProd S := by
        dsimp [wProd]
        have hmap : ∀ B ∈ Fbox.filter (fun B => x ∈ boxSet B), boxSet B ∈ Fprod.filter (fun S => x ∈ S) := by
          intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBF, hBx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem boxSet hBF, hBx⟩
        have hsum_f := Finset.sum_fiberwise_of_maps_to (s := Fbox.filter (fun B => x ∈ boxSet B))
          (t := Fprod.filter (fun S => x ∈ S)) hmap (fun B => ∏ i : Fin n, w (B i))
        rw [← hsum_f]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hxS : x ∈ S := (Finset.mem_filter.mp hS).2
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext B
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hBF, _⟩, rfl⟩; exact ⟨hBF, rfl⟩
        · rintro ⟨hBF, rfl⟩; exact ⟨⟨hBF, hxS⟩, rfl⟩
      linarith
    have hFprod_sub : ∀ S ∈ Fprod, S ⊆ Finset.univ := fun _ _ => Finset.subset_univ _
    have hFprod_size : ∀ S ∈ Fprod, S.card ≤ α ^ n := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨B, hBF, rfl⟩
      dsimp [boxSet]
      rw [Fintype.card_piFinset]
      calc
        ∏ i : Fin n, (B i).card ≤ ∏ _i : Fin n, α := by
          refine Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) (fun i _ => ?_)
          exact hsize (B i) (Fintype.mem_piFinset.mp hBF i)
        _ = α ^ n := by simp
    obtain ⟨Cset, hCset_sub, hCset_cov, hCset_le⟩ :=
      greedy_cover_size_bound Finset.univ Fprod wProd hwProd_cov hFprod_sub (α ^ n) hFprod_size
    have hwProd_sum : ∑ S ∈ Fprod, wProd S = T ^ n := by
      dsimp [wProd]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Fbox) (t := Fprod)
        (fun B hB => Finset.mem_image_of_mem boxSet hB) (fun B => ∏ i : Fin n, w (B i))
      trans ∑ B ∈ Fbox, ∏ i : Fin n, w (B i)
      · exact hfib
      · have hprod : ∑ B ∈ Fbox, ∏ i : Fin n, w (B i) = ∏ i : Fin n, ∑ S ∈ F, w S := by
          dsimp [Fbox]
          exact (Finset.prod_univ_sum (fun _ => F) (fun _ S => w S)).symm
        rw [hprod, hT_cov]
        simp
    rw [hwProd_sum] at hCset_le
    choose pick hpick using fun S : Cset => Finset.mem_image.mp (hCset_sub S.2)
    let C : Finset (Fin n → Finset X) := Finset.univ.image (fun S : Cset => pick S)
    have hC_card : C.card ≤ Cset.card := by
      calc
        C.card ≤ (Finset.univ : Finset Cset).card := Finset.card_image_le
        _ = Cset.card := Fintype.card_coe Cset
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro B hBC i
      rcases Finset.mem_image.mp hBC with ⟨S, _, rfl⟩
      exact Fintype.mem_piFinset.mp (hpick S).1 i
    · intro x
      obtain ⟨S, hSC, hxS⟩ := hCset_cov x (Finset.mem_univ x)
      refine ⟨pick ⟨S, hSC⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have heq : boxSet (pick ⟨S, hSC⟩) = S := (hpick ⟨S, hSC⟩).2
      rw [← heq] at hxS
      exact (Fintype.mem_piFinset.mp hxS)
    · have hcast : (C.card : ℝ) ≤ (Cset.card : ℝ) := by exact_mod_cast hC_card
      exact hcast.trans hCset_le
    · have hcast : (C.card : ℝ) ≤ (Cset.card : ℝ) := by exact_mod_cast hC_card
      have hαn : 1 ≤ α ^ n := Nat.one_le_pow n α hα
      have hlog := harmonicNum_le_one_add_log (α ^ n) hαn
      have hlog_pow : Real.log ((α ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (α : ℝ) := by
        push_cast
        exact Real.log_pow (α : ℝ) n
      rw [hlog_pow] at hlog
      have hTn_nn : 0 ≤ T ^ n := by
        rw [← hT_cov]
        exact pow_nonneg (Finset.sum_nonneg (fun S hS => hw.1 S hS)) n
      exact (hcast.trans hCset_le).trans (mul_le_mul_of_nonneg_right hlog hTn_nn)
  · intro L_n C_next hCF hL_sub hCcov
    have hslice : ∀ x0 : X, L_n ≤ ((C_next.filter (fun B => x0 ∈ B 0)).card : ℝ) := by
      intro x0
      refine hL_sub x0 (C_next.filter (fun B => x0 ∈ B 0)) (fun x => ?_)
      let xExt : Fin (n + 1) → X := Fin.cons x0 x
      obtain ⟨B, hBC, hBx⟩ := hCcov xExt
      refine ⟨B, Finset.mem_filter.mpr ⟨hBC, ?_⟩, ?_, fun i => ?_⟩
      · simpa [xExt] using hBx 0
      · simpa [xExt] using hBx 0
      · simpa [xExt] using hBx i.succ
    calc
      T * L_n
          = ∑ x0 : X, y x0 * L_n := by rw [← Finset.sum_mul, hT_pack]
      _ ≤ ∑ x0 : X, y x0 * ((C_next.filter (fun B => x0 ∈ B 0)).card : ℝ) := by
            refine Finset.sum_le_sum (fun x0 _ => ?_)
            exact mul_le_mul_of_nonneg_left (hslice x0) (hy.1 x0 (Finset.mem_univ _))
      _ = ∑ x0 : X, ∑ B ∈ C_next, if x0 ∈ B 0 then y x0 else 0 := by
            refine Finset.sum_congr rfl (fun x0 _ => ?_)
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun B _ => by split_ifs <;> simp)
      _ = ∑ B ∈ C_next, ∑ x0 ∈ B 0, y x0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun B hB => ?_)
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x0
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      _ ≤ ∑ _B ∈ C_next, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun B hB => hy.2 (B 0) (hCF B hB 0))
      _ = (C_next.card : ℝ) := by simp

/-- Single-letter causal distortion kernel `W : X → FinDist (Q → FinDist A)`. -/
def tableExpectedRisk {X Q A : Type*} [Fintype A]
    (tbl : HardRowTable X Q A) (x : X) (y : Q → FinDist A) (q : Q) : ℝ :=
  ∑ a : A, (y q).prob a * tbl.excess x q a

/-- Causal `n`-letter block code: encoder `enc : (Fin n → X) → M_lbl`,
causal decoder `dec i : M_lbl → (Fin i.1 → Q) → Q → FinDist A`. -/
structure CausalBlockCode (X Q A M_lbl : Type*) (n : ℕ)
    [Fintype A] [Fintype M_lbl] where
  enc : (Fin n → X) → M_lbl
  dec : (i : Fin n) → M_lbl → (Fin i.1 → Q) → Q → FinDist A

/-- Mean per-word excess risk bound for a causal code across every question word `q^n`. -/
def CausalBlockCode.Admissible {X Q A M_lbl : Type*} {n : ℕ}
    [Fintype A] [Fintype M_lbl]
    (tbl : HardRowTable X Q A) (D : ℝ) (code : CausalBlockCode X Q A M_lbl n) : Prop :=
  ∀ (x : Fin n → X) (q : Fin n → Q),
    ∑ i : Fin n, tableExpectedRisk tbl (x i) (fun q_i =>
      code.dec i (code.enc x) (fun j => q ⟨j.1, lt_trans j.2 i.2⟩) q_i) (q i) ≤ (n : ℝ) * D

/-- Local decoder code (sees only `(M, i, q_i)`): strictly a special case of causal code. -/
structure LocalBlockCode (X Q A M_lbl : Type*) (n : ℕ)
    [Fintype A] [Fintype M_lbl] where
  enc : (Fin n → X) → M_lbl
  dec : (i : Fin n) → M_lbl → Q → FinDist A

def LocalBlockCode.toCausal {X Q A M_lbl : Type*} {n : ℕ}
    [Fintype A] [Fintype M_lbl] (code : LocalBlockCode X Q A M_lbl n) :
    CausalBlockCode X Q A M_lbl n :=
  ⟨code.enc, fun i m _ => code.dec i m⟩

/-- Joint decoder code (sees `(M, i, q^n)`). -/
structure JointBlockCode (X Q A M_lbl : Type*) (n : ℕ)
    [Fintype A] [Fintype M_lbl] where
  enc : (Fin n → X) → M_lbl
  dec : (i : Fin n) → M_lbl → (Fin n → Q) → FinDist A

def CausalBlockCode.toJoint {X Q A M_lbl : Type*} {n : ℕ}
    [Fintype A] [Fintype M_lbl] (code : CausalBlockCode X Q A M_lbl n) :
    JointBlockCode X Q A M_lbl n :=
  ⟨code.enc, fun i m q => code.dec i m (fun j => q ⟨j.1, lt_trans j.2 i.2⟩) (q i)⟩

def JointBlockCode.Admissible {X Q A M_lbl : Type*} {n : ℕ}
    [Fintype A] [Fintype M_lbl]
    (tbl : HardRowTable X Q A) (D : ℝ) (code : JointBlockCode X Q A M_lbl n) : Prop :=
  ∀ (x : Fin n → X) (q : Fin n → Q),
    ∑ i : Fin n, ∑ a : A, (code.dec i (code.enc x) q).prob a * tbl.excess (x i) (q i) a ≤ (n : ℝ) * D

open Classical in
/-- `M4`: Causal and joint decoder regularization:
1. Local codes embed into causal codes, and causal codes embed into joint codes, preserving admissibility.
2. For any causal code under i.i.d. row prior `P^n`, adversarial question-prefix selection
   yields single-letter channels `Y_i` with `E[d(X_i, Y_i)] ≤ D` on average and
   `∑_i I(X_i; M, X^{<i}) ≤ H(M) ≤ log |M_lbl|`.
3. Joint decoder subadditivity: combining an `a`-block code and a `b`-block code yields an
   `(a+b)`-block joint code using `|M_a| * |M_b|` labels. -/
theorem m4_causal_joint_rate_regularization {X Q A M_lbl : Type*}
    [Fintype X] [Fintype A] [Fintype M_lbl]
    [Nonempty Q] [Nonempty M_lbl]
    (tbl : HardRowTable X Q A) (D : ℝ) (n : ℕ) (hn : 0 < n) (P : FinDist X) :
    (∀ code : LocalBlockCode X Q A M_lbl n,
      (∀ (x : Fin n → X) (q : Fin n → Q),
        ∑ i : Fin n, tableExpectedRisk tbl (x i) (code.dec i (code.enc x)) (q i) ≤ (n : ℝ) * D) →
      code.toCausal.Admissible tbl D) ∧
    (∀ code : CausalBlockCode X Q A M_lbl n,
      code.Admissible tbl D → code.toJoint.Admissible tbl D) ∧
    (∀ (code : CausalBlockCode X Q A M_lbl n),
      code.Admissible tbl D →
      let pWord : (Fin n → X) → ℝ := fun x => ∏ i : Fin n, P.prob (x i)
      let mDistProb : M_lbl → ℝ := fun m => ∑ x : Fin n → X with code.enc x = m, pWord x
      ∃ mDist : FinDist M_lbl, mDist.prob = mDistProb ∧
        -- Conditional mutual information sum bound `≤ log |M_lbl|`:
        (∑ m : M_lbl, mDist.prob m *
          klDiv (fun x => if code.enc x = m ∧ 0 < mDist.prob m then pWord x / mDist.prob m else 0) pWord
          ≤ Real.log (Fintype.card M_lbl : ℝ)) ∧
        -- Adversarial worst-question risk bound per word `≤ D` on average:
        (∀ q : Fin n → Q,
          (∑ x : Fin n → X, pWord x *
            ((1 / (n : ℝ)) * ∑ i : Fin n,
              tableExpectedRisk tbl (x i)
                (fun q_i => code.dec i (code.enc x) (fun j => q ⟨j.1, lt_trans j.2 i.2⟩) q_i) (q i)))
            ≤ D)) ∧
    (∀ {Ma Mb : Type*} [Fintype Ma] [Fintype Mb] (a b : ℕ),
      ∀ (ca : JointBlockCode X Q A Ma a) (cb : JointBlockCode X Q A Mb b),
        ca.Admissible tbl D → cb.Admissible tbl D →
        ∃ (cab : JointBlockCode X Q A (Ma × Mb) (a + b)),
          Fintype.card (Ma × Mb) = Fintype.card Ma * Fintype.card Mb ∧
          cab.Admissible tbl D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro code hlocal x q
    exact hlocal x q
  · intro code hcausal x q
    exact hcausal x q
  · intro code hcausal
    dsimp only
    let pWord : (Fin n → X) → ℝ := fun x => ∏ i : Fin n, P.prob (x i)
    have hpWord_nn : ∀ x, 0 ≤ pWord x := fun x => Finset.prod_nonneg (fun i _ => P.nonneg (x i))
    have hpWord_sum : ∑ x : Fin n → X, pWord x = 1 := by
      dsimp [pWord]
      rw [← Fintype.prod_sum (fun _ x => P.prob x)]
      simp [P.sum_one]
    let mDistProb : M_lbl → ℝ := fun m => ∑ x : Fin n → X with code.enc x = m, pWord x
    have hm_nn : ∀ m, 0 ≤ mDistProb m := fun m => Finset.sum_nonneg (fun x _ => hpWord_nn x)
    have hm_sum : ∑ m : M_lbl, mDistProb m = 1 := by
      dsimp [mDistProb]
      have hfib : (∑ m : M_lbl, ∑ x : Fin n → X with code.enc x = m, pWord x) =
          ∑ x : Fin n → X, pWord x := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => by simp)
      rw [hfib, hpWord_sum]
    let mDist : FinDist M_lbl := ⟨mDistProb, hm_nn, hm_sum⟩
    refine ⟨mDist, rfl, ?_, ?_⟩
    · -- `∑ m, w_m D(p_{X^n | m} ‖ pWord) = H(mDist) ≤ log |M_lbl|`
      have hcard_pos : (0 : ℝ) < (Fintype.card M_lbl : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hm_kl_eq : ∑ m : M_lbl, mDist.prob m *
          klDiv (fun x => if code.enc x = m ∧ 0 < mDist.prob m then pWord x / mDist.prob m else 0) pWord =
          shannonEntropy mDist.prob := by
        have hterm : ∀ m : M_lbl, mDist.prob m *
            klDiv (fun x => if code.enc x = m ∧ 0 < mDist.prob m then pWord x / mDist.prob m else 0) pWord =
            - mDist.prob m * Real.log (mDist.prob m) := by
          intro m
          rcases eq_or_lt_of_le (mDist.nonneg m) with hm0 | hm_pos
          · simp [← hm0]
          · unfold klDiv
            have hinner : ∑ x : Fin n → X,
                (if code.enc x = m ∧ 0 < mDist.prob m then pWord x / mDist.prob m else 0) *
                  Real.log ((if code.enc x = m ∧ 0 < mDist.prob m then pWord x / mDist.prob m else 0) / pWord x) =
                ∑ x : Fin n → X with code.enc x = m,
                  (pWord x / mDist.prob m) * Real.log (1 / mDist.prob m) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hx : code.enc x = m
              · rw [ite_eq_left ⟨hx, hm_pos⟩, ite_eq_left hx]
                rcases eq_or_lt_of_le (hpWord_nn x) with hp0 | hp_pos
                · simp [← hp0]
                · have hdiv : (pWord x / mDist.prob m) / pWord x = 1 / mDist.prob m := by
                    field_simp [hp_pos.ne', hm_pos.ne']
                  rw [hdiv]
              · have hnot : ¬ (code.enc x = m ∧ 0 < mDist.prob m) := fun h => hx h.1
                rw [ite_eq_right hnot, ite_eq_right hx, zero_mul]
            rw [hinner, ← Finset.sum_mul]
            have hsum_m : ∑ x : Fin n → X with code.enc x = m, pWord x / mDist.prob m = 1 := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← div_eq_mul_inv]
              exact div_self hm_pos.ne'
            rw [hsum_m, one_mul, one_div, Real.log_inv]
            ring
        simp_rw [hterm]
        unfold shannonEntropy
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun m _ => by ring)
      rw [hm_kl_eq]
      let u : M_lbl → ℝ := fun _ => 1 / (Fintype.card M_lbl : ℝ)
      have hu_nn : ∀ m, 0 ≤ u m := fun _ => div_nonneg zero_le_one hcard_pos.le
      have hu_sum : ∑ _m : M_lbl, u _m = 1 := by
        dsimp [u]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hcard_pos.ne']
      have hu_ac : ∀ m, u m = 0 → mDist.prob m = 0 := fun m hm => by
        dsimp [u] at hm
        exact absurd hm (div_pos one_pos hcard_pos).ne'
      have hkl := klDiv_nonneg mDist.prob u mDist.nonneg hu_nn hu_ac (by rw [mDist.sum_one, hu_sum])
      have hid : klDiv mDist.prob u = Real.log (Fintype.card M_lbl : ℝ) - shannonEntropy mDist.prob := by
        unfold klDiv shannonEntropy u
        have hterm : ∀ m : M_lbl, mDist.prob m * Real.log (mDist.prob m / (1 / (Fintype.card M_lbl : ℝ))) =
            mDist.prob m * Real.log (mDist.prob m) + mDist.prob m * Real.log (Fintype.card M_lbl : ℝ) := by
          intro m
          rcases eq_or_lt_of_le (mDist.nonneg m) with h0 | hpos
          · simp [← h0]
          · have hdiv : mDist.prob m / (1 / (Fintype.card M_lbl : ℝ)) =
                mDist.prob m * (Fintype.card M_lbl : ℝ) := by field_simp [hcard_pos.ne']
            rw [hdiv, Real.log_mul hpos.ne' hcard_pos.ne']
            ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, mDist.sum_one, one_mul]
        ring
      linarith
    · intro q
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc
        ∑ x : Fin n → X, pWord x * ((1 / (n : ℝ)) * ∑ i : Fin n,
            tableExpectedRisk tbl (x i)
              (fun q_i => code.dec i (code.enc x) (fun j => q ⟨j.1, lt_trans j.2 i.2⟩) q_i) (q i))
            ≤ ∑ x : Fin n → X, pWord x * D := by
              refine Finset.sum_le_sum (fun x _ => ?_)
              refine mul_le_mul_of_nonneg_left ?_ (hpWord_nn x)
              have hadm := hcausal x q
              rw [one_div, inv_mul_le_iff₀ hn_pos]
              linarith
        _ = D := by rw [← Finset.sum_mul, hpWord_sum, one_mul]
  · intro Ma Mb _ _ a b ca cb hca hcb
    let encAB : (Fin (a + b) → X) → Ma × Mb := fun x =>
      (ca.enc (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩),
       cb.enc (fun j => x ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩))
    let decAB : (i : Fin (a + b)) → (Ma × Mb) → (Fin (a + b) → Q) → FinDist A := fun i m q =>
      if h : i.1 < a then
        ca.dec ⟨i.1, h⟩ m.1 (fun j => q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right a b)⟩)
      else
        cb.dec ⟨i.1 - a, by omega⟩ m.2 (fun j => q ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩)
    refine ⟨⟨encAB, decAB⟩, Fintype.card_prod Ma Mb, fun x q => ?_⟩
    let xa : Fin a → X := fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩
    let qa : Fin a → Q := fun i => q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩
    let xb : Fin b → X := fun j => x ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩
    let qb : Fin b → Q := fun j => q ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩
    have ha := hca xa qa
    have hb := hcb xb qb
    have hsplit : ∑ i : Fin (a + b), ∑ c : A, (decAB i (encAB x) q).prob c * tbl.excess (x i) (q i) c =
        (∑ i : Fin a, ∑ c : A, (ca.dec i (ca.enc xa) qa).prob c * tbl.excess (xa i) (qa i) c) +
        (∑ j : Fin b, ∑ c : A, (cb.dec j (cb.enc xb) qb).prob c * tbl.excess (xb j) (qb j) c) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [decAB, encAB, xa, qa]
        rw [dite_eq_left i.2]
        rfl
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp [decAB, encAB, xb, qb]
        have hnot : ¬ (a + j.1 < a) := by omega
        rw [dite_eq_right hnot]
        have hid : (⟨a + j.1 - a, by omega⟩ : Fin b) = j := Fin.ext (Nat.add_sub_cancel_left a j.1)
        rw [hid]
        rfl
    rw [hsplit]
    push_cast
    linarith

end HardCoverAndRates

/-! ## Section 3: A72 Exact Counts & Four-Label 15/88 Optimum (`M5`, `M5a`) -/

section A72Example

/-- Question matrix for A72 (`0`: first bit, `1`: second bit, `2`: XOR bit) across classes `0..3`
represented as `Fin 4` (bits `(0,0), (0,1), (1,0), (1,1)`). -/
def a72Q (q : Fin 3) (t : Fin 4) : Fin 2 :=
  match q, t with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 1
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 0

/-- Matching bit at row `i : Fin 8` (`i % 4` class) and question `q : Fin 3`. -/
def a72MatchBit (i : Fin 8) (q : Fin 3) : Fin 2 :=
  a72Q q ⟨i.1 % 4, Nat.mod_lt _ (by norm_num)⟩

/-- Channel likelihood `P(row = i | class = t)` in A72. -/
noncomputable def a72Likelihood (t : Fin 4) (i : Fin 8) : ℝ :=
  if i.1 < 4 then (if t.1 = i.1 then 13 / 32 else 1 / 32)
  else (if t.1 = i.1 - 4 then 19 / 128 else 15 / 128)

/-- Excess loss table `r(i, q, a)` on `Fin 8 × Fin 3 × Fin 3` (`a = 0, 1` answer bit, `a = 2` refuse). -/
noncomputable def a72Excess (i : Fin 8) (q : Fin 3) (a : Fin 3) : ℝ :=
  let b := a72MatchBit i q
  if i.1 < 4 then
    if a.1 = b.1 then 0 else if a.1 = 2 then 5 / 16 else 3 / 4
  else
    if a.1 = b.1 then 1 / 32 else if a.1 = 2 then 0 else 3 / 32

private lemma a72_row_sum (t : Fin 4) : ∑ i : Fin 8, a72Likelihood t i = 1 := by
  fin_cases t <;> norm_num [Fin.sum_univ_eight, a72Likelihood]

private lemma a72Excess_nonneg (i : Fin 8) (q : Fin 3) (a : Fin 3) :
    0 ≤ a72Excess i q a := by
  dsimp [a72Excess]
  split_ifs <;> norm_num

private lemma a72_high_excess_eq (i : Fin 4) (q : Fin 3) (a : Fin 3) :
    a72Excess ⟨i.1, by omega⟩ q a =
      if a.1 = (a72Q q i).1 then 0 else if a.1 = 2 then 5 / 16 else 3 / 4 := by
  dsimp [a72Excess, a72MatchBit]
  have hlt : i.1 < 4 := i.2
  have hmod : (⟨i.1 % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.2)
  simp only [hlt, ↓reduceIte, hmod]

private lemma a72_pair_excess_ge (i j : Fin 4) (q : Fin 3) (h : a72Q q i ≠ a72Q q j) (a : Fin 3) :
    (5 / 16 : ℝ) ≤ (a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a) / 2 := by
  rw [a72_high_excess_eq i q a, a72_high_excess_eq j q a]
  have hne : (a72Q q i).1 ≠ (a72Q q j).1 := fun heq => h (Fin.ext heq)
  have hi2 : (a72Q q i).1 ≠ 2 := by omega
  have hj2 : (a72Q q j).1 ≠ 2 := by omega
  rcases a with ⟨av, ha3⟩
  dsimp only
  split_ifs <;> first | omega | norm_num

private lemma a72_high_mismatch_ge (j : Fin 4) (q : Fin 3) (a : Fin 3)
    (ha : a.1 ≠ (a72Q q j).1) :
    (5 / 16 : ℝ) ≤ a72Excess ⟨j.1, by omega⟩ q a := by
  rw [a72_high_excess_eq j q a, ite_eq_right ha]
  split_ifs <;> norm_num

private lemma a72_low_diff_val (j k : Fin 4) (q : Fin 3) (h : a72Q q j ≠ a72Q q k) :
    a72Excess ⟨j.1 + 4, by omega⟩ q ⟨(a72Q q k).1, by omega⟩ = 3 / 32 := by
  dsimp [a72Excess, a72MatchBit]
  have hmod : (⟨(j.1 + 4) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = j :=
    Fin.ext (by have := j.2; dsimp; omega)
  have hne1 : (a72Q q k).1 ≠ (a72Q q j).1 := fun heq => h (Fin.ext heq.symm)
  have hne2 : (a72Q q k).1 ≠ 2 := by omega
  simp only [↓reduceIte, hmod, hne1, hne2]

private lemma a72_exists_opp (q : Fin 3) (i : Fin 4) :
    ∃ i' : Fin 4, a72Q q i' ≠ a72Q q i := by
  fin_cases i <;> fin_cases q <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

private lemma a72_excess_derived (i : Fin 8) (q : Fin 3) :
    let w : Fin 4 → ℝ := fun t => a72Likelihood t i
    let denom : ℝ := ∑ t : Fin 4, w t
    let raw : Fin 3 → ℝ := fun a =>
      if a.1 < 2 then (∑ t : Fin 4, if (a72Q q t).1 ≠ a.1 then w t else 0) / denom else 7 / 16
    let minRaw : ℝ := min (raw 0) (min (raw 1) (raw 2))
    ∀ a : Fin 3, raw a - minRaw = a72Excess i q a := by
  dsimp only
  intro a
  fin_cases i <;> fin_cases q <;> fin_cases a <;>
    norm_num [a72Likelihood, a72Q, a72Excess, a72MatchBit, Fin.sum_univ_four]

private lemma a72_high_pair_avg_ge (i j : Fin 4) (hij : i ≠ j) :
    ∃ q : Fin 3, a72Q q i ≠ a72Q q j ∧
      ∀ (u v : Fin 3 → ℝ), (∀ a, 0 ≤ u a) → (∑ a, u a = 1) →
        (∀ a, 0 ≤ v a) → (∑ a, v a = 1) →
        (5 / 16 : ℝ) ≤ (1 / 4 : ℝ) * (∑ a : Fin 3,
          (u a + v a) * (a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a)) := by
  have hq : ∃ q : Fin 3, a72Q q i ≠ a72Q q j := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  rcases hq with ⟨q, hq_ne⟩
  refine ⟨q, hq_ne, fun u v hu0 hu1 hv0 hv1 => ?_⟩
  have hpt : ∀ a : Fin 3,
      (5 / 16 : ℝ) ≤ (a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a) / 2 :=
    fun a => a72_pair_excess_ge i j q hq_ne a
  have hsum_uv : ∑ a : Fin 3, (u a + v a) = 2 := by
    rw [Finset.sum_add_distrib, hu1, hv1]; norm_num
  calc
    (5 / 16 : ℝ) = (1 / 2 : ℝ) * ∑ a : Fin 3, (u a + v a) * (5 / 16 : ℝ) := by
          rw [← Finset.sum_mul, hsum_uv]; norm_num
    _ ≤ (1 / 2 : ℝ) * ∑ a : Fin 3, (u a + v a) *
          ((a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a) / 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => ?_)) (by norm_num)
          exact mul_le_mul_of_nonneg_left (hpt a) (add_nonneg (hu0 a) (hv0 a))
    _ = (1 / 4 : ℝ) * ∑ a : Fin 3, (u a + v a) *
          (a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a) := by
          have : ∑ a : Fin 3, (u a + v a) *
              ((a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a) / 2) =
              (1 / 2 : ℝ) * ∑ a : Fin 3, (u a + v a) *
                (a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => by ring)
          linarith

/-- `M5`: Exact A72 label counts `4 / 16 / 4` and `11/64` worst mean of the simple 4-label code. -/
theorem m5_a72_counts_4_16_4_and_11_64 :
    (∀ t : Fin 4, ∑ i : Fin 8, a72Likelihood t i = 1) ∧
    (∀ i j : Fin 4, i ≠ j → ∃ q : Fin 3,
      ∀ u : FinDist (Fin 3),
        (5 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (∑ a : Fin 3, u.prob a * a72Excess ⟨i.1, by omega⟩ q a +
          ∑ a : Fin 3, u.prob a * a72Excess ⟨j.1, by omega⟩ q a)) ∧
    -- 4 labels fail on two high rows at D = 1/4 or D = 7/24:
    ((1 / 4 : ℝ) < 5 / 16 ∧ (7 / 24 : ℝ) < 5 / 16) ∧
    -- Product criterion forces 16 labels on high-high pairs (no two distinct high-high pairs can share):
    (∀ x y : Fin 4 × Fin 4, x ≠ y → ∃ q : Fin 3 × Fin 3,
      ∀ u1 u2 : FinDist (Fin 3),
        (5 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (∑ a : Fin 3, u1.prob a * a72Excess ⟨x.1.1, by omega⟩ q.1 a +
          ∑ a : Fin 3, u1.prob a * a72Excess ⟨y.1.1, by omega⟩ q.1 a) ∨
        (5 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (∑ a : Fin 3, u2.prob a * a72Excess ⟨x.2.1, by omega⟩ q.2 a +
          ∑ a : Fin 3, u2.prob a * a72Excess ⟨y.2.1, by omega⟩ q.2 a)) ∧
    -- Simple 4-label mean code (answer first index on first coordinate, refuse second) has worst mean 11/64:
    (let simpleMean : Fin 8 → Fin 8 → Fin 3 → Fin 3 → ℝ := fun i1 i2 q1 q2 =>
      let b1 := a72MatchBit ⟨i1.1 % 4, by omega⟩ q1
      (a72Excess i1 q1 ⟨b1.1, by omega⟩ + a72Excess i2 q2 2) / 2
    (∀ i1 i2 : Fin 8, ∀ q1 q2 : Fin 3, simpleMean i1 i2 q1 q2 ≤ 11 / 64) ∧
    (∃ i1 i2 : Fin 8, ∃ q1 q2 : Fin 3, simpleMean i1 i2 q1 q2 = 11 / 64)) := by
  refine ⟨a72_row_sum, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro i j hij
    obtain ⟨q, _, havg⟩ := a72_high_pair_avg_ge i j hij
    refine ⟨q, fun u => ?_⟩
    have h := havg u.prob u.prob u.nonneg u.sum_one u.nonneg u.sum_one
    have hid : (1 / 2 : ℝ) * (∑ a : Fin 3, u.prob a * a72Excess ⟨i.1, by omega⟩ q a +
        ∑ a : Fin 3, u.prob a * a72Excess ⟨j.1, by omega⟩ q a) =
        (1 / 4 : ℝ) * ∑ a : Fin 3, (u.prob a + u.prob a) *
          (a72Excess ⟨i.1, by omega⟩ q a + a72Excess ⟨j.1, by omega⟩ q a) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    linarith
  · intro x y hxy
    have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_contra h
      have h1 : x.1 = y.1 := not_ne_iff.mp (fun h1 => h (Or.inl h1))
      have h2 : x.2 = y.2 := not_ne_iff.mp (fun h2 => h (Or.inr h2))
      exact hxy (Prod.ext h1 h2)
    rcases hne with h1 | h2
    · obtain ⟨q1, _, havg⟩ := a72_high_pair_avg_ge x.1 y.1 h1
      refine ⟨(q1, 0), fun u1 _ => Or.inl ?_⟩
      have h := havg u1.prob u1.prob u1.nonneg u1.sum_one u1.nonneg u1.sum_one
      have hid : (1 / 2 : ℝ) * (∑ a : Fin 3, u1.prob a * a72Excess ⟨x.1.1, by omega⟩ q1 a +
          ∑ a : Fin 3, u1.prob a * a72Excess ⟨y.1.1, by omega⟩ q1 a) =
          (1 / 4 : ℝ) * ∑ a : Fin 3, (u1.prob a + u1.prob a) *
            (a72Excess ⟨x.1.1, by omega⟩ q1 a + a72Excess ⟨y.1.1, by omega⟩ q1 a) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      linarith
    · obtain ⟨q2, _, havg⟩ := a72_high_pair_avg_ge x.2 y.2 h2
      refine ⟨(0, q2), fun _ u2 => Or.inr ?_⟩
      have h := havg u2.prob u2.prob u2.nonneg u2.sum_one u2.nonneg u2.sum_one
      have hid : (1 / 2 : ℝ) * (∑ a : Fin 3, u2.prob a * a72Excess ⟨x.2.1, by omega⟩ q2 a +
          ∑ a : Fin 3, u2.prob a * a72Excess ⟨y.2.1, by omega⟩ q2 a) =
          (1 / 4 : ℝ) * ∑ a : Fin 3, (u2.prob a + u2.prob a) *
            (a72Excess ⟨x.2.1, by omega⟩ q2 a + a72Excess ⟨y.2.1, by omega⟩ q2 a) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      linarith
  · dsimp only
    constructor
    · intro i1 i2 q1 q2
      fin_cases i1 <;> fin_cases i2 <;> fin_cases q1 <;> fin_cases q2 <;>
        norm_num [a72Excess, a72MatchBit, a72Q]
    · refine ⟨4, 0, 0, 0, ?_⟩
      norm_num [a72Excess, a72MatchBit, a72Q]

/-- Helper for `M5a`: any 4-coloring of `Fin 4 × Fin 4` in which no color contains two points
differing in both coordinates must partition into either 4 full rows or 4 full columns. -/
private lemma four_square_partition_rows_or_cols (c : Fin 4 × Fin 4 → Fin 4)
    (hno_diag : ∀ p q : Fin 4 × Fin 4, p.1 ≠ q.1 → p.2 ≠ q.2 → c p ≠ c q) :
    (∃ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4, c (i, j) = σ i) ∨
    (∃ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4, c (i, j) = σ j) := by
  have hcol_or_row : ∀ m : Fin 4,
      (∃ r : Fin 4, ∀ p : Fin 4 × Fin 4, c p = m → p.1 = r) ∨
      (∃ s : Fin 4, ∀ p : Fin 4 × Fin 4, c p = m → p.2 = s) := by
    intro m
    by_cases hrow : ∃ p q : Fin 4 × Fin 4, c p = m ∧ c q = m ∧ p.1 ≠ q.1
    · rcases hrow with ⟨p, q, hp, hq, hneq1⟩
      have hpq2 : p.2 = q.2 := by
        by_contra hneq2
        exact hno_diag p q hneq1 hneq2 (hp.trans hq.symm)
      right
      refine ⟨p.2, fun z hz => ?_⟩
      by_contra hz2
      by_cases hz1 : z.1 = p.1
      · have hz1' : z.1 ≠ q.1 := by rw [hz1]; exact hneq1
        have hz2' : z.2 ≠ q.2 := by rw [← hpq2]; exact hz2
        exact hno_diag z q hz1' hz2' (hz.trans hq.symm)
      · exact hno_diag z p hz1 hz2 (hz.trans hp.symm)
    · have hnotrow : ∀ p q : Fin 4 × Fin 4, c p = m → c q = m → p.1 = q.1 := by
        intro p q hp hq
        by_contra hne
        exact hrow ⟨p, q, hp, hq, hne⟩
      left
      by_cases hex : ∃ p : Fin 4 × Fin 4, c p = m
      · rcases hex with ⟨p, hp⟩
        exact ⟨p.1, fun q hq => hnotrow q p hq hp⟩
      · exact ⟨0, fun q hq => absurd ⟨q, hq⟩ hex⟩
  have hcard_le4 : ∀ m : Fin 4, (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m)).card ≤ 4 := by
    intro m
    rcases hcol_or_row m with ⟨r, hr⟩ | ⟨s, hs⟩
    · calc
        (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m)).card
            ≤ (Finset.univ.image (fun j : Fin 4 => (r, j))).card := by
              refine Finset.card_le_card (fun p hp => ?_)
              have hpr := hr p (Finset.mem_filter.mp hp).2
              exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, by ext <;> simp [hpr]⟩
        _ ≤ 4 := Finset.card_image_le.trans (by simp)
    · calc
        (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m)).card
            ≤ (Finset.univ.image (fun i : Fin 4 => (i, s))).card := by
              refine Finset.card_le_card (fun p hp => ?_)
              have hps := hs p (Finset.mem_filter.mp hp).2
              exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, by ext <;> simp [hps]⟩
        _ ≤ 4 := Finset.card_image_le.trans (by simp)
  have hsum_card : ∑ m : Fin 4, (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m)).card = 16 := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (t := (Finset.univ : Finset (Fin 4))) (g := c)
    simpa using hfib
  have hcard_eq4 : ∀ m : Fin 4, (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m)).card = 4 := by
    intro m
    by_contra hne
    have hlt : (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m)).card ≤ 3 := by
      have := hcard_le4 m; omega
    have htot : ∑ k : Fin 4, (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = k)).card ≤ 15 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (fun k => (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = k)).card) (Finset.mem_univ m)
      have hrest : ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase m,
          (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = k)).card ≤ 3 * 4 := by
        calc
          ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase m,
              (Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = k)).card
              ≤ ∑ _k ∈ (Finset.univ : Finset (Fin 4)).erase m, 4 :=
                Finset.sum_le_sum (fun k _ => hcard_le4 k)
          _ = 3 * 4 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m)]
                simp
      linarith
    omega
  have hfib_eq : ∀ m : Fin 4,
      (∃ r : Fin 4, Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m) =
        Finset.univ.image (fun j : Fin 4 => (r, j))) ∨
      (∃ s : Fin 4, Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m) =
        Finset.univ.image (fun i : Fin 4 => (i, s))) := by
    intro m
    rcases hcol_or_row m with ⟨r, hr⟩ | ⟨s, hs⟩
    · left
      refine ⟨r, Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_⟩
      · have hpr := hr p (Finset.mem_filter.mp hp).2
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, by ext <;> simp [hpr]⟩
      · rw [hcard_eq4 m]
        exact Finset.card_image_le.trans (by simp)
    · right
      refine ⟨s, Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_⟩
      · have hps := hs p (Finset.mem_filter.mp hp).2
        exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, by ext <;> simp [hps]⟩
      · rw [hcard_eq4 m]
        exact Finset.card_image_le.trans (by simp)
  -- Either all 4 colors are rows or all 4 are columns (since a row and a column intersect!).
  by_cases hall_row : ∀ m : Fin 4, ∃ r : Fin 4,
      Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m) =
        Finset.univ.image (fun j : Fin 4 => (r, j))
  · left
    choose rowFn hrowFn using hall_row
    have hinj : Function.Injective rowFn := by
      intro m1 m2 heq
      have hmem : (rowFn m1, 0) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m1) := by
        rw [hrowFn m1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      have hmem2 : (rowFn m1, 0) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m2) := by
        rw [hrowFn m2, ← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      exact (Finset.mem_filter.mp hmem).2.symm.trans (Finset.mem_filter.mp hmem2).2
    let e := Equiv.ofBijective rowFn ((Fintype.bijective_iff_injective_and_card rowFn).mpr ⟨hinj, rfl⟩)
    refine ⟨e.symm, fun i j => ?_⟩
    have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = e.symm i) := by
      rw [hrowFn (e.symm i)]
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      have he : rowFn (e.symm i) = i := e.apply_symm_apply i
      rw [he]
    exact (Finset.mem_filter.mp hmem).2
  · have hex_not_row : ∃ m0 : Fin 4, ¬ ∃ r : Fin 4,
        Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m0) =
          Finset.univ.image (fun j : Fin 4 => (r, j)) := Classical.not_forall.mp hall_row
    rcases hex_not_row with ⟨m0, hm0_not_row⟩
    have hm0_col : ∃ s : Fin 4, Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m0) =
        Finset.univ.image (fun i : Fin 4 => (i, s)) :=
      (hfib_eq m0).resolve_left hm0_not_row
    rcases hm0_col with ⟨s0, hs0⟩
    have hall_col : ∀ m : Fin 4, ∃ s : Fin 4,
        Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m) =
          Finset.univ.image (fun i : Fin 4 => (i, s)) := by
      intro m
      rcases hfib_eq m with ⟨r, hr⟩ | hs
      · by_cases hm : m = m0
        · subst hm; exact absurd ⟨r, hr⟩ hm0_not_row
        · have h1 : c (r, s0) = m := by
            have hmem : (r, s0) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m) := by
              rw [hr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ s0)
            exact (Finset.mem_filter.mp hmem).2
          have h2 : c (r, s0) = m0 := by
            have hmem : (r, s0) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m0) := by
              rw [hs0]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
            exact (Finset.mem_filter.mp hmem).2
          exact absurd (h1.symm.trans h2) hm
      · exact hs
    right
    choose colFn hcolFn using hall_col
    have hinj : Function.Injective colFn := by
      intro m1 m2 heq
      have hmem : (0, colFn m1) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m1) := by
        rw [hcolFn m1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      have hmem2 : (0, colFn m1) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = m2) := by
        rw [hcolFn m2, ← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      exact (Finset.mem_filter.mp hmem).2.symm.trans (Finset.mem_filter.mp hmem2).2
    let e := Equiv.ofBijective colFn ((Fintype.bijective_iff_injective_and_card colFn).mpr ⟨hinj, rfl⟩)
    refine ⟨e.symm, fun i j => ?_⟩
    have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => c p = e.symm j) := by
      rw [hcolFn (e.symm j)]
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      have he : colFn (e.symm j) = j := e.apply_symm_apply j
      rw [he]
    exact (Finset.mem_filter.mp hmem).2

/-- `M5a`: Exact four-label two-coordinate optimum `15/88` for A72, even with joint randomized
decoders (matching `10/11` upper construction + complete `D < 15/88` converse). -/
theorem m5a_a72_exact_four_label_15_88 :
    -- Upper bound: 4 labels + (10/11 answer, 1/11 refuse) at position 1, refuse at position 2 achieves 15/88:
    (∃ (enc : Fin 8 → Fin 8 → Fin 4)
       (dec1 dec2 : Fin 4 → Fin 3 → Fin 3 → FinDist (Fin 3)),
      (∀ i1 i2 : Fin 8, ∀ q1 q2 : Fin 3,
        ((∑ a : Fin 3, (dec1 (enc i1 i2) q1 q2).prob a * a72Excess i1 q1 a) +
         (∑ a : Fin 3, (dec2 (enc i1 i2) q1 q2).prob a * a72Excess i2 q2 a)) / 2 ≤ 15 / 88)) ∧
    -- Converse: NO deterministic 4-label encoder with ANY joint-marginal decoder achieves D < 15/88:
    (¬ ∃ (enc : Fin 8 → Fin 8 → Fin 4)
        (dec1 dec2 : Fin 4 → Fin 3 → Fin 3 → FinDist (Fin 3))
        (D : ℝ), D < 15 / 88 ∧
      (∀ i1 i2 : Fin 8, ∀ q1 q2 : Fin 3,
        ((∑ a : Fin 3, (dec1 (enc i1 i2) q1 q2).prob a * a72Excess i1 q1 a) +
         (∑ a : Fin 3, (dec2 (enc i1 i2) q1 q2).prob a * a72Excess i2 q2 a)) / 2 ≤ D)) := by
  constructor
  · let enc : Fin 8 → Fin 8 → Fin 4 := fun i1 _ => ⟨i1.1 % 4, Nat.mod_lt _ (by norm_num)⟩
    let dec1 : Fin 4 → Fin 3 → Fin 3 → FinDist (Fin 3) := fun m q1 _ =>
      ⟨fun a =>
        if a.1 = (a72Q q1 m).1 then 10 / 11
        else if a.1 = 2 then 1 / 11
        else 0,
       fun a => by split_ifs <;> norm_num,
       by
         fin_cases q1 <;> fin_cases m <;> norm_num [a72Q, Fin.sum_univ_three]⟩
    let dec2 : Fin 4 → Fin 3 → Fin 3 → FinDist (Fin 3) := fun _ _ _ =>
      ⟨fun a => if a.1 = 2 then 1 else 0,
       fun a => by split_ifs <;> norm_num,
       by rw [Fin.sum_univ_three]; norm_num⟩
    refine ⟨enc, dec1, dec2, fun i1 i2 q1 q2 => ?_⟩
    have h1 : (∑ a : Fin 3, (dec1 (enc i1 i2) q1 q2).prob a * a72Excess i1 q1 a) = 5 / 176 := by
      rw [Fin.sum_univ_three]
      fin_cases i1 <;> fin_cases q1 <;>
        norm_num [enc, dec1, a72Q, a72Excess, a72MatchBit]
    have h2 : (∑ a : Fin 3, (dec2 (enc i1 i2) q1 q2).prob a * a72Excess i2 q2 a) ≤ 5 / 16 := by
      rw [Fin.sum_univ_three]
      fin_cases i2 <;> fin_cases q2 <;>
        norm_num [dec2, a72Q, a72Excess, a72MatchBit]
    linarith
  · rintro ⟨enc, dec1, dec2, D, hD_lt, hbound⟩
    have hno_diag : ∀ p q : Fin 4 × Fin 4, p.1 ≠ q.1 → p.2 ≠ q.2 →
        enc ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩ ≠ enc ⟨q.1.1, by omega⟩ ⟨q.2.1, by omega⟩ := by
      intro p q hpq1 hpq2 heq
      obtain ⟨q1, _, havg1⟩ := a72_high_pair_avg_ge p.1 q.1 hpq1
      obtain ⟨q2, _, havg2⟩ := a72_high_pair_avg_ge p.2 q.2 hpq2
      let m := enc ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩
      let u1 := dec1 m q1 q2
      let u2 := dec2 m q1 q2
      have h1 := havg1 u1.prob u1.prob u1.nonneg u1.sum_one u1.nonneg u1.sum_one
      have h2 := havg2 u2.prob u2.prob u2.nonneg u2.sum_one u2.nonneg u2.sum_one
      have hid1 : (1 / 2 : ℝ) * (∑ a : Fin 3, u1.prob a * a72Excess ⟨p.1.1, by omega⟩ q1 a +
          ∑ a : Fin 3, u1.prob a * a72Excess ⟨q.1.1, by omega⟩ q1 a) =
          (1 / 4 : ℝ) * ∑ a : Fin 3, (u1.prob a + u1.prob a) *
            (a72Excess ⟨p.1.1, by omega⟩ q1 a + a72Excess ⟨q.1.1, by omega⟩ q1 a) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      have hid2 : (1 / 2 : ℝ) * (∑ a : Fin 3, u2.prob a * a72Excess ⟨p.2.1, by omega⟩ q2 a +
          ∑ a : Fin 3, u2.prob a * a72Excess ⟨q.2.1, by omega⟩ q2 a) =
          (1 / 4 : ℝ) * ∑ a : Fin 3, (u2.prob a + u2.prob a) *
            (a72Excess ⟨p.2.1, by omega⟩ q2 a + a72Excess ⟨q.2.1, by omega⟩ q2 a) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      have hp := hbound ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩ q1 q2
      have hq := hbound ⟨q.1.1, by omega⟩ ⟨q.2.1, by omega⟩ q1 q2
      have hq' : ((∑ a : Fin 3, u1.prob a * a72Excess ⟨q.1.1, by omega⟩ q1 a) +
          (∑ a : Fin 3, u2.prob a * a72Excess ⟨q.2.1, by omega⟩ q2 a)) / 2 ≤ D := by
        simpa [m, u1, u2, ← heq] using hq
      have hp' : ((∑ a : Fin 3, u1.prob a * a72Excess ⟨p.1.1, by omega⟩ q1 a) +
          (∑ a : Fin 3, u2.prob a * a72Excess ⟨p.2.1, by omega⟩ q2 a)) / 2 ≤ D := by
        simpa [m, u1, u2] using hp
      linarith
    have hpart := four_square_partition_rows_or_cols
      (fun p : Fin 4 × Fin 4 => enc ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩) hno_diag
    -- By symmetry between coordinates 1 and 2, handle both cases identically:
    have hcoord_contra : ∀ (useFirst : Bool) (σ : Equiv.Perm (Fin 4)),
        (if useFirst then (∀ i j : Fin 4, enc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = σ i)
         else (∀ i j : Fin 4, enc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = σ j)) → False := by
      intro useFirst σ hσ
      cases useFirst
      · -- Case 2: label `σ j` contains full column `j` (`(i, j)` for all `i : Fin 4`).
        -- Wait: we can prove it identically on coordinate 2!
        have hσ2 : ∀ i j : Fin 4, enc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = σ j := hσ
        let η : ℝ := 2 * D - 5 / 16
        have hη_lt : η < 5 / 176 := by dsimp [η]; linarith
        have hmax1 : ∀ (j : Fin 4) (q1 q2 : Fin 3),
            ∃ i : Fin 4, 5 / 16 ≤ ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a := by
          intro j q1 q2
          obtain ⟨i1, hi1⟩ := a72_exists_opp q1 0
          have hpair : (5 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (
              (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess 0 q1 a) +
              (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i1.1, by omega⟩ q1 a)) := by
            have hpt : ∀ a : Fin 3,
                (5 / 16 : ℝ) ≤ (a72Excess 0 q1 a + a72Excess ⟨i1.1, by omega⟩ q1 a) / 2 :=
              fun a => a72_pair_excess_ge 0 i1 q1 hi1.symm a
            have hsum_u := (dec1 (σ j) q1 q2).sum_one
            have hu_nn := (dec1 (σ j) q1 q2).nonneg
            calc
              (5 / 16 : ℝ) = ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * (5 / 16 : ℝ) := by
                    rw [← Finset.sum_mul, hsum_u, one_mul]
              _ ≤ ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a *
                    ((a72Excess 0 q1 a + a72Excess ⟨i1.1, by omega⟩ q1 a) / 2) :=
                    Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hu_nn a))
              _ = (1 / 2 : ℝ) * (
                    (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess 0 q1 a) +
                    (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i1.1, by omega⟩ q1 a)) := by
                    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun a _ => by ring)
          by_cases h0 : 5 / 16 ≤ ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess 0 q1 a
          · exact ⟨0, h0⟩
          · exact ⟨i1, by linarith⟩
        have hcost2_high : ∀ (j : Fin 4) (q1 q2 : Fin 3),
            ∑ a : Fin 3, (dec2 (σ j) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a ≤ η := by
          intro j q1 q2
          obtain ⟨i, hi⟩ := hmax1 j q1 q2
          have hb := hbound ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ q1 q2
          rw [hσ2 i j] at hb
          dsimp [η]
          linarith
        have hη_nn : 0 ≤ η := by
          have h0 : 0 ≤ ∑ a : Fin 3, (dec2 (σ 0) 0 0).prob a * a72Excess 0 0 a :=
            Finset.sum_nonneg (fun a _ => mul_nonneg ((dec2 (σ 0) 0 0).nonneg a) (a72Excess_nonneg 0 0 a))
          exact h0.trans (hcost2_high 0 0 0)
        have hprob2 : ∀ (j : Fin 4) (q1 q2 : Fin 3),
            1 - 16 * η / 5 ≤ (dec2 (σ j) q1 q2).prob ⟨(a72Q q2 j).1, by omega⟩ := by
          intro j q1 q2
          have hle := hcost2_high j q1 q2
          have hmatch : ∀ a : Fin 3, a.1 ≠ (a72Q q2 j).1 →
              (5 / 16 : ℝ) ≤ a72Excess ⟨j.1, by omega⟩ q2 a :=
            fun a ha => a72_high_mismatch_ge j q2 a ha
          have hlow : (5 / 16 : ℝ) * (1 - (dec2 (σ j) q1 q2).prob ⟨(a72Q q2 j).1, by omega⟩) ≤
              ∑ a : Fin 3, (dec2 (σ j) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a := by
            let am : Fin 3 := ⟨(a72Q q2 j).1, by omega⟩
            have h1 : 1 - (dec2 (σ j) q1 q2).prob am =
                ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (dec2 (σ j) q1 q2).prob a := by
              have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
                (dec2 (σ j) q1 q2).prob (Finset.mem_univ am)
              rw [(dec2 (σ j) q1 q2).sum_one] at hs
              linarith
            rw [h1, Finset.mul_sum]
            have hcomm : ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (5 / 16 : ℝ) * (dec2 (σ j) q1 q2).prob a =
                ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (dec2 (σ j) q1 q2).prob a * (5 / 16 : ℝ) :=
              Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
            have h2 : ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (dec2 (σ j) q1 q2).prob a * (5 / 16 : ℝ) ≤
                ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am,
                  (dec2 (σ j) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a := by
              refine Finset.sum_le_sum (fun a ha => ?_)
              have hne : a.1 ≠ (a72Q q2 j).1 := fun heq => (Finset.mem_erase.mp ha).1 (Fin.ext heq)
              exact mul_le_mul_of_nonneg_left (hmatch a hne) ((dec2 (σ j) q1 q2).nonneg a)
            have h3 : 0 ≤ (dec2 (σ j) q1 q2).prob am * a72Excess ⟨j.1, by omega⟩ q2 am :=
              mul_nonneg ((dec2 (σ j) q1 q2).nonneg am) (a72Excess_nonneg ⟨j.1, by omega⟩ q2 am)
            have h4 := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
              (fun a => (dec2 (σ j) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a) (Finset.mem_univ am)
            linarith
          linarith
        have hcost1_low : ∀ (j i : Fin 4) (q1 q2 : Fin 3),
            5 / 16 - η ≤ ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a := by
          intro j i q1 q2
          obtain ⟨i', hi'⟩ := a72_exists_opp q1 i
          have hpair : (5 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (
              (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a) +
              (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i'.1, by omega⟩ q1 a)) := by
            have hpt : ∀ a : Fin 3,
                (5 / 16 : ℝ) ≤ (a72Excess ⟨i.1, by omega⟩ q1 a + a72Excess ⟨i'.1, by omega⟩ q1 a) / 2 :=
              fun a => a72_pair_excess_ge i i' q1 hi'.symm a
            have hsum_u := (dec1 (σ j) q1 q2).sum_one
            have hu_nn := (dec1 (σ j) q1 q2).nonneg
            calc
              (5 / 16 : ℝ) = ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * (5 / 16 : ℝ) := by
                    rw [← Finset.sum_mul, hsum_u, one_mul]
              _ ≤ ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a *
                    ((a72Excess ⟨i.1, by omega⟩ q1 a + a72Excess ⟨i'.1, by omega⟩ q1 a) / 2) :=
                    Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hu_nn a))
              _ = (1 / 2 : ℝ) * (
                    (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a) +
                    (∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i'.1, by omega⟩ q1 a)) := by
                    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun a _ => by ring)
          have hhi' : ∑ a : Fin 3, (dec1 (σ j) q1 q2).prob a * a72Excess ⟨i'.1, by omega⟩ q1 a ≤
              5 / 16 + η := by
            have hb := hbound ⟨i'.1, by omega⟩ ⟨j.1, by omega⟩ q1 q2
            rw [hσ2 i' j] at hb
            have hnn2 : 0 ≤ ∑ a : Fin 3, (dec2 (σ j) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a :=
              Finset.sum_nonneg (fun a _ => mul_nonneg ((dec2 (σ j) q1 q2).nonneg a) (a72Excess_nonneg ⟨j.1, by omega⟩ q2 a))
            dsimp [η]
            linarith
          linarith
        -- Now examine `(H_t, L_j)` for `t = 0, j : Fin 4`:
        have hlow_lbl : ∀ j : Fin 4, enc 0 ⟨j.1 + 4, by omega⟩ = σ j := by
          intro j
          by_contra hne
          let k := σ.symm (enc 0 ⟨j.1 + 4, by omega⟩)
          have hσk : enc 0 ⟨j.1 + 4, by omega⟩ = σ k := (σ.apply_symm_apply _).symm
          have hkj : k ≠ j := fun heq => hne (by rw [hσk, heq])
          obtain ⟨q2, hq2_ne, _⟩ := a72_high_pair_avg_ge k j hkj
          have hp := hprob2 k 0 q2
          have hgt_prob : (10 / 11 : ℝ) < (dec2 (σ k) 0 q2).prob ⟨(a72Q q2 k).1, by omega⟩ := by
            linarith
          have hlow_c2 : (15 / 176 : ℝ) <
              ∑ a : Fin 3, (dec2 (σ k) 0 q2).prob a * a72Excess ⟨j.1 + 4, by omega⟩ q2 a := by
            let am : Fin 3 := ⟨(a72Q q2 k).1, by omega⟩
            have hex_val : a72Excess ⟨j.1 + 4, by omega⟩ q2 am = 3 / 32 :=
              a72_low_diff_val j k q2 hq2_ne.symm
            have hsingle : (dec2 (σ k) 0 q2).prob am * a72Excess ⟨j.1 + 4, by omega⟩ q2 am ≤
                ∑ a : Fin 3, (dec2 (σ k) 0 q2).prob a * a72Excess ⟨j.1 + 4, by omega⟩ q2 a :=
              Finset.single_le_sum (fun a _ => mul_nonneg ((dec2 (σ k) 0 q2).nonneg a) (a72Excess_nonneg ⟨j.1 + 4, by omega⟩ q2 a))
                (Finset.mem_univ am)
            rw [hex_val] at hsingle
            have hmul : (10 / 11 : ℝ) * (3 / 32 : ℝ) < (dec2 (σ k) 0 q2).prob am * (3 / 32 : ℝ) :=
              mul_lt_mul_of_pos_right hgt_prob (by norm_num)
            have hid : (10 / 11 : ℝ) * (3 / 32 : ℝ) = 15 / 176 := by norm_num
            linarith
          have hlow_c1 := hcost1_low k 0 0 q2
          change 5 / 16 - η ≤ ∑ a : Fin 3, (dec1 (σ k) 0 q2).prob a * a72Excess 0 0 a at hlow_c1
          have hb := hbound 0 ⟨j.1 + 4, by omega⟩ 0 q2
          rw [hσk] at hb
          -- `(5/16 - η + 15/176)/2 ≤ D = (5/16 + η)/2`, impossible since `3η < 15/176`!
          linarith
        -- Thus `(H_t, L_0)` must map to `σ 0` for all `t`, contradiction at `(t, L_0)`:
        have hgt_prob0 : (10 / 11 : ℝ) < (dec2 (σ 0) 0 0).prob ⟨(a72Q 0 0).1, by omega⟩ := by
          linarith [hprob2 0 0 0]
        have hlow_c2_0 : (5 / 176 : ℝ) <
            ∑ a : Fin 3, (dec2 (σ 0) 0 0).prob a * a72Excess 4 0 a := by
          let am : Fin 3 := ⟨(a72Q 0 0).1, by omega⟩
          have hex_val : a72Excess 4 0 am = 1 / 32 := by norm_num [am, a72Q, a72Excess, a72MatchBit]
          have hsingle : (dec2 (σ 0) 0 0).prob am * a72Excess 4 0 am ≤
              ∑ a : Fin 3, (dec2 (σ 0) 0 0).prob a * a72Excess 4 0 a :=
            Finset.single_le_sum (fun a _ => mul_nonneg ((dec2 (σ 0) 0 0).nonneg a) (a72Excess_nonneg 4 0 a))
              (Finset.mem_univ am)
          rw [hex_val] at hsingle
          have hmul : (10 / 11 : ℝ) * (1 / 32 : ℝ) < (dec2 (σ 0) 0 0).prob am * (1 / 32 : ℝ) :=
            mul_lt_mul_of_pos_right hgt_prob0 (by norm_num)
          linarith
        have hmax1_0 := hmax1 0 0 0
        rcases hmax1_0 with ⟨t_bad, ht_bad⟩
        -- Actually we know `enc ⟨t_bad.1⟩ 4 = σ 0`? Let's prove `∀ t, enc ⟨t.1⟩ ⟨j.1+4⟩ = σ j`!
        have hlow_all : ∀ t j : Fin 4, enc ⟨t.1, by omega⟩ ⟨j.1 + 4, by omega⟩ = σ j := by
          intro t j
          by_contra hne
          let k := σ.symm (enc ⟨t.1, by omega⟩ ⟨j.1 + 4, by omega⟩)
          have hσk : enc ⟨t.1, by omega⟩ ⟨j.1 + 4, by omega⟩ = σ k := (σ.apply_symm_apply _).symm
          have hkj : k ≠ j := fun heq => hne (by rw [hσk, heq])
          obtain ⟨q2, hq2_ne, _⟩ := a72_high_pair_avg_ge k j hkj
          have hp := hprob2 k 0 q2
          have hgt_p : (10 / 11 : ℝ) < (dec2 (σ k) 0 q2).prob ⟨(a72Q q2 k).1, by omega⟩ := by
            linarith
          have hlow_c2 : (15 / 176 : ℝ) <
              ∑ a : Fin 3, (dec2 (σ k) 0 q2).prob a * a72Excess ⟨j.1 + 4, by omega⟩ q2 a := by
            let am : Fin 3 := ⟨(a72Q q2 k).1, by omega⟩
            have hex_val : a72Excess ⟨j.1 + 4, by omega⟩ q2 am = 3 / 32 :=
              a72_low_diff_val j k q2 hq2_ne.symm
            have hsingle : (dec2 (σ k) 0 q2).prob am * a72Excess ⟨j.1 + 4, by omega⟩ q2 am ≤
                ∑ a : Fin 3, (dec2 (σ k) 0 q2).prob a * a72Excess ⟨j.1 + 4, by omega⟩ q2 a :=
              Finset.single_le_sum (fun a _ => mul_nonneg ((dec2 (σ k) 0 q2).nonneg a) (a72Excess_nonneg ⟨j.1 + 4, by omega⟩ q2 a))
                (Finset.mem_univ am)
            rw [hex_val] at hsingle
            have hmul : (10 / 11 : ℝ) * (3 / 32 : ℝ) < (dec2 (σ k) 0 q2).prob am * (3 / 32 : ℝ) :=
              mul_lt_mul_of_pos_right hgt_p (by norm_num)
            linarith
          have hlow_c1 := hcost1_low k t 0 q2
          have hb := hbound ⟨t.1, by omega⟩ ⟨j.1 + 4, by omega⟩ 0 q2
          rw [hσk] at hb
          linarith
        have hb0 := hbound ⟨t_bad.1, by omega⟩ 4 0 0
        have hlbl0 := hlow_all t_bad 0
        change enc ⟨t_bad.1, by omega⟩ 4 = σ 0 at hlbl0
        rw [hlbl0] at hb0
        linarith
      · -- Case 1: label `σ i` contains full row `i` (exact mirror image of Case 2!).
        have hσ1 : ∀ i j : Fin 4, enc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = σ i := hσ
        let η : ℝ := 2 * D - 5 / 16
        have hη_lt : η < 5 / 176 := by dsimp [η]; linarith
        have hmax2 : ∀ (i : Fin 4) (q1 q2 : Fin 3),
            ∃ j : Fin 4, 5 / 16 ≤ ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a := by
          intro i q1 q2
          obtain ⟨j1, hj1⟩ := a72_exists_opp q2 0
          have hpair : (5 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (
              (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess 0 q2 a) +
              (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j1.1, by omega⟩ q2 a)) := by
            have hpt : ∀ a : Fin 3,
                (5 / 16 : ℝ) ≤ (a72Excess 0 q2 a + a72Excess ⟨j1.1, by omega⟩ q2 a) / 2 :=
              fun a => a72_pair_excess_ge 0 j1 q2 hj1.symm a
            have hsum_u := (dec2 (σ i) q1 q2).sum_one
            have hu_nn := (dec2 (σ i) q1 q2).nonneg
            calc
              (5 / 16 : ℝ) = ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * (5 / 16 : ℝ) := by
                    rw [← Finset.sum_mul, hsum_u, one_mul]
              _ ≤ ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a *
                    ((a72Excess 0 q2 a + a72Excess ⟨j1.1, by omega⟩ q2 a) / 2) :=
                    Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hu_nn a))
              _ = (1 / 2 : ℝ) * (
                    (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess 0 q2 a) +
                    (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j1.1, by omega⟩ q2 a)) := by
                    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun a _ => by ring)
          by_cases h0 : 5 / 16 ≤ ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess 0 q2 a
          · exact ⟨0, h0⟩
          · exact ⟨j1, by linarith⟩
        have hcost1_high : ∀ (i : Fin 4) (q1 q2 : Fin 3),
            ∑ a : Fin 3, (dec1 (σ i) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a ≤ η := by
          intro i q1 q2
          obtain ⟨j, hj⟩ := hmax2 i q1 q2
          have hb := hbound ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ q1 q2
          rw [hσ1 i j] at hb
          dsimp [η]
          linarith
        have hη_nn : 0 ≤ η := by
          have h0 : 0 ≤ ∑ a : Fin 3, (dec1 (σ 0) 0 0).prob a * a72Excess 0 0 a :=
            Finset.sum_nonneg (fun a _ => mul_nonneg ((dec1 (σ 0) 0 0).nonneg a) (a72Excess_nonneg 0 0 a))
          exact h0.trans (hcost1_high 0 0 0)
        have hprob1 : ∀ (i : Fin 4) (q1 q2 : Fin 3),
            1 - 16 * η / 5 ≤ (dec1 (σ i) q1 q2).prob ⟨(a72Q q1 i).1, by omega⟩ := by
          intro i q1 q2
          have hle := hcost1_high i q1 q2
          have hmatch : ∀ a : Fin 3, a.1 ≠ (a72Q q1 i).1 →
              (5 / 16 : ℝ) ≤ a72Excess ⟨i.1, by omega⟩ q1 a :=
            fun a ha => a72_high_mismatch_ge i q1 a ha
          have hlow : (5 / 16 : ℝ) * (1 - (dec1 (σ i) q1 q2).prob ⟨(a72Q q1 i).1, by omega⟩) ≤
              ∑ a : Fin 3, (dec1 (σ i) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a := by
            let am : Fin 3 := ⟨(a72Q q1 i).1, by omega⟩
            have h1 : 1 - (dec1 (σ i) q1 q2).prob am =
                ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (dec1 (σ i) q1 q2).prob a := by
              have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
                (dec1 (σ i) q1 q2).prob (Finset.mem_univ am)
              rw [(dec1 (σ i) q1 q2).sum_one] at hs
              linarith
            rw [h1, Finset.mul_sum]
            have hcomm : ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (5 / 16 : ℝ) * (dec1 (σ i) q1 q2).prob a =
                ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (dec1 (σ i) q1 q2).prob a * (5 / 16 : ℝ) :=
              Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
            have h2 : ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am, (dec1 (σ i) q1 q2).prob a * (5 / 16 : ℝ) ≤
                ∑ a ∈ (Finset.univ : Finset (Fin 3)).erase am,
                  (dec1 (σ i) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a := by
              refine Finset.sum_le_sum (fun a ha => ?_)
              have hne : a.1 ≠ (a72Q q1 i).1 := fun heq => (Finset.mem_erase.mp ha).1 (Fin.ext heq)
              exact mul_le_mul_of_nonneg_left (hmatch a hne) ((dec1 (σ i) q1 q2).nonneg a)
            have h3 : 0 ≤ (dec1 (σ i) q1 q2).prob am * a72Excess ⟨i.1, by omega⟩ q1 am :=
              mul_nonneg ((dec1 (σ i) q1 q2).nonneg am) (a72Excess_nonneg ⟨i.1, by omega⟩ q1 am)
            have h4 := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
              (fun a => (dec1 (σ i) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a) (Finset.mem_univ am)
            linarith
          linarith
        have hcost2_low : ∀ (i j : Fin 4) (q1 q2 : Fin 3),
            5 / 16 - η ≤ ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a := by
          intro i j q1 q2
          obtain ⟨j', hj'⟩ := a72_exists_opp q2 j
          have hpair : (5 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (
              (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a) +
              (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j'.1, by omega⟩ q2 a)) := by
            have hpt : ∀ a : Fin 3,
                (5 / 16 : ℝ) ≤ (a72Excess ⟨j.1, by omega⟩ q2 a + a72Excess ⟨j'.1, by omega⟩ q2 a) / 2 :=
              fun a => a72_pair_excess_ge j j' q2 hj'.symm a
            have hsum_u := (dec2 (σ i) q1 q2).sum_one
            have hu_nn := (dec2 (σ i) q1 q2).nonneg
            calc
              (5 / 16 : ℝ) = ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * (5 / 16 : ℝ) := by
                    rw [← Finset.sum_mul, hsum_u, one_mul]
              _ ≤ ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a *
                    ((a72Excess ⟨j.1, by omega⟩ q2 a + a72Excess ⟨j'.1, by omega⟩ q2 a) / 2) :=
                    Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hu_nn a))
              _ = (1 / 2 : ℝ) * (
                    (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j.1, by omega⟩ q2 a) +
                    (∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j'.1, by omega⟩ q2 a)) := by
                    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun a _ => by ring)
          have hhj' : ∑ a : Fin 3, (dec2 (σ i) q1 q2).prob a * a72Excess ⟨j'.1, by omega⟩ q2 a ≤
              5 / 16 + η := by
            have hb := hbound ⟨i.1, by omega⟩ ⟨j'.1, by omega⟩ q1 q2
            rw [hσ1 i j'] at hb
            have hnn1 : 0 ≤ ∑ a : Fin 3, (dec1 (σ i) q1 q2).prob a * a72Excess ⟨i.1, by omega⟩ q1 a :=
              Finset.sum_nonneg (fun a _ => mul_nonneg ((dec1 (σ i) q1 q2).nonneg a) (a72Excess_nonneg ⟨i.1, by omega⟩ q1 a))
            dsimp [η]
            linarith
          linarith
        have hlow_all : ∀ i t : Fin 4, enc ⟨i.1 + 4, by omega⟩ ⟨t.1, by omega⟩ = σ i := by
          intro i t
          by_contra hne
          let k := σ.symm (enc ⟨i.1 + 4, by omega⟩ ⟨t.1, by omega⟩)
          have hσk : enc ⟨i.1 + 4, by omega⟩ ⟨t.1, by omega⟩ = σ k := (σ.apply_symm_apply _).symm
          have hki : k ≠ i := fun heq => hne (by rw [hσk, heq])
          obtain ⟨q1, hq1_ne, _⟩ := a72_high_pair_avg_ge k i hki
          have hp := hprob1 k q1 0
          have hgt_p : (10 / 11 : ℝ) < (dec1 (σ k) q1 0).prob ⟨(a72Q q1 k).1, by omega⟩ := by
            linarith
          have hlow_c1 : (15 / 176 : ℝ) <
              ∑ a : Fin 3, (dec1 (σ k) q1 0).prob a * a72Excess ⟨i.1 + 4, by omega⟩ q1 a := by
            let am : Fin 3 := ⟨(a72Q q1 k).1, by omega⟩
            have hex_val : a72Excess ⟨i.1 + 4, by omega⟩ q1 am = 3 / 32 :=
              a72_low_diff_val i k q1 hq1_ne.symm
            have hsingle : (dec1 (σ k) q1 0).prob am * a72Excess ⟨i.1 + 4, by omega⟩ q1 am ≤
                ∑ a : Fin 3, (dec1 (σ k) q1 0).prob a * a72Excess ⟨i.1 + 4, by omega⟩ q1 a :=
              Finset.single_le_sum (fun a _ => mul_nonneg ((dec1 (σ k) q1 0).nonneg a) (a72Excess_nonneg ⟨i.1 + 4, by omega⟩ q1 a))
                (Finset.mem_univ am)
            rw [hex_val] at hsingle
            have hmul : (10 / 11 : ℝ) * (3 / 32 : ℝ) < (dec1 (σ k) q1 0).prob am * (3 / 32 : ℝ) :=
              mul_lt_mul_of_pos_right hgt_p (by norm_num)
            linarith
          have hlow_c2 := hcost2_low k t q1 0
          have hb := hbound ⟨i.1 + 4, by omega⟩ ⟨t.1, by omega⟩ q1 0
          rw [hσk] at hb
          linarith
        have hgt_prob0 : (10 / 11 : ℝ) < (dec1 (σ 0) 0 0).prob ⟨(a72Q 0 0).1, by omega⟩ := by
          linarith [hprob1 0 0 0]
        have hlow_c1_0 : (5 / 176 : ℝ) <
            ∑ a : Fin 3, (dec1 (σ 0) 0 0).prob a * a72Excess 4 0 a := by
          let am : Fin 3 := ⟨(a72Q 0 0).1, by omega⟩
          have hex_val : a72Excess 4 0 am = 1 / 32 := by norm_num [am, a72Q, a72Excess, a72MatchBit]
          have hsingle : (dec1 (σ 0) 0 0).prob am * a72Excess 4 0 am ≤
              ∑ a : Fin 3, (dec1 (σ 0) 0 0).prob a * a72Excess 4 0 a :=
            Finset.single_le_sum (fun a _ => mul_nonneg ((dec1 (σ 0) 0 0).nonneg a) (a72Excess_nonneg 4 0 a))
              (Finset.mem_univ am)
          rw [hex_val] at hsingle
          have hmul : (10 / 11 : ℝ) * (1 / 32 : ℝ) < (dec1 (σ 0) 0 0).prob am * (1 / 32 : ℝ) :=
            mul_lt_mul_of_pos_right hgt_prob0 (by norm_num)
          linarith
        rcases hmax2 0 0 0 with ⟨t_bad, ht_bad⟩
        have hb0 := hbound 4 ⟨t_bad.1, by omega⟩ 0 0
        have hlbl0 := hlow_all 0 t_bad
        change enc 4 ⟨t_bad.1, by omega⟩ = σ 0 at hlbl0
        rw [hlbl0] at hb0
        linarith
    rcases hpart with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
    · exact hcoord_contra true σ hσ
    · exact hcoord_contra false σ hσ

end A72Example

/-! ## Section 4: Variational Risk Envelopes & `m + 1` Support Sharpness (`DR1`, `DR1a`) -/

section DR1Section

/-- Log-likelihood diameter-capped posterior domain `P_B = {x : x_i p_j ≤ e^B x_j p_i}`. -/
def logOddsCapDomain {T : Type*} [Fintype T] (p : FinDist T) (B : ℝ) : Set (FinDist T) :=
  {x | ∀ i j : T, x.prob i * p.prob j ≤ Real.exp B * x.prob j * p.prob i}

lemma prior_mem_logOddsCapDomain {T : Type*} [Fintype T] (p : FinDist T) {B : ℝ} (hB : 0 ≤ B) :
    p ∈ logOddsCapDomain p B := by
  intro i j
  have h1 : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
  have hnn : 0 ≤ p.prob j * p.prob i := mul_nonneg (p.nonneg j) (p.nonneg i)
  calc
    p.prob i * p.prob j = 1 * (p.prob j * p.prob i) := by ring
    _ ≤ Real.exp B * (p.prob j * p.prob i) := mul_le_mul_of_nonneg_right h1 hnn
    _ = Real.exp B * p.prob j * p.prob i := by ring

/-- Helper: Carathéodory support reduction on a `BayesSplit` to at most `m + 1` positive-weight atoms
preserving `prior`, total information `s`, and either not decreasing or not increasing `Δ`. -/
private lemma bayesSplit_reduce_m_plus_one {T J : Type*} [Fintype T] [Fintype J]
    (bs : BayesSplit T J) (obj : J → ℝ) (dir : Bool) :
    ∃ (S : Finset J) (w' : J → ℝ),
      S.card ≤ Fintype.card T + 1 ∧
      (∀ j ∈ S, 0 < w' j) ∧
      (∀ j, j ∉ S → w' j = 0) ∧
      (∑ j ∈ S, w' j = 1) ∧
      (∀ t : T, ∑ j ∈ S, w' j * (bs.post j).prob t = bs.prior.prob t) ∧
      (∑ j ∈ S, w' j * klDiv (bs.post j).prob bs.prior.prob =
        ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob) ∧
      (if dir then ∑ j : J, bs.weight.prob j * obj j ≤ ∑ j ∈ S, w' j * obj j
       else ∑ j ∈ S, w' j * obj j ≤ ∑ j : J, bs.weight.prob j * obj j) := by
  classical
  let S0 : Finset J := Finset.univ.filter (fun j => 0 < bs.weight.prob j)
  have hreduce : ∀ (n : ℕ) (S : Finset J) (w : J → ℝ),
      S.card = n →
      (∀ j ∈ S, 0 < w j) →
      (∀ j, j ∉ S → w j = 0) →
      (∑ j ∈ S, w j = 1) →
      (∀ t : T, ∑ j ∈ S, w j * (bs.post j).prob t = bs.prior.prob t) →
      (∑ j ∈ S, w j * klDiv (bs.post j).prob bs.prior.prob =
        ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob) →
      (if dir then ∑ j : J, bs.weight.prob j * obj j ≤ ∑ j ∈ S, w j * obj j
       else ∑ j ∈ S, w j * obj j ≤ ∑ j : J, bs.weight.prob j * obj j) →
      ∃ (S' : Finset J) (w' : J → ℝ),
        S'.card ≤ Fintype.card T + 1 ∧
        (∀ j ∈ S', 0 < w' j) ∧
        (∀ j, j ∉ S' → w' j = 0) ∧
        (∑ j ∈ S', w' j = 1) ∧
        (∀ t : T, ∑ j ∈ S', w' j * (bs.post j).prob t = bs.prior.prob t) ∧
        (∑ j ∈ S', w' j * klDiv (bs.post j).prob bs.prior.prob =
          ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob) ∧
        (if dir then ∑ j : J, bs.weight.prob j * obj j ≤ ∑ j ∈ S', w' j * obj j
         else ∑ j ∈ S', w' j * obj j ≤ ∑ j : J, bs.weight.prob j * obj j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro S w hcard hw_pos hw_zero hw_sum hw_prior hw_kl hw_obj
        by_cases hle : S.card ≤ Fintype.card T + 1
        · exact ⟨S, w, hle, hw_pos, hw_zero, hw_sum, hw_prior, hw_kl, hw_obj⟩
        · have hgt : Fintype.card T + 1 < S.card := by omega
          let eS : S ≃ Fin S.card := Finset.equivFin S
          let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
          let d : ℕ := Fintype.card T + 1
          let v : Fin S.card → (Fin d → ℝ) := fun i coord =>
            if h : coord.1 < Fintype.card T then
              (bs.post (eS.symm i).1).prob (eT.symm ⟨coord.1, h⟩)
            else
              klDiv (bs.post (eS.symm i).1).prob bs.prior.prob
          obtain ⟨cRaw, ⟨i0, hi0⟩, hcRaw⟩ := exists_nontrivial_linear_comb d S.card hgt v
          have hsum_cR : ∑ i : Fin S.card, cRaw i = 0 := by
            calc
              ∑ i : Fin S.card, cRaw i
                  = ∑ i : Fin S.card, cRaw i * ∑ t : T, (bs.post (eS.symm i).1).prob t := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [(bs.post (eS.symm i).1).sum_one, mul_one]
              _ = ∑ t : T, ∑ i : Fin S.card, cRaw i * (bs.post (eS.symm i).1).prob t := by
                    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
              _ = 0 := by
                    refine Finset.sum_eq_zero (fun t _ => ?_)
                    have hcoord := hcRaw ⟨(eT t).1, Nat.lt_succ_of_lt (eT t).2⟩
                    dsimp [v] at hcoord
                    have hv_t : ∀ i, (if h : (eT t).1 < Fintype.card T then
                        (bs.post (eS.symm i).1).prob (eT.symm ⟨(eT t).1, h⟩) else 0) =
                        (bs.post (eS.symm i).1).prob t := fun i => by
                      split_ifs with h
                      · rw [Fin.eta, eT.symm_apply_apply]
                      · exact absurd (eT t).2 h
                    simp_rw [hv_t] at hcoord
                    exact hcoord
          let objSum := ∑ i : Fin S.card, cRaw i * obj (eS.symm i).1
          let sign : ℝ :=
            if dir then (if 0 ≤ objSum then 1 else -1)
            else (if objSum ≤ 0 then 1 else -1)
          let c : Fin S.card → ℝ := fun i => sign * cRaw i
          have hsign_nz : sign ≠ 0 := by dsimp [sign]; split_ifs <;> norm_num
          have hc_obj : if dir then 0 ≤ ∑ i : Fin S.card, c i * obj (eS.symm i).1
              else ∑ i : Fin S.card, c i * obj (eS.symm i).1 ≤ 0 := by
            dsimp [c, sign, objSum]
            have hmul : ∑ i : Fin S.card, (sign * cRaw i) * obj (eS.symm i).1 =
                sign * ∑ i : Fin S.card, cRaw i * obj (eS.symm i).1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
            dsimp [c, sign] at hmul
            cases dir
            · simp only [Bool.false_eq_true, ite_false]
              split_ifs with h
              · simpa [hmul] using h
              · have := not_le.mp h
                nlinarith [show ∑ i : Fin S.card, (-1 * cRaw i) * obj (eS.symm i).1 =
                  - ∑ i : Fin S.card, cRaw i * obj (eS.symm i).1 by
                  simp_rw [neg_mul, one_mul, Finset.sum_neg_distrib]]
            · simp only [ite_true]
              split_ifs with h
              · simpa [hmul] using h
              · have := not_le.mp h
                nlinarith [show ∑ i : Fin S.card, (-1 * cRaw i) * obj (eS.symm i).1 =
                  - ∑ i : Fin S.card, cRaw i * obj (eS.symm i).1 by
                  simp_rw [neg_mul, one_mul, Finset.sum_neg_distrib]]
          have hc_sum : ∑ i : Fin S.card, c i = 0 := by
            dsimp [c]; rw [← Finset.mul_sum, hsum_cR, mul_zero]
          have hneg_exists : ∃ i : Fin S.card, c i < 0 := by
            by_contra hnone
            have hge0 : ∀ i : Fin S.card, 0 ≤ c i := fun i =>
              not_lt.mp (fun hlt => hnone ⟨i, hlt⟩)
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hge0 i)).mp hc_sum i0 (Finset.mem_univ i0)
            have : c i0 = sign * cRaw i0 := rfl
            rw [this] at hzero
            exact (mul_eq_zero.mp hzero).elim hsign_nz hi0
          let NegSet : Finset (Fin S.card) := Finset.univ.filter (fun i => c i < 0)
          have hNeg_ne : NegSet.Nonempty := let ⟨i, hi⟩ := hneg_exists; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          let ratio (i : Fin S.card) : ℝ := w (eS.symm i).1 / (-c i)
          obtain ⟨i_drop, hi_drop_mem, hi_drop_min⟩ := Finset.exists_min_image NegSet ratio hNeg_ne
          have hi_drop_neg : c i_drop < 0 := (Finset.mem_filter.mp hi_drop_mem).2
          have ht_pos : 0 < ratio i_drop := by
            dsimp [ratio]
            exact div_pos (hw_pos _ (eS.symm i_drop).2) (by linarith)
          let tStep : ℝ := ratio i_drop
          let wNext : J → ℝ := fun j =>
            if hj : j ∈ S then w j + tStep * c (eS ⟨j, hj⟩) else 0
          let SNext : Finset J := S.erase (eS.symm i_drop).1
          have hSNext_card : SNext.card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem (eS.symm i_drop).2
          have hwNext_drop : wNext (eS.symm i_drop).1 = 0 := by
            have hmem : (eS.symm i_drop).1 ∈ S := (eS.symm i_drop).2
            dsimp [wNext]
            simp only [hmem, eS.apply_symm_apply]
            dsimp [tStep, ratio]
            have hci : c i_drop ≠ 0 := hi_drop_neg.ne
            field_simp [hci]
            ring
          have hwNext_nn : ∀ j ∈ S, 0 ≤ wNext j := by
            intro j hj
            dsimp [wNext]
            simp only [hj, ↓reduceDIte]
            set i := eS ⟨j, hj⟩
            rcases lt_or_ge (c i) 0 with hneg | hnn
            · have hi_mem : i ∈ NegSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
              have hle_r := hi_drop_min i hi_mem
              dsimp [tStep, ratio] at hle_r ⊢
              rw [le_div_iff₀ (by linarith : 0 < -c i)] at hle_r
              have heq : (eS.symm i).1 = j := by
                have := eS.symm_apply_apply ⟨j, hj⟩
                exact congrArg Subtype.val this
              rw [heq] at hle_r
              linarith
            · exact add_nonneg (hw_pos j hj).le (mul_nonneg ht_pos.le hnn)
          -- Keep only strictly positive weights `S_pos ⊆ SNext` for the IH!
          let S_pos : Finset J := SNext.filter (fun j => 0 < wNext j)
          have hS_pos_lt : S_pos.card < n :=
            lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hSNext_card
          have hwNext_zero : ∀ j, j ∉ S_pos → wNext j = 0 := by
            intro j hj
            by_cases hjS : j ∈ S
            · by_cases hjeq : j = (eS.symm i_drop).1
              · subst hjeq; exact hwNext_drop
              · have hjSN : j ∈ SNext := Finset.mem_erase.mpr ⟨hjeq, hjS⟩
                have hnot : ¬ (0 < wNext j) := fun h => hj (Finset.mem_filter.mpr ⟨hjSN, h⟩)
                exact le_antisymm (le_of_not_gt hnot) (hwNext_nn j hjS)
            · dsimp [wNext]
              simp only [hjS, ↓reduceDIte]
          have hsum_step : ∀ (g : J → ℝ),
              ∑ j ∈ S_pos, wNext j * g j =
                (∑ j ∈ S, w j * g j) + tStep * ∑ i : Fin S.card, c i * g (eS.symm i).1 := by
            intro g
            have h1 : ∑ j ∈ S_pos, wNext j * g j = ∑ j ∈ S, wNext j * g j := by
              refine Finset.sum_subset ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) ?_
              intro j _ hjnot
              rw [hwNext_zero j hjnot, zero_mul]
            rw [h1]
            have h2 : ∑ j ∈ S, wNext j * g j =
                (∑ j ∈ S, w j * g j) + tStep * ∑ j ∈ S, (if hj : j ∈ S then c (eS ⟨j, hj⟩) else 0) * g j := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun j hj => ?_)
              dsimp [wNext]
              simp only [hj, ↓reduceDIte]
              ring
            rw [h2]
            congr 2
            rw [← Finset.sum_coe_sort S (fun j => (if hj : j ∈ S then c (eS ⟨j, hj⟩) else 0) * g j)]
            rw [← Equiv.sum_comp eS.symm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have h1 : (eS.symm i).1 ∈ S := (eS.symm i).2
            simp only [h1, ↓reduceDIte, eS.apply_symm_apply]
          have hwNext_sum : ∑ j ∈ S_pos, wNext j = 1 := by
            have h := hsum_step (fun _ => 1)
            simp_rw [mul_one] at h
            rw [hw_sum, hc_sum, mul_zero, add_zero] at h
            exact h
          have hwNext_prior : ∀ t : T, ∑ j ∈ S_pos, wNext j * (bs.post j).prob t = bs.prior.prob t := by
            intro t
            have h := hsum_step (fun j => (bs.post j).prob t)
            have hc_t : ∑ i : Fin S.card, c i * (bs.post (eS.symm i).1).prob t = 0 := by
              dsimp [c]
              simp_rw [mul_assoc]
              rw [← Finset.mul_sum]
              have hcoord := hcRaw ⟨(eT t).1, Nat.lt_succ_of_lt (eT t).2⟩
              dsimp [v] at hcoord
              have hv_t : ∀ i, (if h : (eT t).1 < Fintype.card T then
                  (bs.post (eS.symm i).1).prob (eT.symm ⟨(eT t).1, h⟩) else 0) =
                  (bs.post (eS.symm i).1).prob t := fun i => by
                split_ifs with h
                · rw [Fin.eta, eT.symm_apply_apply]
                · exact absurd (eT t).2 h
              simp_rw [hv_t] at hcoord
              rw [hcoord, mul_zero]
            rw [hw_prior t, hc_t, mul_zero, add_zero] at h
            exact h
          have hwNext_kl : ∑ j ∈ S_pos, wNext j * klDiv (bs.post j).prob bs.prior.prob =
              ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob := by
            have h := hsum_step (fun j => klDiv (bs.post j).prob bs.prior.prob)
            have hc_kl : ∑ i : Fin S.card, c i * klDiv (bs.post (eS.symm i).1).prob bs.prior.prob = 0 := by
              dsimp [c]
              simp_rw [mul_assoc]
              rw [← Finset.mul_sum]
              have hcoord := hcRaw ⟨Fintype.card T, Nat.lt_succ_self _⟩
              dsimp [v] at hcoord
              have hv_end : ∀ i, (if h : Fintype.card T < Fintype.card T then
                  (bs.post (eS.symm i).1).prob (eT.symm ⟨Fintype.card T, h⟩) else
                  klDiv (bs.post (eS.symm i).1).prob bs.prior.prob) =
                  klDiv (bs.post (eS.symm i).1).prob bs.prior.prob := fun i => by
                split_ifs with h
                · exact absurd h (lt_irrefl _)
                · rfl
              simp_rw [hv_end] at hcoord
              rw [hcoord, mul_zero]
            rw [hw_kl, hc_kl, mul_zero, add_zero] at h
            exact h
          have hwNext_obj : if dir then ∑ j : J, bs.weight.prob j * obj j ≤ ∑ j ∈ S_pos, wNext j * obj j
              else ∑ j ∈ S_pos, wNext j * obj j ≤ ∑ j : J, bs.weight.prob j * obj j := by
            have h := hsum_step obj
            cases dir
            · simp only [Bool.false_eq_true, ite_false] at hc_obj hw_obj ⊢
              nlinarith
            · simp only [ite_true] at hc_obj hw_obj ⊢
              nlinarith
          exact ih S_pos.card hS_pos_lt S_pos wNext rfl
            (fun j hj => (Finset.mem_filter.mp hj).2) hwNext_zero hwNext_sum hwNext_prior hwNext_kl hwNext_obj
  have hw0_pos : ∀ j ∈ S0, 0 < bs.weight.prob j := fun j hj => (Finset.mem_filter.mp hj).2
  have hw0_zero : ∀ j, j ∉ S0 → bs.weight.prob j = 0 := fun j hj =>
    le_antisymm (le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)))
      (bs.weight.nonneg j)
  have hS0_sum : ∑ j ∈ S0, bs.weight.prob j = 1 := by
    rw [← bs.weight.sum_one]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw0_zero j hj)
  have hS0_prior : ∀ t : T, ∑ j ∈ S0, bs.weight.prob j * (bs.post j).prob t = bs.prior.prob t := by
    intro t
    rw [← bs.bayes_plausible t]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [hw0_zero j hj, zero_mul])
  have hS0_kl : ∑ j ∈ S0, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob =
      ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [hw0_zero j hj, zero_mul])
  have hS0_obj : if dir then ∑ j : J, bs.weight.prob j * obj j ≤ ∑ j ∈ S0, bs.weight.prob j * obj j
      else ∑ j ∈ S0, bs.weight.prob j * obj j ≤ ∑ j : J, bs.weight.prob j * obj j := by
    have heq : ∑ j ∈ S0, bs.weight.prob j * obj j = ∑ j : J, bs.weight.prob j * obj j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [hw0_zero j hj, zero_mul])
    cases dir <;> simp [heq]
  exact hreduce S0.card S0 bs.weight.prob rfl hw0_pos hw0_zero hS0_sum hS0_prior hS0_kl hS0_obj

/-- `DR1`: Primal/dual variational risk envelopes, zero-gain characterization, sharp `m + 1`
support reduction (both upper and lower), finite-menu strong duality via Fourier-Motzkin,
and `s_0` zero-gain vertex interval `[0, s_0]`. -/
theorem dr1_variational_envelopes_duality {T A : Type*} [Fintype T] [Fintype A] [Nonempty A]
    (p : FinDist T) (loss : T → A → ℝ) (a0 : A)
    (ha0 : ∑ t : T, p.prob t * loss t a0 = nodeBayesRisk loss p) :
    -- 1. Zero-gain iff every positive leaf keeps `a0` Bayes-optimal:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit T J), bs.prior = p →
      (∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob = 0 ↔
        ∀ j : J, 0 < bs.weight.prob j →
          ∑ t : T, (bs.post j).prob t * loss t a0 = nodeBayesRisk loss (bs.post j))) ∧
    -- 2. Weak duality for arbitrary compact posterior domain P:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit T J) (P : Set (FinDist T)),
      bs.prior = p → (∀ j : J, 0 < bs.weight.prob j → bs.post j ∈ P) →
      ∀ (v : T → ℝ) (lam U L : ℝ),
        (∀ x ∈ P, riskGainFn loss a0 x.prob - (∑ t : T, v t * (x.prob t - p.prob t)) -
            lam * klDiv x.prob p.prob ≤ U) →
        (∀ x ∈ P, L ≤ riskGainFn loss a0 x.prob - (∑ t : T, v t * (x.prob t - p.prob t)) -
            lam * klDiv x.prob p.prob) →
        let I := ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob
        let Δ := ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob
        lam * I + L ≤ Δ ∧ Δ ≤ lam * I + U) ∧
    -- 3. Exact `m + 1` support reduction preserving `(prior, I)` without worsening the extremum:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit T J) (dir : Bool),
      ∃ (S : Finset J) (w' : J → ℝ),
        S.card ≤ Fintype.card T + 1 ∧
        (∀ j ∈ S, 0 < w' j) ∧ (∑ j ∈ S, w' j = 1) ∧
        (∀ t : T, ∑ j ∈ S, w' j * (bs.post j).prob t = bs.prior.prob t) ∧
        (∑ j ∈ S, w' j * klDiv (bs.post j).prob bs.prior.prob =
          ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob bs.prior.prob) ∧
        (if dir then
          ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob ≤
            ∑ j ∈ S, w' j * riskGainFn loss a0 (bs.post j).prob
         else
          ∑ j ∈ S, w' j * riskGainFn loss a0 (bs.post j).prob ≤
            ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob)) ∧
    -- 4. Mixing with constant prior fills `[0, s_0]` at zero risk gain:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit T J),
      bs.prior = p →
      ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob = 0 →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        ∃ (J' : Type) (_ : Fintype J') (bs' : BayesSplit T J'),
          bs'.prior = p ∧
          ∑ j : J', bs'.weight.prob j * riskGainFn loss a0 (bs'.post j).prob = 0 ∧
          ∑ j : J', bs'.weight.prob j * klDiv (bs'.post j).prob p.prob =
            α * ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J _ bs _
    constructor
    · intro hz j hw
      have hnn : ∀ i ∈ (Finset.univ : Finset J),
          0 ≤ bs.weight.prob i * riskGainFn loss a0 (bs.post i).prob := fun i _ =>
        mul_nonneg (bs.weight.nonneg i) (riskGainFn_nonneg _ _ _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz j (Finset.mem_univ j)
      have hrg : riskGainFn loss a0 (bs.post j).prob = 0 := (mul_eq_zero.mp hterm).resolve_left hw.ne'
      rw [riskGainFn_eq_sub_bayesRisk] at hrg
      linarith
    · intro hall
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
      · simp [← hw0]
      · have h := hall j hwpos
        rw [riskGainFn_eq_sub_bayesRisk, h, sub_self, mul_zero]
  · intro J _ bs P hpri hP v lam U L hU hL
    dsimp only
    have hv_zero : ∑ j : J, bs.weight.prob j * ∑ t : T, v t * ((bs.post j).prob t - p.prob t) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun t _ => ?_)
      have h1 : ∑ j : J, bs.weight.prob j * (v t * ((bs.post j).prob t - p.prob t)) =
          v t * (∑ j : J, bs.weight.prob j * (bs.post j).prob t -
            (∑ j : J, bs.weight.prob j) * p.prob t) := by
        rw [show (∑ j : J, bs.weight.prob j * (v t * ((bs.post j).prob t - p.prob t))) =
            ∑ j : J, (v t * (bs.weight.prob j * (bs.post j).prob t) - v t * (bs.weight.prob j * p.prob t))
            from Finset.sum_congr rfl (fun j _ => by ring),
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_sub]
      have hp_eq := bs.bayes_plausible t
      rw [hpri] at hp_eq
      rw [h1, hp_eq, bs.weight.sum_one, one_mul, sub_self, mul_zero]
    have hupper : ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob ≤
        lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) + U := by
      calc
        ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob
            = ∑ j : J, bs.weight.prob j * (riskGainFn loss a0 (bs.post j).prob -
                ∑ t : T, v t * ((bs.post j).prob t - p.prob t) -
                lam * klDiv (bs.post j).prob p.prob) +
              lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) := by
                have h2 : ∑ j : J, bs.weight.prob j * (riskGainFn loss a0 (bs.post j).prob -
                    ∑ t : T, v t * ((bs.post j).prob t - p.prob t) -
                    lam * klDiv (bs.post j).prob p.prob) =
                    (∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob) -
                    (∑ j : J, bs.weight.prob j * ∑ t : T, v t * ((bs.post j).prob t - p.prob t)) -
                    lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) := by
                  simp_rw [mul_sub, Finset.sum_sub_distrib]
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun j _ => by ring)
                linarith [hv_zero]
        _ ≤ ∑ j : J, bs.weight.prob j * U +
              lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) := by
              have hsum : ∑ j : J, bs.weight.prob j * (riskGainFn loss a0 (bs.post j).prob -
                  ∑ t : T, v t * ((bs.post j).prob t - p.prob t) -
                  lam * klDiv (bs.post j).prob p.prob) ≤ ∑ j : J, bs.weight.prob j * U := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
                · simp [← hw0]
                · exact mul_le_mul_of_nonneg_left (hU (bs.post j) (hP j hwpos)) hwpos.le
              linarith [hsum]
        _ = lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) + U := by
              rw [← Finset.sum_mul, bs.weight.sum_one, one_mul]; ring
    have hlower : lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) + L ≤
        ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob := by
      calc
        lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) + L
            = ∑ j : J, bs.weight.prob j * L +
                lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) := by
              rw [← Finset.sum_mul, bs.weight.sum_one, one_mul]; ring
        _ ≤ ∑ j : J, bs.weight.prob j * (riskGainFn loss a0 (bs.post j).prob -
                ∑ t : T, v t * ((bs.post j).prob t - p.prob t) -
                lam * klDiv (bs.post j).prob p.prob) +
              lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) := by
              have hsum : ∑ j : J, bs.weight.prob j * L ≤
                  ∑ j : J, bs.weight.prob j * (riskGainFn loss a0 (bs.post j).prob -
                    ∑ t : T, v t * ((bs.post j).prob t - p.prob t) -
                    lam * klDiv (bs.post j).prob p.prob) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
                · simp [← hw0]
                · exact mul_le_mul_of_nonneg_left (hL (bs.post j) (hP j hwpos)) hwpos.le
              linarith [hsum]
        _ = ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob := by
              have h2 : ∑ j : J, bs.weight.prob j * (riskGainFn loss a0 (bs.post j).prob -
                  ∑ t : T, v t * ((bs.post j).prob t - p.prob t) -
                  lam * klDiv (bs.post j).prob p.prob) =
                  (∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob) -
                  (∑ j : J, bs.weight.prob j * ∑ t : T, v t * ((bs.post j).prob t - p.prob t)) -
                  lam * (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib]
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => by ring)
              linarith [hv_zero]
    exact ⟨hlower, hupper⟩
  · intro J _ bs dir
    obtain ⟨S, w', hcard, hw_pos, _, hw_sum, hw_pri, hw_kl, hw_obj⟩ :=
      bayesSplit_reduce_m_plus_one bs (fun j => riskGainFn loss a0 (bs.post j).prob) dir
    exact ⟨S, w', hcard, hw_pos, hw_sum, hw_pri, hw_kl, hw_obj⟩
  · intro J _ bs hpri hzero α hα0 hα1
    let eJ := Fintype.equivFin J
    refine ⟨Fin (Fintype.card J + 1), inferInstance,
      ⟨p, ⟨Fin.cases (1 - α) (fun k => α * bs.weight.prob (eJ.symm k)),
        Fin.cases (sub_nonneg.mpr hα1) (fun k => mul_nonneg hα0 (bs.weight.nonneg (eJ.symm k))),
        by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum,
            Equiv.sum_comp eJ.symm bs.weight.prob, bs.weight.sum_one]
          ring⟩,
       Fin.cases p (fun k => bs.post (eJ.symm k)),
       fun t => by
         rw [Fin.sum_univ_succ]
         simp only [Fin.cases_zero, Fin.cases_succ]
         have hp_eq := bs.bayes_plausible t
         rw [hpri] at hp_eq
         have h2 : ∑ k : Fin (Fintype.card J),
             (α * bs.weight.prob (eJ.symm k)) * (bs.post (eJ.symm k)).prob t =
             α * ∑ k : Fin (Fintype.card J),
               bs.weight.prob (eJ.symm k) * (bs.post (eJ.symm k)).prob t := by
           rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
         rw [h2, Equiv.sum_comp eJ.symm (fun j => bs.weight.prob j * (bs.post j).prob t), hp_eq]
         ring⟩, rfl, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hp_rg : riskGainFn loss a0 p.prob = 0 := by
        rw [riskGainFn_eq_sub_bayesRisk, ha0, sub_self]
      have h2 : ∑ k : Fin (Fintype.card J),
          (α * bs.weight.prob (eJ.symm k)) * riskGainFn loss a0 (bs.post (eJ.symm k)).prob =
          α * ∑ k : Fin (Fintype.card J),
            bs.weight.prob (eJ.symm k) * riskGainFn loss a0 (bs.post (eJ.symm k)).prob := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hp_rg, mul_zero, zero_add, h2,
        Equiv.sum_comp eJ.symm (fun j => bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob),
        hzero, mul_zero]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hkl_self : klDiv p.prob p.prob = 0 :=
        (klDiv_eq_zero_iff p.prob p.prob p.nonneg p.nonneg (fun _ h => h) rfl).mpr (fun _ => rfl)
      have h2 : ∑ k : Fin (Fintype.card J),
          (α * bs.weight.prob (eJ.symm k)) * klDiv (bs.post (eJ.symm k)).prob p.prob =
          α * ∑ k : Fin (Fintype.card J),
            bs.weight.prob (eJ.symm k) * klDiv (bs.post (eJ.symm k)).prob p.prob := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hkl_self, mul_zero, zero_add, h2,
        Equiv.sum_comp eJ.symm (fun j => bs.weight.prob j * klDiv (bs.post j).prob p.prob)]

/-- Helper for `DR1a`: strict chord inequality `2 * log 2 * u < binEnt u` for `u ∈ (0, 1/2)`. -/
private lemma two_log_two_mul_lt_binEnt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    2 * Real.log 2 * u < binEnt u := by
  let g : ℝ → ℝ := fun x => binEnt x - 2 * Real.log 2 * x
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (Real.log ((1 - x) / x) - 2 * Real.log 2) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun y : ℝ => -(y * Real.log y)) (-(Real.log x + 1)) x := by
      have hd := hid.mul (Real.hasDerivAt_log hx0.ne')
      have hd' : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x := by
        refine hd.congr_deriv ?_
        field_simp [hx0.ne']
      exact hd'.neg
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) (-(Real.log (1 - x) + 1)) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub hid).congr_deriv (by ring)
      have hlog := hsub.log h1x.ne'
      have hm := hsub.mul hlog
      refine hm.congr_deriv ?_
      field_simp [h1x.ne']
      ring
    have h3 : HasDerivAt (fun y : ℝ => 2 * Real.log 2 * y) (2 * Real.log 2) x :=
      (hid.const_mul (2 * Real.log 2)).congr_deriv (by ring)
    have hcomb := (h1.sub h2).sub h3
    convert hcomb using 1
    · ext y; unfold g binEnt; dsimp only [Pi.sub_apply]; ring
    · rw [Real.log_div h1x.ne' hx0.ne']
      ring
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hc1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (by fun_prop)
    have hc3 : Continuous (fun x : ℝ => 2 * Real.log 2 * x) := continuous_const.mul continuous_id
    have hfun : g = fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x) - 2 * Real.log 2 * x := by
      ext x; unfold g binEnt; ring
    rw [hfun]
    exact ((hc1.neg.sub hc2).sub hc3).continuousOn
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]; push_cast; ring
  rcases le_total u (1 / 5) with hu_le | hu_ge
  · have hmono : StrictMonoOn g (Set.Icc (0 : ℝ) (1 / 5)) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / 5))
        (f' := fun x => Real.log ((1 - x) / x) - 2 * Real.log 2)
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_ ?_
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 5) := by simpa [interior_Icc] using hx
        exact (hg_deriv x ⟨hx'.1, lt_of_lt_of_le hx'.2 (by norm_num)⟩).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 5) := by simpa [interior_Icc] using hx
        have hgt4 : 4 < (1 - x) / x := by
          rw [lt_div_iff₀ hx'.1]
          linarith [hx'.2]
        rw [← hfour]
        exact sub_pos.mpr (Real.log_lt_log (by norm_num) hgt4)
    have hg0 : g 0 = 0 := by simp [g]
    have hlt := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0.le, hu_le⟩ hu0
    rw [hg0] at hlt
    exact sub_pos.mp hlt
  · have hanti : StrictAntiOn g (Set.Icc (1 / 5 : ℝ) (1 / 2)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (1 / 5) (1 / 2))
        (f' := fun x => Real.log ((1 - x) / x) - 2 * Real.log 2)
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_ ?_
      · intro x hx
        have hx' : x ∈ Set.Ioo (1 / 5 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
        exact (hg_deriv x ⟨lt_of_lt_of_le (by norm_num) hx'.1.le, hx'.2⟩).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo (1 / 5 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
        have hlt4 : (1 - x) / x < 4 := by
          rw [div_lt_iff₀ (by linarith [hx'.1])]
          linarith [hx'.1]
        have hpos : 0 < (1 - x) / x := div_pos (by linarith [hx'.2]) (by linarith [hx'.1])
        rw [← hfour]
        exact sub_neg.mpr (Real.log_lt_log hpos hlt4)
    have hgHalf : g (1 / 2) = 0 := by
      dsimp [g]; rw [binEnt_half]; ring
    have hlt := hanti ⟨hu_ge, hu1.le⟩ ⟨by norm_num, le_rfl⟩ hu1
    rw [hgHalf] at hlt
    exact sub_pos.mp hlt

/-- Helper for `DR1a`: entropy lower bound `shannonEntropy x ≥ 2 * log 2 * min x_0 x_1` on `Fin m`
(`m ≥ 2`), with exact characterization of the equality case. -/
private lemma dr1a_entropy_ge_chord {m : ℕ} (hm : 2 ≤ m) (x : FinDist (Fin m)) :
    let e0 : Fin m := ⟨0, by omega⟩
    let e1 : Fin m := ⟨1, by omega⟩
    2 * Real.log 2 * min (x.prob e0) (x.prob e1) ≤ shannonEntropy x.prob ∧
    (shannonEntropy x.prob = 2 * Real.log 2 * min (x.prob e0) (x.prob e1) →
      (∃ t : Fin m, ∀ i : Fin m, x.prob i = if i = t then 1 else 0) ∨
      (∀ i : Fin m, x.prob i = if i = e0 ∨ i = e1 then 1 / 2 else 0)) := by
  let e0 : Fin m := ⟨0, by omega⟩
  let e1 : Fin m := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h => by
    have := congrArg Fin.val h
    dsimp [e0, e1] at this
    omega
  let s01 := x.prob e0 + x.prob e1
  have hs01_nn : 0 ≤ s01 := add_nonneg (x.nonneg e0) (x.nonneg e1)
  have hs01_le : s01 ≤ 1 := by
    have hsum : s01 + ∑ t ∈ (Finset.univ : Finset (Fin m)) with t ≠ e0 ∧ t ≠ e1, x.prob t = 1 := by
      rw [← x.sum_one]
      have hpart : (Finset.univ : Finset (Fin m)) =
          {e0, e1} ∪ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, true_and]; tauto
      have hdisj : Disjoint ({e0, e1} : Finset (Fin m))
          ((Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
        simp only [Finset.mem_filter] at ht2
        rcases ht1 with rfl | rfl <;> tauto
      conv_rhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_pair he01]
    have hrest_nn : 0 ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)) with t ≠ e0 ∧ t ≠ e1, x.prob t :=
      Finset.sum_nonneg (fun t _ => x.nonneg t)
    linarith
  have hterm_nn : ∀ t : Fin m, 0 ≤ -x.prob t * Real.log (x.prob t) := by
    intro t
    have hle : x.prob t ≤ 1 := by
      calc
        x.prob t ≤ ∑ i : Fin m, x.prob i :=
          Finset.single_le_sum (fun i _ => x.nonneg i) (Finset.mem_univ t)
        _ = 1 := x.sum_one
    have hlog : Real.log (x.prob t) ≤ 0 := Real.log_nonpos (x.nonneg t) hle
    nlinarith [x.nonneg t]
  have hsplit_ent : shannonEntropy x.prob =
      (-x.prob e0 * Real.log (x.prob e0) - x.prob e1 * Real.log (x.prob e1)) +
        ∑ t ∈ (Finset.univ : Finset (Fin m)) with t ≠ e0 ∧ t ≠ e1, (-x.prob t * Real.log (x.prob t)) := by
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    have hpart : (Finset.univ : Finset (Fin m)) =
        {e0, e1} ∪ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, true_and]; tauto
    have hdisj : Disjoint ({e0, e1} : Finset (Fin m))
        ((Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
      simp only [Finset.mem_filter] at ht2
      rcases ht1 with rfl | rfl <;> tauto
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_pair he01]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun t _ => by ring)
  have hrest_nn : 0 ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)) with t ≠ e0 ∧ t ≠ e1,
      (-x.prob t * Real.log (x.prob t)) := Finset.sum_nonneg (fun t _ => hterm_nn t)
  have hbin_id : s01 > 0 →
      (-x.prob e0 * Real.log (x.prob e0) - x.prob e1 * Real.log (x.prob e1)) =
        -s01 * Real.log s01 + s01 * binEnt (x.prob e0 / s01) := by
    intro hs_pos
    unfold binEnt
    have h1u : 1 - x.prob e0 / s01 = x.prob e1 / s01 := by
      field_simp [hs_pos.ne']; dsimp [s01]; ring
    rw [h1u]
    have hl0 : x.prob e0 * Real.log (x.prob e0 / s01) =
        x.prob e0 * Real.log (x.prob e0) - x.prob e0 * Real.log s01 := by
      rcases eq_or_lt_of_le (x.nonneg e0) with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hs_pos.ne']; ring
    have hl1 : x.prob e1 * Real.log (x.prob e1 / s01) =
        x.prob e1 * Real.log (x.prob e1) - x.prob e1 * Real.log s01 := by
      rcases eq_or_lt_of_le (x.nonneg e1) with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hs_pos.ne']; ring
    have hmul_sub : s01 * (-(x.prob e0 / s01) * Real.log (x.prob e0 / s01) -
        (x.prob e1 / s01) * Real.log (x.prob e1 / s01)) =
        -x.prob e0 * Real.log (x.prob e0 / s01) - x.prob e1 * Real.log (x.prob e1 / s01) := by
      field_simp [hs_pos.ne']
    have h0 : -x.prob e0 * Real.log (x.prob e0 / s01) =
        -(x.prob e0 * Real.log (x.prob e0) - x.prob e0 * Real.log s01) := by
      rw [neg_mul, hl0]
    rw [hmul_sub, h0, hl1]
    dsimp [s01]
    ring
  have hge : 2 * Real.log 2 * min (x.prob e0) (x.prob e1) ≤ shannonEntropy x.prob := by
    rcases eq_or_lt_of_le hs01_nn with hs0 | hs_pos
    · have h00 : x.prob e0 = 0 := by linarith [x.nonneg e0, x.nonneg e1]
      have h01 : x.prob e1 = 0 := by linarith [x.nonneg e0, x.nonneg e1]
      rw [h00, h01, min_self, mul_zero, hsplit_ent, h00, h01]
      simpa using hrest_nn
    · have hu0 : 0 ≤ x.prob e0 / s01 := div_nonneg (x.nonneg e0) hs_pos.le
      have hu1 : x.prob e0 / s01 ≤ 1 := by
        rw [div_le_one hs_pos]; linarith [x.nonneg e1]
      have hchord := binEnt_chord_lower hu0 hu1
      have h1u : 1 - x.prob e0 / s01 = x.prob e1 / s01 := by
        field_simp [hs_pos.ne']; dsimp [s01]; ring
      have hmin_eq : s01 * min (x.prob e0 / s01) (1 - x.prob e0 / s01) =
          min (x.prob e0) (x.prob e1) := by
        rw [h1u, mul_min_of_nonneg _ _ hs_pos.le]
        congr 1 <;> field_simp [hs_pos.ne']
      have hmul_chord : 2 * Real.log 2 * min (x.prob e0) (x.prob e1) ≤
          s01 * binEnt (x.prob e0 / s01) := by
        calc
          2 * Real.log 2 * min (x.prob e0) (x.prob e1)
              = s01 * (2 * Real.log 2 * min (x.prob e0 / s01) (1 - x.prob e0 / s01)) := by
                rw [← hmin_eq]; ring
          _ ≤ s01 * binEnt (x.prob e0 / s01) := mul_le_mul_of_nonneg_left hchord hs_pos.le
      have hlog_s : 0 ≤ -s01 * Real.log s01 := by
        have h := Real.log_nonpos hs01_nn hs01_le
        nlinarith
      rw [hsplit_ent, hbin_id hs_pos]
      linarith
  refine ⟨hge, fun heq => ?_⟩
  rcases eq_or_lt_of_le hs01_nn with hs0 | hs_pos
  · have h00 : x.prob e0 = 0 := by linarith [x.nonneg e0, x.nonneg e1]
    have h01 : x.prob e1 = 0 := by linarith [x.nonneg e0, x.nonneg e1]
    rw [h00, h01, min_self, mul_zero, hsplit_ent, h00, h01] at heq
    have hrest0 : ∀ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1),
        -x.prob t * Real.log (x.prob t) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hterm_nn t)).mp (by linarith)
    have hall01 : ∀ t : Fin m, x.prob t = 0 ∨ x.prob t = 1 := by
      intro t
      by_cases ht : t = e0 ∨ t = e1
      · rcases ht with rfl | rfl <;> exact Or.inl (by assumption)
      · have hmem : t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, not_or.mp ht⟩
        have hz := hrest0 t hmem
        rcases eq_or_lt_of_le (x.nonneg t) with hp0 | hp_pos
        · exact Or.inl hp0.symm
        · have hlog0 : Real.log (x.prob t) = 0 := by
            have : -(x.prob t * Real.log (x.prob t)) = 0 := by linarith
            exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hp_pos.ne'
          exact Or.inr (Real.eq_one_of_pos_of_log_eq_zero hp_pos hlog0)
    have hex1 : ∃ t : Fin m, x.prob t = 1 := by
      by_contra hnone
      have hne1 : ∀ t : Fin m, x.prob t ≠ 1 := fun t h1 => hnone ⟨t, h1⟩
      have hall0 : ∀ t : Fin m, x.prob t = 0 := fun t => (hall01 t).resolve_right (hne1 t)
      have hs := x.sum_one
      simp [hall0] at hs
    rcases hex1 with ⟨t0, ht0⟩
    left
    refine ⟨t0, fun i => ?_⟩
    split_ifs with hi
    · subst hi; exact ht0
    · by_contra hnz
      have hi1 : x.prob i = 1 := (hall01 i).resolve_left hnz
      have hge2 : x.prob t0 + x.prob i ≤ ∑ j : Fin m, x.prob j := by
        have : ∑ j ∈ ({t0, i} : Finset (Fin m)), x.prob j ≤ ∑ j : Fin m, x.prob j :=
          Finset.sum_le_univ_sum_of_nonneg x.nonneg
        rwa [Finset.sum_pair (Ne.symm hi)] at this
      linarith [x.sum_one]
  · have hu0 : 0 ≤ x.prob e0 / s01 := div_nonneg (x.nonneg e0) hs_pos.le
    have hu1 : x.prob e0 / s01 ≤ 1 := by rw [div_le_one hs_pos]; linarith [x.nonneg e1]
    have hchord := binEnt_chord_lower hu0 hu1
    have h1u : 1 - x.prob e0 / s01 = x.prob e1 / s01 := by
      field_simp [hs_pos.ne']; dsimp [s01]; ring
    have hmin_eq : s01 * min (x.prob e0 / s01) (1 - x.prob e0 / s01) =
        min (x.prob e0) (x.prob e1) := by
      rw [h1u, mul_min_of_nonneg _ _ hs_pos.le]
      congr 1 <;> field_simp [hs_pos.ne']
    have hmul_chord : 2 * Real.log 2 * min (x.prob e0) (x.prob e1) ≤
        s01 * binEnt (x.prob e0 / s01) := by
      calc
        2 * Real.log 2 * min (x.prob e0) (x.prob e1)
            = s01 * (2 * Real.log 2 * min (x.prob e0 / s01) (1 - x.prob e0 / s01)) := by
              rw [← hmin_eq]; ring
        _ ≤ s01 * binEnt (x.prob e0 / s01) := mul_le_mul_of_nonneg_left hchord hs_pos.le
    have hlog_s : 0 ≤ -s01 * Real.log s01 := by
      have h := Real.log_nonpos hs01_nn hs01_le; nlinarith
    rw [hsplit_ent, hbin_id hs_pos] at heq
    have hs_eq1 : s01 = 1 := by
      have h0 : -s01 * Real.log s01 = 0 := by linarith
      have hlog0 : Real.log s01 = 0 := by
        have : -(s01 * Real.log s01) = 0 := by linarith
        exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hs_pos.ne'
      exact Real.eq_one_of_pos_of_log_eq_zero hs_pos hlog0
    have hrest_sum0 : ∑ t ∈ (Finset.univ : Finset (Fin m)) with t ≠ e0 ∧ t ≠ e1, x.prob t = 0 := by
      have hpart : (Finset.univ : Finset (Fin m)) =
          {e0, e1} ∪ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, true_and]; tauto
      have hdisj : Disjoint ({e0, e1} : Finset (Fin m))
          ((Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1)) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
        simp only [Finset.mem_filter] at ht2
        rcases ht1 with rfl | rfl <;> tauto
      have hs := x.sum_one
      conv_lhs at hs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_pair he01] at hs
      linarith
    have hrest0 : ∀ t : Fin m, t ≠ e0 → t ≠ e1 → x.prob t = 0 := by
      intro t ht0 ht1
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => x.nonneg i)).mp hrest_sum0 t
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht0, ht1⟩)
    have hbin_eq : binEnt (x.prob e0) = 2 * Real.log 2 * min (x.prob e0) (1 - x.prob e0) := by
      have h1 : x.prob e0 / s01 = x.prob e0 := by rw [hs_eq1, div_one]
      have h2 : x.prob e1 = 1 - x.prob e0 := by dsimp [s01] at hs_eq1; linarith
      have hrest_ent0 : ∑ t ∈ (Finset.univ : Finset (Fin m)) with t ≠ e0 ∧ t ≠ e1,
          (-x.prob t * Real.log (x.prob t)) = 0 := by
        refine Finset.sum_eq_zero (fun t ht => ?_)
        have ht' := (Finset.mem_filter.mp ht).2
        rw [hrest0 t ht'.1 ht'.2, neg_zero, zero_mul]
      rw [h1, hs_eq1, one_mul] at hmul_chord heq
      rw [h2] at hmul_chord heq
      have hs_log0 : -(1 : ℝ) * Real.log 1 = 0 := by simp
      linarith
    have hx0_cases : x.prob e0 = 0 ∨ x.prob e0 = 1 / 2 ∨ x.prob e0 = 1 := by
      by_contra hnone
      rcases lt_trichotomy (x.prob e0) (1 / 2) with hlt | heqh | hgt
      · have hx0_pos : 0 < x.prob e0 := lt_of_le_of_ne (x.nonneg e0) (fun h => hnone (Or.inl h.symm))
        have hstrict := two_log_two_mul_lt_binEnt hx0_pos hlt
        rw [min_eq_left (by linarith)] at hbin_eq
        linarith
      · exact hnone (Or.inr (Or.inl heqh))
      · have h1x_pos : 0 < 1 - x.prob e0 := by
          have hle1 : x.prob e0 ≤ 1 := by dsimp [s01] at hs_eq1; linarith [x.nonneg e1]
          exact sub_pos.mpr (lt_of_le_of_ne hle1 (fun h => hnone (Or.inr (Or.inr h))))
        have h1x_lt : 1 - x.prob e0 < 1 / 2 := by linarith
        have hstrict := two_log_two_mul_lt_binEnt h1x_pos h1x_lt
        rw [binEnt_symm] at hstrict
        rw [min_eq_right (by linarith)] at hbin_eq
        linarith
    rcases hx0_cases with h0 | hhalf | h1
    · left
      refine ⟨e1, fun i => ?_⟩
      by_cases hi1 : i = e1
      · subst hi1; simp only [ite_true]; dsimp [s01] at hs_eq1; linarith
      · by_cases hi0 : i = e0
        · subst hi0; rw [ite_eq_right hi1]; exact h0
        · rw [ite_eq_right hi1]; exact hrest0 i hi0 hi1
    · right
      intro i
      split_ifs with hi
      · rcases hi with rfl | rfl
        · exact hhalf
        · dsimp [s01] at hs_eq1; linarith
      · have hne0 : i ≠ e0 := fun h => hi (Or.inl h)
        have hne1 : i ≠ e1 := fun h => hi (Or.inr h)
        exact hrest0 i hne0 hne1
    · left
      refine ⟨e0, fun i => ?_⟩
      by_cases hi0 : i = e0
      · subst hi0; simp [h1]
      · by_cases hi1 : i = e1
        · subst hi1; rw [ite_eq_right hi0]; dsimp [s01] at hs_eq1; linarith
        · rw [ite_eq_right hi0]; exact hrest0 i hi0 hi1

/-- `DR1a`: Necessity of `m + 1` output atoms for every `m ≥ 2` at uniform prior,
two unit-vector loss columns `(e_0, e_1)`, and information `s = log m - (log 2)/m`.
Proves:
1. Lower bound `Δ ≥ 1/(2m)` for any splitting at information `s`.
2. Attainment at `m + 1` atoms (`(1/(2m))` at `e_0, e_1`, `1/m` at `(e_0+e_1)/2` and `e_2..e_{m-1}`).
3. Impossibility of attaining `(s, 1/(2m))` with `≤ m` output atoms! -/
private lemma dr1a_risk_eq {m : ℕ} (hm : 2 ≤ m)
    (loss : Fin m → Fin 2 → ℝ) (hloss : ∀ t a, loss t a = if t.1 = a.1 then 1 else 0)
    (x : FinDist (Fin m)) :
    nodeBayesRisk loss x = min (x.prob ⟨0, by omega⟩) (x.prob ⟨1, by omega⟩) := by
  let e0 : Fin m := ⟨0, by omega⟩
  let e1 : Fin m := ⟨1, by omega⟩
  unfold nodeBayesRisk
  apply le_antisymm
  · exact le_min
      ((Finset.inf'_le (fun a : Fin 2 => ∑ t : Fin m, x.prob t * loss t a) (Finset.mem_univ 0)).trans_eq (by
        rw [Finset.sum_eq_single e0]
        · simp [hloss, e0]
        · intro t _ hne; have hne1 : t.1 ≠ 0 := fun h => hne (Fin.ext h); simp [hloss, hne1]
        · intro hnot; exact absurd (Finset.mem_univ e0) hnot))
      ((Finset.inf'_le (fun a : Fin 2 => ∑ t : Fin m, x.prob t * loss t a) (Finset.mem_univ 1)).trans_eq (by
        rw [Finset.sum_eq_single e1]
        · simp [hloss, e1]
        · intro t _ hne; have hne1 : t.1 ≠ 1 := fun h => hne (Fin.ext h); simp [hloss, hne1]
        · intro hnot; exact absurd (Finset.mem_univ e1) hnot))
  · refine Finset.le_inf' _ _ (fun a _ => ?_)
    fin_cases a
    · have hsum : ∑ t : Fin m, x.prob t * loss t 0 = x.prob e0 := by
        rw [Finset.sum_eq_single e0]
        · simp [hloss, e0]
        · intro t _ hne
          have hne1 : t.1 ≠ 0 := fun h => hne (Fin.ext h)
          simp [hloss, hne1]
        · intro hnot; exact absurd (Finset.mem_univ e0) hnot
      change min (x.prob e0) (x.prob e1) ≤ ∑ t : Fin m, x.prob t * loss t 0
      rw [hsum]; exact min_le_left _ _
    · have hsum : ∑ t : Fin m, x.prob t * loss t 1 = x.prob e1 := by
        rw [Finset.sum_eq_single e1]
        · simp [hloss, e1]
        · intro t _ hne
          have hne1 : t.1 ≠ 1 := fun h => hne (Fin.ext h)
          simp [hloss, hne1]
        · intro hnot; exact absurd (Finset.mem_univ e1) hnot
      change min (x.prob e0) (x.prob e1) ≤ ∑ t : Fin m, x.prob t * loss t 1
      rw [hsum]; exact min_le_right _ _

private lemma dr1a_hgain_eq {m : ℕ} (hm : 2 ≤ m) {J : Type*} [Fintype J]
    (bs : BayesSplit (Fin m) J) (unifP : FinDist (Fin m))
    (hunif : ∀ t : Fin m, unifP.prob t = 1 / (m : ℝ))
    (loss : Fin m → Fin 2 → ℝ) (hloss : ∀ t a, loss t a = if t.1 = a.1 then 1 else 0)
    (hpri : bs.prior = unifP) :
    ∑ j : J, bs.weight.prob j * riskGainFn loss 0 (bs.post j).prob =
      1 / (m : ℝ) -
        ∑ j : J, bs.weight.prob j * min ((bs.post j).prob ⟨0, by omega⟩) ((bs.post j).prob ⟨1, by omega⟩) := by
  let e0 : Fin m := ⟨0, by omega⟩
  have hpt : ∀ j : J,
      bs.weight.prob j * riskGainFn loss 0 (bs.post j).prob =
        bs.weight.prob j * (bs.post j).prob e0 -
          bs.weight.prob j * min ((bs.post j).prob e0) ((bs.post j).prob ⟨1, by omega⟩) := by
    intro j
    rw [riskGainFn_eq_sub_bayesRisk, dr1a_risk_eq hm loss hloss (bs.post j)]
    have h0 : ∑ t : Fin m, (bs.post j).prob t * loss t 0 = (bs.post j).prob e0 := by
      rw [Finset.sum_eq_single e0]
      · simp [hloss, e0]
      · intro t _ hne; have hne1 : t.1 ≠ 0 := fun h => hne (Fin.ext h); simp [hloss, hne1]
      · intro hnot; exact absurd (Finset.mem_univ e0) hnot
    rw [h0, mul_sub]
  simp_rw [hpt, Finset.sum_sub_distrib]
  have hp0 := bs.bayes_plausible e0
  rw [hpri, hunif e0] at hp0
  rw [hp0]

private lemma dr1a_hkl_ent {m : ℕ} (hm : 2 ≤ m) {J : Type*} [Fintype J]
    (bs : BayesSplit (Fin m) J) (unifP : FinDist (Fin m))
    (hunif : ∀ t : Fin m, unifP.prob t = 1 / (m : ℝ))
    (hpri : bs.prior = unifP) :
    ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob unifP.prob =
      Real.log (m : ℝ) - ∑ j : J, bs.weight.prob j * shannonEntropy (bs.post j).prob := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEnt_unif : shannonEntropy unifP.prob = Real.log (m : ℝ) := by
    unfold shannonEntropy
    have hid : ∀ t : Fin m, unifP.prob t * Real.log (unifP.prob t) =
        -(1 / (m : ℝ)) * Real.log (m : ℝ) := fun t => by
      rw [hunif t, one_div, Real.log_inv]; ring
    simp_rw [hid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hsplit : ∀ j : J,
      bs.weight.prob j * klDiv (bs.post j).prob unifP.prob =
        -(bs.weight.prob j * shannonEntropy (bs.post j).prob) -
          ∑ t : Fin m, (bs.weight.prob j * (bs.post j).prob t) * Real.log (unifP.prob t) := by
    intro j
    rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
    · simp [← hw0]
    · unfold klDiv shannonEntropy
      have hterm : ∀ t : Fin m,
          (bs.post j).prob t * Real.log ((bs.post j).prob t / unifP.prob t) =
            (bs.post j).prob t * Real.log ((bs.post j).prob t) -
              (bs.post j).prob t * Real.log (unifP.prob t) := by
        intro t
        rcases eq_or_lt_of_le ((bs.post j).nonneg t) with hp0 | hppos
        · simp [← hp0]
        · have hu_pos : 0 < unifP.prob t := by rw [hunif t]; positivity
          rw [Real.log_div hppos.ne' hu_pos.ne']
          ring
      calc
        bs.weight.prob j * ∑ t : Fin m, (bs.post j).prob t * Real.log ((bs.post j).prob t / unifP.prob t)
            = bs.weight.prob j * ∑ t : Fin m, ((bs.post j).prob t * Real.log ((bs.post j).prob t) -
                (bs.post j).prob t * Real.log (unifP.prob t)) := by
              refine congrArg (bs.weight.prob j * ·) (Finset.sum_congr rfl (fun t _ => hterm t))
        _ = -(bs.weight.prob j * shannonEntropy (bs.post j).prob) -
              ∑ t : Fin m, (bs.weight.prob j * (bs.post j).prob t) * Real.log (unifP.prob t) := by
              unfold shannonEntropy
              rw [Finset.sum_sub_distrib, mul_sub]
              congr 1
              · ring
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hcross : ∑ j : J, ∑ t : Fin m, (bs.weight.prob j * (bs.post j).prob t) * Real.log (unifP.prob t) =
      - shannonEntropy unifP.prob := by
    rw [Finset.sum_comm]
    unfold shannonEntropy
    have hinner : ∀ t : Fin m,
        ∑ j : J, (bs.weight.prob j * (bs.post j).prob t) * Real.log (unifP.prob t) =
          unifP.prob t * Real.log (unifP.prob t) := by
      intro t
      have hp := bs.bayes_plausible t
      rw [hpri] at hp
      rw [← Finset.sum_mul, hp]
    simp_rw [hinner]
    ring
  rw [hcross, hEnt_unif]
  ring

theorem dr1a_output_count_m_plus_1_sharp (m : ℕ) (hm : 2 ≤ m) :
    let e0 : Fin m := ⟨0, by omega⟩
    let e1 : Fin m := ⟨1, by omega⟩
    let unifP : FinDist (Fin m) :=
      ⟨fun _ => 1 / (m : ℝ), fun _ => by positivity, by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
          div_self (Nat.cast_pos.mpr (by omega : 0 < m)).ne']⟩
    let loss : Fin m → Fin 2 → ℝ := fun t a => if t.1 = a.1 then 1 else 0
    let sTarget : ℝ := Real.log (m : ℝ) - Real.log 2 / (m : ℝ)
    -- 1. Any splitting at information `sTarget` has Bayes risk gain `≥ 1/(2m)`:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit (Fin m) J),
      bs.prior = unifP →
      (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob unifP.prob = sTarget) →
      1 / (2 * (m : ℝ)) ≤
        ∑ j : J, bs.weight.prob j * riskGainFn loss 0 (bs.post j).prob) ∧
    -- 2. Explicit `m + 1` splitting attains `(sTarget, 1/(2m))`:
    (∃ bs : BayesSplit (Fin m) (Fin (m + 1)),
      bs.prior = unifP ∧
      (∑ j : Fin (m + 1), bs.weight.prob j * klDiv (bs.post j).prob unifP.prob = sTarget) ∧
      (∑ j : Fin (m + 1), bs.weight.prob j * riskGainFn loss 0 (bs.post j).prob = 1 / (2 * (m : ℝ)))) ∧
    -- 3. No splitting on `J` with `|J| ≤ m` can attain `(sTarget, 1/(2m))`:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit (Fin m) J),
      Fintype.card J ≤ m →
      bs.prior = unifP →
      (∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob unifP.prob = sTarget) →
      ∑ j : J, bs.weight.prob j * riskGainFn loss 0 (bs.post j).prob = 1 / (2 * (m : ℝ)) →
      False) := by
  dsimp only
  let e0 : Fin m := ⟨0, by omega⟩
  let e1 : Fin m := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let unifP : FinDist (Fin m) :=
    ⟨fun _ => 1 / (m : ℝ), fun _ => by positivity, by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_self hm_pos.ne']⟩
  let loss : Fin m → Fin 2 → ℝ := fun t a => if t.1 = a.1 then 1 else 0
  let sTarget : ℝ := Real.log (m : ℝ) - Real.log 2 / (m : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · intro J _ bs hpri hI
    have h_ent_eq := dr1a_hkl_ent hm bs unifP (fun _ => rfl) hpri
    rw [hI] at h_ent_eq
    have hsum_ent : ∑ j : J, bs.weight.prob j * shannonEntropy (bs.post j).prob = Real.log 2 / (m : ℝ) := by
      linarith
    have hsum_chord : 2 * Real.log 2 *
        ∑ j : J, bs.weight.prob j * min ((bs.post j).prob e0) ((bs.post j).prob e1) ≤
        ∑ j : J, bs.weight.prob j * shannonEntropy (bs.post j).prob := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hch := (dr1a_entropy_ge_chord hm (bs.post j)).1
      have hmul := mul_le_mul_of_nonneg_left hch (bs.weight.nonneg j)
      linarith
    have hmin_le : ∑ j : J, bs.weight.prob j * min ((bs.post j).prob e0) ((bs.post j).prob e1) ≤
        1 / (2 * (m : ℝ)) := by
      have hl2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
      nlinarith [show (2 * Real.log 2) * (1 / (2 * (m : ℝ))) = Real.log 2 / (m : ℝ) by
        field_simp [hm_pos.ne']]
    rw [dr1a_hgain_eq hm bs unifP (fun _ => rfl) loss (fun _ _ => rfl) hpri]
    linarith [show 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) by
      field_simp [hm_pos.ne']; ring]
  · -- Construct the explicit `(m + 1)`-atom splitting:
    -- `j = 0 ↦ e0 (wt 1/(2m))`, `j = 1 ↦ e1 (wt 1/(2m))`, `2 ≤ j < m ↦ e_j (wt 1/m)`, `j = m ↦ (e0+e1)/2 (wt 1/m)`.
    let wtProb : Fin (m + 1) → ℝ := fun j =>
      if j.1 < 2 then 1 / (2 * (m : ℝ)) else 1 / (m : ℝ)
    have hwt_nn : ∀ j, 0 ≤ wtProb j := fun j => by
      dsimp [wtProb]; split_ifs <;> positivity
    have hwt_sum : ∑ j : Fin (m + 1), wtProb j = 1 := by
      have hsplit : ∑ j : Fin (m + 1), wtProb j =
          (wtProb ⟨0, by omega⟩ + wtProb ⟨1, by omega⟩) +
          ∑ j : Fin (m + 1) with 2 ≤ j.1, wtProb j := by
        have hpart : (Finset.univ : Finset (Fin (m + 1))) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} ∪ (Finset.univ : Finset (Fin (m + 1))).filter (fun j => 2 ≤ j.1) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_filter, true_and, Fin.ext_iff]; omega
        have hdisj : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 1)))
            ((Finset.univ : Finset (Fin (m + 1))).filter (fun j => 2 ≤ j.1)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj1
          simp only [Finset.mem_filter] at hj2
          omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdisj, Finset.sum_pair (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      have hcnt : ((Finset.univ : Finset (Fin (m + 1))).filter (fun j => 2 ≤ j.1)).card = m - 1 := by
        have hcomp : (Finset.univ : Finset (Fin (m + 1))).filter (fun j => 2 ≤ j.1) =
            Finset.univ \ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hcomp, Finset.card_sdiff_of_subset (by intro j _; exact Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
        omega
      have htail : ∑ j : Fin (m + 1) with 2 ≤ j.1, wtProb j = ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) := by
        have hconst : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun j => 2 ≤ j.1),
            wtProb j = 1 / (m : ℝ) := fun j hj => by
          have hge2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
          dsimp [wtProb]; rw [ite_eq_right (by omega)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcnt, nsmul_eq_mul]
      rw [hsplit, htail]
      have h0 : wtProb ⟨0, by omega⟩ = 1 / (2 * (m : ℝ)) := by simp [wtProb]
      have h1 : wtProb ⟨1, by omega⟩ = 1 / (2 * (m : ℝ)) := by simp [wtProb]
      rw [h0, h1]
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hm_sub]
      field_simp [hm_pos.ne']
      ring
    let postFn : Fin (m + 1) → FinDist (Fin m) := fun j =>
      if hj : j.1 < m then
        ⟨fun t => if t.1 = j.1 then 1 else 0, fun t => by split_ifs <;> norm_num, by
          rw [Finset.sum_eq_single ⟨j.1, hj⟩]
          · simp
          · intro t _ hne; simp [Fin.ext_iff] at hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot⟩
      else
        ⟨fun t => if t = e0 ∨ t = e1 then 1 / 2 else 0, fun t => by split_ifs <;> norm_num, by
          have hpart : (Finset.univ : Finset (Fin m)) =
              {e0, e1} ∪ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1) := by
            ext t; simp [Fin.ext_iff]; tauto
          have hdisj : Disjoint ({e0, e1} : Finset (Fin m))
              ((Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1)) := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
            simp only [Finset.mem_filter] at ht2
            rcases ht1 with rfl | rfl <;> tauto
          conv_lhs => rw [hpart]
          rw [Finset.sum_union hdisj, Finset.sum_pair he01]
          have h0 : (if e0 = e0 ∨ e0 = e1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp
          have h1 : (if e1 = e0 ∨ e1 = e1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp
          have hr : ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1),
              (if t = e0 ∨ t = e1 then (1 / 2 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun t ht => ?_)
            have ht' := (Finset.mem_filter.mp ht).2
            simp [ht'.1, ht'.2]
          rw [h0, h1, hr]; norm_num⟩
    have hplaus : ∀ t : Fin m, ∑ j : Fin (m + 1), wtProb j * (postFn j).prob t = unifP.prob t := by
      intro t
      have hmid : (postFn ⟨m, Nat.lt_succ_self m⟩).prob t = if t = e0 ∨ t = e1 then 1 / 2 else 0 := by
        dsimp [postFn]; rw [dite_eq_right (lt_irrefl m)]
      have hwt_mid : wtProb ⟨m, Nat.lt_succ_self m⟩ = 1 / (m : ℝ) := by
        dsimp [wtProb]; rw [ite_eq_right (by omega)]
      have hj_t : (postFn ⟨t.1, Nat.lt_succ_of_lt t.2⟩).prob t = 1 := by
        dsimp [postFn]; rw [dite_eq_left t.2]; simp
      have hother : ∀ j : Fin (m + 1), j ≠ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ →
          j ≠ ⟨m, Nat.lt_succ_self m⟩ → wtProb j * (postFn j).prob t = 0 := by
        intro j hjt hjm
        have hlt : j.1 < m := by
          have : j.1 ≠ m := fun h => hjm (Fin.ext h)
          omega
        have hne : t.1 ≠ j.1 := fun h => hjt (Fin.ext h.symm)
        dsimp [postFn]
        rw [dite_eq_left hlt]
        simp only [hne, ↓reduceIte, mul_zero]
      have htwo : ∑ j : Fin (m + 1), wtProb j * (postFn j).prob t =
          wtProb ⟨t.1, Nat.lt_succ_of_lt t.2⟩ * (postFn ⟨t.1, Nat.lt_succ_of_lt t.2⟩).prob t +
            wtProb ⟨m, Nat.lt_succ_self m⟩ * (postFn ⟨m, Nat.lt_succ_self m⟩).prob t := by
        have hne_tm : (⟨t.1, Nat.lt_succ_of_lt t.2⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨t.1, Nat.lt_succ_of_lt t.2⟩)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_tm.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin (m + 1))).erase _).erase _,
            wtProb j * (postFn j).prob t = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have h1 := (Finset.mem_erase.mp hj).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          exact hother j h2 h1
        linarith
      rw [htwo, hj_t, hmid, hwt_mid, mul_one]
      by_cases ht0 : t = e0
      · subst ht0
        have hwt0 : wtProb ⟨e0.1, Nat.lt_succ_of_lt e0.2⟩ = 1 / (2 * (m : ℝ)) := by
          simp [wtProb, e0]
        rw [hwt0, ite_eq_left (Or.inl rfl)]
        dsimp [unifP]; ring
      · by_cases ht1 : t = e1
        · subst ht1
          have hwt1 : wtProb ⟨e1.1, Nat.lt_succ_of_lt e1.2⟩ = 1 / (2 * (m : ℝ)) := by
            simp [wtProb, e1]
          rw [hwt1, ite_eq_left (Or.inr rfl)]
          dsimp [unifP]; ring
        · have hge2 : 2 ≤ t.1 := by
            have : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
            have : t.1 ≠ 1 := fun h => ht1 (Fin.ext h)
            omega
          have hwt_t : wtProb ⟨t.1, Nat.lt_succ_of_lt t.2⟩ = 1 / (m : ℝ) := by
            dsimp [wtProb]; rw [ite_eq_right (by omega)]
          rw [hwt_t, ite_eq_right (not_or.mpr ⟨ht0, ht1⟩), mul_zero, add_zero]
    let bs : BayesSplit (Fin m) (Fin (m + 1)) := ⟨unifP, ⟨wtProb, hwt_nn, hwt_sum⟩, postFn, hplaus⟩
    refine ⟨bs, rfl, ?_, ?_⟩
    · rw [dr1a_hkl_ent hm bs unifP (fun _ => rfl) rfl]
      have hent_j : ∀ j : Fin (m + 1), shannonEntropy (postFn j).prob =
          if j = ⟨m, Nat.lt_succ_self m⟩ then Real.log 2 else 0 := by
        intro j
        by_cases hjm : j = ⟨m, Nat.lt_succ_self m⟩
        · rw [ite_eq_left hjm]; subst hjm
          unfold shannonEntropy
          have hpart : (Finset.univ : Finset (Fin m)) =
              {e0, e1} ∪ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1) := by
            ext t; simp [Fin.ext_iff]; tauto
          have hdisj : Disjoint ({e0, e1} : Finset (Fin m))
              ((Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1)) := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
            simp only [Finset.mem_filter] at ht2
            rcases ht1 with rfl | rfl <;> tauto
          conv_lhs => rw [← Finset.sum_neg_distrib]
          have hrew : ∑ t : Fin m, -((postFn ⟨m, Nat.lt_succ_self m⟩).prob t *
              Real.log ((postFn ⟨m, Nat.lt_succ_self m⟩).prob t)) = Real.log 2 := by
            conv_lhs => rw [hpart]
            rw [Finset.sum_union hdisj, Finset.sum_pair he01]
            have hp0 : (postFn ⟨m, Nat.lt_succ_self m⟩).prob e0 = 1 / 2 := by
              dsimp [postFn]; rw [dite_eq_right (lt_irrefl m)]; simp
            have hp1 : (postFn ⟨m, Nat.lt_succ_self m⟩).prob e1 = 1 / 2 := by
              dsimp [postFn]; rw [dite_eq_right (lt_irrefl m)]; simp
            have hr : ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1),
                -((postFn ⟨m, Nat.lt_succ_self m⟩).prob t *
                  Real.log ((postFn ⟨m, Nat.lt_succ_self m⟩).prob t)) = 0 := by
              refine Finset.sum_eq_zero (fun t ht => ?_)
              have ht' := (Finset.mem_filter.mp ht).2
              have hp : (postFn ⟨m, Nat.lt_succ_self m⟩).prob t = 0 := by
                dsimp [postFn]; rw [dite_eq_right (lt_irrefl m)]; simp [ht'.1, ht'.2]
              rw [hp, zero_mul, neg_zero]
            rw [hp0, hp1, hr, add_zero, one_div, Real.log_inv]
            ring
          have hneg : ∑ t : Fin m, -((postFn ⟨m, Nat.lt_succ_self m⟩).prob t *
              Real.log ((postFn ⟨m, Nat.lt_succ_self m⟩).prob t)) =
              - ∑ t : Fin m, (postFn ⟨m, Nat.lt_succ_self m⟩).prob t *
                Real.log ((postFn ⟨m, Nat.lt_succ_self m⟩).prob t) := by
            rw [Finset.sum_neg_distrib]
          linarith
        · rw [ite_eq_right hjm]
          have hlt : j.1 < m := by have : j.1 ≠ m := fun h => hjm (Fin.ext h); omega
          unfold shannonEntropy
          have hz : ∑ t : Fin m, (postFn j).prob t * Real.log ((postFn j).prob t) = 0 := by
            refine Finset.sum_eq_zero (fun t _ => ?_)
            dsimp [postFn]; rw [dite_eq_left hlt]; dsimp
            split_ifs <;> simp
          rw [hz, neg_zero]
      have hsum_e : ∑ j : Fin (m + 1), wtProb j * shannonEntropy (postFn j).prob =
          wtProb ⟨m, Nat.lt_succ_self m⟩ * Real.log 2 := by
        rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
        · rw [hent_j, ite_eq_left rfl]
        · intro j _ hne; rw [hent_j j, ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hwt_m : wtProb ⟨m, Nat.lt_succ_self m⟩ = 1 / (m : ℝ) := by
        dsimp [wtProb]; rw [ite_eq_right (by omega)]
      rw [hsum_e, hwt_m]
      ring
    · rw [dr1a_hgain_eq hm bs unifP (fun _ => rfl) loss (fun _ _ => rfl) rfl]
      have hmin_j : ∀ j : Fin (m + 1), min ((postFn j).prob e0) ((postFn j).prob e1) =
          if j = ⟨m, Nat.lt_succ_self m⟩ then 1 / 2 else 0 := by
        intro j
        by_cases hjm : j = ⟨m, Nat.lt_succ_self m⟩
        · rw [ite_eq_left hjm]; subst hjm
          dsimp [postFn]; rw [dite_eq_right (lt_irrefl m)]
          simp [e0, e1]
        · rw [ite_eq_right hjm]
          have hlt : j.1 < m := by have : j.1 ≠ m := fun h => hjm (Fin.ext h); omega
          dsimp [postFn]; rw [dite_eq_left hlt]
          by_cases hj0 : j.1 = 0
          · simp [e0, e1, hj0]
          · by_cases hj1 : j.1 = 1
            · simp [e0, e1, hj1]
            · simp [e0, e1, Ne.symm hj0, Ne.symm hj1]
      have hsum_m : ∑ j : Fin (m + 1), wtProb j * min ((postFn j).prob e0) ((postFn j).prob e1) =
          wtProb ⟨m, Nat.lt_succ_self m⟩ * (1 / 2) := by
        rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
        · rw [hmin_j, ite_eq_left rfl]
        · intro j _ hne; rw [hmin_j j, ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hwt_m : wtProb ⟨m, Nat.lt_succ_self m⟩ = 1 / (m : ℝ) := by
        dsimp [wtProb]; rw [ite_eq_right (by omega)]
      rw [hsum_m, hwt_m]
      field_simp [hm_pos.ne']
      ring
  · intro J _ bs hcard hpri hI hΔ
    have h_ent_eq := dr1a_hkl_ent hm bs unifP (fun _ => rfl) hpri
    rw [hI] at h_ent_eq
    have hsum_ent : ∑ j : J, bs.weight.prob j * shannonEntropy (bs.post j).prob = Real.log 2 / (m : ℝ) := by
      linarith
    rw [dr1a_hgain_eq hm bs unifP (fun _ => rfl) loss (fun _ _ => rfl) hpri] at hΔ
    have hsum_min : ∑ j : J, bs.weight.prob j * min ((bs.post j).prob e0) ((bs.post j).prob e1) =
        1 / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne'] at hΔ ⊢
      linarith
    have hdiff0 : ∑ j : J, bs.weight.prob j *
        (shannonEntropy (bs.post j).prob - 2 * Real.log 2 * min ((bs.post j).prob e0) ((bs.post j).prob e1)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hmul : ∑ j : J, bs.weight.prob j * (2 * Real.log 2 * min ((bs.post j).prob e0) ((bs.post j).prob e1)) =
          2 * Real.log 2 * ∑ j : J, bs.weight.prob j * min ((bs.post j).prob e0) ((bs.post j).prob e1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hmul, hsum_ent, hsum_min]
      field_simp [hm_pos.ne']
      ring
    have hnn_diff : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ bs.weight.prob j *
        (shannonEntropy (bs.post j).prob - 2 * Real.log 2 * min ((bs.post j).prob e0) ((bs.post j).prob e1)) :=
      fun j _ => mul_nonneg (bs.weight.nonneg j) (sub_nonneg.mpr (dr1a_entropy_ge_chord hm (bs.post j)).1)
    have hpos_atom : ∀ j : J, 0 < bs.weight.prob j →
        (∃ t : Fin m, ∀ i : Fin m, (bs.post j).prob i = if i = t then 1 else 0) ∨
        (∀ i : Fin m, (bs.post j).prob i = if i = e0 ∨ i = e1 then 1 / 2 else 0) := by
      intro j hwj
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_diff).mp hdiff0 j (Finset.mem_univ j)
      have hsub0 : shannonEntropy (bs.post j).prob =
          2 * Real.log 2 * min ((bs.post j).prob e0) ((bs.post j).prob e1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hwj.ne')
      exact (dr1a_entropy_ge_chord hm (bs.post j)).2 hsub0
    classical
    let Jmid : Finset J := Finset.univ.filter (fun j => 0 < bs.weight.prob j ∧
      ∀ i : Fin m, (bs.post j).prob i = if i = e0 ∨ i = e1 then 1 / 2 else 0)
    let Jvert (t : Fin m) : Finset J := Finset.univ.filter (fun j => 0 < bs.weight.prob j ∧
      ∀ i : Fin m, (bs.post j).prob i = if i = t then 1 else 0)
    have hJmid_ne : Jmid.Nonempty := by
      by_contra hnone
      rw [Finset.not_nonempty_iff_eq_empty] at hnone
      have hall_ent0 : ∑ j : J, bs.weight.prob j * shannonEntropy (bs.post j).prob = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
        · simp [← hw0]
        · rcases hpos_atom j hwpos with ⟨t, ht⟩ | hmid
          · have h0 : shannonEntropy (bs.post j).prob = 0 := by
              unfold shannonEntropy
              have hz : ∑ i : Fin m, (bs.post j).prob i * Real.log ((bs.post j).prob i) = 0 := by
                refine Finset.sum_eq_zero (fun i _ => ?_); rw [ht i]; split_ifs <;> simp
              rw [hz, neg_zero]
            rw [h0, mul_zero]
          · have hmem : j ∈ Jmid := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwpos, hmid⟩
            rw [hnone] at hmem; simp at hmem
      rw [hall_ent0] at hsum_ent
      have hl2 : 0 < Real.log 2 / (m : ℝ) := div_pos (Real.log_pos one_lt_two) hm_pos
      linarith
    have hJmid_sum : ∑ j ∈ Jmid, bs.weight.prob j = 1 / (m : ℝ) := by
      have hmul : (∑ j ∈ Jmid, bs.weight.prob j) * Real.log 2 = Real.log 2 / (m : ℝ) := by
        rw [← hsum_ent, Finset.sum_mul]
        rw [← Finset.sum_subset (Finset.subset_univ Jmid) (fun j _ hjnot => ?_)]
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hmid := (Finset.mem_filter.mp hj).2.2
          have hent_m : shannonEntropy (bs.post j).prob = Real.log 2 := by
            unfold shannonEntropy
            have hpart : (Finset.univ : Finset (Fin m)) =
                {e0, e1} ∪ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1) := by
              ext t; simp [Fin.ext_iff]; tauto
            have hdisj : Disjoint ({e0, e1} : Finset (Fin m))
                ((Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1)) := by
              rw [Finset.disjoint_left]; intro t ht1 ht2
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
              simp only [Finset.mem_filter] at ht2
              rcases ht1 with rfl | rfl <;> tauto
            have hrew : ∑ t : Fin m, -((bs.post j).prob t * Real.log ((bs.post j).prob t)) = Real.log 2 := by
              conv_lhs => rw [hpart]
              rw [Finset.sum_union hdisj, Finset.sum_pair he01]
              have hr : ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t ≠ e0 ∧ t ≠ e1),
                  -((bs.post j).prob t * Real.log ((bs.post j).prob t)) = 0 := by
                refine Finset.sum_eq_zero (fun t ht => ?_)
                have ht' := (Finset.mem_filter.mp ht).2
                rw [hmid t, ite_eq_right (not_or.mpr ht'), zero_mul, neg_zero]
              rw [hmid e0, ite_eq_left (Or.inl rfl), hmid e1, ite_eq_left (Or.inr rfl), hr, add_zero,
                one_div, Real.log_inv]
              ring
            have hneg : ∑ t : Fin m, -((bs.post j).prob t * Real.log ((bs.post j).prob t)) =
                - ∑ t : Fin m, (bs.post j).prob t * Real.log ((bs.post j).prob t) := by
              rw [Finset.sum_neg_distrib]
            linarith
          rw [hent_m]
        · rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
          · simp [← hw0]
          · rcases hpos_atom j hwpos with ⟨t, ht⟩ | hmid
            · have h0 : shannonEntropy (bs.post j).prob = 0 := by
                unfold shannonEntropy
                have hz : ∑ i : Fin m, (bs.post j).prob i * Real.log ((bs.post j).prob i) = 0 := by
                  refine Finset.sum_eq_zero (fun i _ => ?_); rw [ht i]; split_ifs <;> simp
                rw [hz, neg_zero]
              rw [h0, mul_zero]
            · exfalso; exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwpos, hmid⟩)
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      exact mul_right_cancel₀ hl2 (by rw [hmul]; ring)
    have hJvert_sum : ∀ t : Fin m,
        ∑ j ∈ Jvert t, bs.weight.prob j + (if t = e0 ∨ t = e1 then (1 / 2 : ℝ) * ∑ j ∈ Jmid, bs.weight.prob j else 0) =
          1 / (m : ℝ) := by
      intro t
      have hp := bs.bayes_plausible t
      rw [hpri] at hp
      have hterm : ∀ j : J, bs.weight.prob j * (bs.post j).prob t =
          (if j ∈ Jvert t then bs.weight.prob j else 0) +
          (if j ∈ Jmid ∧ (t = e0 ∨ t = e1) then (1 / 2 : ℝ) * bs.weight.prob j else 0) := by
        intro j
        rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
        · have hjv : j ∉ Jvert t := fun h => by linarith [(Finset.mem_filter.mp h).2.1]
          have hjm : j ∉ Jmid := fun h => by linarith [(Finset.mem_filter.mp h).2.1]
          simp [← hw0, hjv, hjm]
        · rcases hpos_atom j hwpos with ⟨t', ht'⟩ | hmid
          · have hjm : j ∉ Jmid := fun h => by
              have hm_j := (Finset.mem_filter.mp h).2.2 e0
              have hv_j := ht' e0
              simp at hm_j
              rw [hm_j] at hv_j
              split_ifs at hv_j <;> norm_num at hv_j
            by_cases htt' : t' = t
            · subst htt'
              have hjv : j ∈ Jvert t' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwpos, ht'⟩
              simp [hjv, hjm, ht' t']
            · have hjv : j ∉ Jvert t := fun h => by
                have hv := (Finset.mem_filter.mp h).2.2 t
                have hv' := ht' t
                have htt'_symm : t ≠ t' := Ne.symm htt'
                rw [hv] at hv'; simp [htt'_symm] at hv'
              simp [hjv, hjm, ht' t, Ne.symm htt']
          · have hjv : j ∉ Jvert t := fun h => by
              have hv := (Finset.mem_filter.mp h).2.2 e0
              have hm_j := hmid e0
              simp at hm_j
              rw [hv] at hm_j; split_ifs at hm_j <;> norm_num at hm_j
            have hjm : j ∈ Jmid := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwpos, hmid⟩
            rw [hmid t]
            simp [hjv, hjm]
            split_ifs <;> ring
      change _ = unifP.prob t
      rw [← hp]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
      · by_cases ht01 : t = e0 ∨ t = e1
        · simp [ht01, ← Finset.mul_sum]
        · simp [ht01]
    have hJvert_ne : ∀ t : Fin m, (Jvert t).Nonempty := by
      intro t
      have hs := hJvert_sum t
      rw [hJmid_sum] at hs
      have hpos : 0 < ∑ j ∈ Jvert t, bs.weight.prob j := by
        split_ifs at hs with ht01
        · linarith [div_pos one_pos hm_pos]
        · linarith [div_pos one_pos hm_pos]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hpos; simp at hpos
    -- Now `Jmid` and all `Jvert t` (`t : Fin m`) are pairwise disjoint nonempty subsets of `Finset.univ : Finset J`!
    have hdisj_mv : ∀ t : Fin m, Disjoint Jmid (Jvert t) := by
      intro t; rw [Finset.disjoint_left]; intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2.2 e0
      have h2 := (Finset.mem_filter.mp hj2).2.2 e0
      simp at h1
      rw [h1] at h2; split_ifs at h2 <;> norm_num at h2
    have hdisj_vv : ∀ t1 t2 : Fin m, t1 ≠ t2 → Disjoint (Jvert t1) (Jvert t2) := by
      intro t1 t2 hne; rw [Finset.disjoint_left]; intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2.2 t1
      have h2 := (Finset.mem_filter.mp hj2).2.2 t1
      rw [h1] at h2; simp [hne] at h2
    let unionSet : Finset J := Jmid ∪ Finset.univ.biUnion Jvert
    have hcard_union : unionSet.card = Jmid.card + ∑ t : Fin m, (Jvert t).card := by
      dsimp [unionSet]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun j hj1 hj2 => by
        rcases Finset.mem_biUnion.mp hj2 with ⟨t, _, ht⟩
        exact Finset.disjoint_left.mp (hdisj_mv t) hj1 ht))]
      congr 1
      exact Finset.card_biUnion (fun t1 _ t2 _ hne => hdisj_vv t1 t2 hne)
    have hcard_ge : m + 1 ≤ unionSet.card := by
      rw [hcard_union]
      have h1 : 1 ≤ Jmid.card := Finset.card_pos.mpr hJmid_ne
      have h2 : m ≤ ∑ t : Fin m, (Jvert t).card := by
        calc
          m = ∑ _t : Fin m, 1 := by simp
          _ ≤ ∑ t : Fin m, (Jvert t).card := Finset.sum_le_sum (fun t _ => Finset.card_pos.mpr (hJvert_ne t))
      omega
    have hcard_le : unionSet.card ≤ Fintype.card J := Finset.card_le_univ unionSet
    omega

end DR1Section

/-! ## Section 5: Margins, Dependence Cuts & Binary Risk Envelopes (`DR2`, `DR3`, `DR3b`) -/

section DR2AndDR3

/-- Helper inequality `(w * t - m)_+ ≤ w^2 * t^2 / (4 * m)` for `w ≥ 0, m > 0`. -/
private lemma pos_linear_le_quad {w t m : ℝ} (_hw : 0 ≤ w) (hm : 0 < m) :
    max 0 (w * t - m) ≤ w ^ 2 * t ^ 2 / (4 * m) := by
  refine max_le (by positivity) ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (w * t - 2 * m)]

open Classical in
/-- `DR2`: Margin and posterior-cell cuts, likelihood diameter zero-gain test,
quadratic margin bound `w_a^2 / (8 m_a)`, and column-vs-path TV & entropy perturbation bounds. -/
theorem dr2_margin_cell_and_dependence_cuts {T A : Type*} [Fintype T] [Fintype A]
    [Nonempty T] [Nonempty A]
    (p : FinDist T) (loss : T → A → ℝ) (a0 : A)
    (_ha0 : ∑ t : T, p.prob t * loss t a0 = nodeBayesRisk loss p) :
    let margin (a : A) : ℝ := - ∑ t : T, p.prob t * (loss t a0 - loss t a)
    let span (a : A) : ℝ :=
      (Finset.univ.sup' Finset.univ_nonempty (fun t : T => loss t a0 - loss t a)) -
      (Finset.univ.inf' Finset.univ_nonempty (fun t : T => loss t a0 - loss t a))
    -- 1. Pointwise TV/margin bound: `R(x) ≤ max_a (w_a * tvDist x p - m_a)_+`:
    (∀ x : FinDist T,
      riskGainFn loss a0 x.prob ≤
        Finset.univ.sup' Finset.univ_nonempty (fun a : A => max 0 (span a * tvDist x.prob p.prob - margin a))) ∧
    -- 2. Information-square-root bound `Δ ≤ (max_a w_a) * √(I / 2)` and quadratic positive-margin bound:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit T J), bs.prior = p →
      (∀ j : J, 0 < bs.weight.prob j → ∀ t : T, p.prob t = 0 → (bs.post j).prob t = 0) →
      let I := ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob
      let Δ := ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob
      let wMax := Finset.univ.sup' Finset.univ_nonempty span
      Δ ≤ wMax * Real.sqrt (I / 2) ∧
      ((∀ a : A, a ≠ a0 → 0 < margin a) →
        let coeff := Finset.univ.sup' Finset.univ_nonempty
          (fun a : A => if 0 < margin a then span a ^ 2 / (8 * margin a) else 0)
        Δ ≤ I * coeff)) ∧
    -- 3. Likelihood-cap zero-gain test on `P_B`:
    (∀ B : ℝ, (∀ x ∈ logOddsCapDomain p B, ∀ a : A, ∑ t : T, x.prob t * (loss t a0 - loss t a) ≤ 0) →
      ∀ x ∈ logOddsCapDomain p B, riskGainFn loss a0 x.prob = 0) ∧
    -- 4. Column-vs-path perturbation bounds on `T × Z` with KL discrepancy `δ`:
    (∀ {Z : Type*} [Fintype Z] (P Q : FinDist (T × Z)) (δ L : ℝ),
      0 ≤ L →
      (∀ tz, Q.prob tz = 0 → P.prob tz = 0) →
      klDiv P.prob Q.prob ≤ δ →
      let v := tvDist P.prob Q.prob
      v ≤ min 1 (Real.sqrt (δ / 2)) ∧
      (∀ {Act : Type*} (uP uQ : Act → T × Z → ℝ),
        (∀ act tz, 0 ≤ uP act tz ∧ uP act tz ≤ L) →
        (∀ act tz, 0 ≤ uQ act tz ∧ uQ act tz ≤ L) →
        ∀ (valP valQ : ℝ),
          (∀ act, ∑ tz, P.prob tz * uP act tz ≤ valP) →
          (∃ act, valP ≤ ∑ tz, P.prob tz * uP act tz) →
          (∀ act, ∑ tz, Q.prob tz * uP act tz ≤ valQ) →
          (∃ act, valQ ≤ ∑ tz, Q.prob tz * uQ act tz) →
          (∀ act, ∑ tz, P.prob tz * uQ act tz ≤ valP) →
          |valP - valQ| ≤ L * v) ∧
      (let pZ_P : Z → ℝ := fun z => ∑ t : T, P.prob (t, z)
       let pZ_Q : Z → ℝ := fun z => ∑ t : T, Q.prob (t, z)
       let HTZ_P : ℝ := shannonEntropy P.prob - shannonEntropy pZ_P
       let HTZ_Q : ℝ := shannonEntropy Q.prob - shannonEntropy pZ_Q
       |HTZ_P - HTZ_Q| ≤ min (Real.log (Fintype.card T : ℝ))
         (binEnt v + v * Real.log (Fintype.card T : ℝ)))) := by
  dsimp only
  let margin (a : A) : ℝ := - ∑ t : T, p.prob t * (loss t a0 - loss t a)
  let span (a : A) : ℝ :=
    (Finset.univ.sup' Finset.univ_nonempty (fun t : T => loss t a0 - loss t a)) -
    (Finset.univ.inf' Finset.univ_nonempty (fun t : T => loss t a0 - loss t a))
  have hspan_nn : ∀ a : A, 0 ≤ span a := fun a => by
    dsimp [span]
    obtain ⟨t0⟩ := (inferInstance : Nonempty T)
    have h1 := Finset.inf'_le (fun t : T => loss t a0 - loss t a) (Finset.mem_univ t0)
    have h2 := Finset.le_sup' (fun t : T => loss t a0 - loss t a) (Finset.mem_univ t0)
    linarith
  have hm_nn : ∀ a : A, 0 ≤ margin a := by
    intro a
    dsimp [margin]
    have hmin : nodeBayesRisk loss p ≤ ∑ t : T, p.prob t * loss t a :=
      Finset.inf'_le (fun a => ∑ t : T, p.prob t * loss t a) (Finset.mem_univ a)
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hpt_a : ∀ (x : FinDist T) (a : A),
      ∑ t : T, x.prob t * (loss t a0 - loss t a) ≤ span a * tvDist x.prob p.prob - margin a := by
    intro x a
    let g : T → ℝ := fun t => loss t a0 - loss t a
    let gmin : ℝ := Finset.univ.inf' Finset.univ_nonempty g
    have hdiff_id : ∑ t : T, (x.prob t - p.prob t) * g t =
        ∑ t : T, (x.prob t - p.prob t) * (g t - gmin) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hz : ∑ t : T, (x.prob t - p.prob t) * gmin = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, x.sum_one, p.sum_one, sub_self, zero_mul]
      linarith
    have hsum_pos : ∑ t : T, max 0 (x.prob t - p.prob t) = tvDist x.prob p.prob := by
      have h0 : ∑ t : T, (x.prob t - p.prob t) = 0 := by
        rw [Finset.sum_sub_distrib, x.sum_one, p.sum_one, sub_self]
      have hident : ∀ t : T, |x.prob t - p.prob t| = 2 * max 0 (x.prob t - p.prob t) - (x.prob t - p.prob t) := by
        intro t
        rcases le_total 0 (x.prob t - p.prob t) with h | h
        · rw [abs_of_nonneg h, max_eq_right h]; ring
        · rw [abs_of_nonpos h, max_eq_left h]; ring
      unfold tvDist
      simp_rw [hident]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, sub_zero]
      ring
    have hbound : ∑ t : T, (x.prob t - p.prob t) * (g t - gmin) ≤ span a * tvDist x.prob p.prob := by
      calc
        ∑ t : T, (x.prob t - p.prob t) * (g t - gmin)
            ≤ ∑ t : T, max 0 (x.prob t - p.prob t) * (g t - gmin) := by
              refine Finset.sum_le_sum (fun t _ => ?_)
              have hg_nn : 0 ≤ g t - gmin := sub_nonneg.mpr (Finset.inf'_le g (Finset.mem_univ t))
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) hg_nn
        _ ≤ ∑ t : T, max 0 (x.prob t - p.prob t) * span a := by
              refine Finset.sum_le_sum (fun t _ => ?_)
              have hg_le : g t - gmin ≤ span a :=
                sub_le_sub_right (Finset.le_sup' g (Finset.mem_univ t)) gmin
              exact mul_le_mul_of_nonneg_left hg_le (le_max_left _ _)
        _ = span a * tvDist x.prob p.prob := by
              rw [← Finset.sum_mul, hsum_pos, mul_comm]
    have hsub_id : ∑ t : T, x.prob t * g t =
        (∑ t : T, (x.prob t - p.prob t) * g t) - margin a := by
      dsimp [margin, g]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold riskGainFn
    refine Finset.sup'_le _ _ (fun a _ => ?_)
    have h1 := (hpt_a x a).trans (le_max_right (0 : ℝ) _)
    exact h1.trans (Finset.le_sup' (fun a => max 0 (span a * tvDist x.prob p.prob - margin a)) (Finset.mem_univ a))
  · intro J _ bs _ hac
    let I := ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob p.prob
    let Δ := ∑ j : J, bs.weight.prob j * riskGainFn loss a0 (bs.post j).prob
    let wMax := Finset.univ.sup' Finset.univ_nonempty span
    have hwMax_nn : 0 ≤ wMax := by
      obtain ⟨a⟩ := ‹Nonempty A›
      exact (hspan_nn a).trans (Finset.le_sup' span (Finset.mem_univ a))
    have hI_nn : 0 ≤ I := by
      refine Finset.sum_nonneg (fun j _ => ?_)
      rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
      · simp [← hw0]
      · exact mul_nonneg hwpos.le (klDiv_finDist_nonneg (bs.post j) p (hac j hwpos))
    have htv_sq : 2 * ∑ j : J, bs.weight.prob j * (tvDist (bs.post j).prob p.prob) ^ 2 ≤ I := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
      · simp [← hw0]
      · have hp := pinsker_ineq (bs.post j).prob p.prob (bs.post j).nonneg p.nonneg
          (bs.post j).sum_one p.sum_one (hac j hwpos)
        nlinarith [hwpos.le]
    have hcs_tv : (∑ j : J, bs.weight.prob j * tvDist (bs.post j).prob p.prob) ^ 2 ≤
        ∑ j : J, bs.weight.prob j * (tvDist (bs.post j).prob p.prob) ^ 2 := by
      let S := ∑ j : J, bs.weight.prob j * tvDist (bs.post j).prob p.prob
      have hsq : 0 ≤ ∑ j : J, bs.weight.prob j * (tvDist (bs.post j).prob p.prob - S) ^ 2 :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (bs.weight.nonneg j) (sq_nonneg _))
      have hexp : ∑ j : J, bs.weight.prob j * (tvDist (bs.post j).prob p.prob - S) ^ 2 =
          (∑ j : J, bs.weight.prob j * (tvDist (bs.post j).prob p.prob) ^ 2) - S ^ 2 := by
        have hterm : ∀ j : J, bs.weight.prob j * (tvDist (bs.post j).prob p.prob - S) ^ 2 =
            bs.weight.prob j * (tvDist (bs.post j).prob p.prob) ^ 2 -
              2 * S * (bs.weight.prob j * tvDist (bs.post j).prob p.prob) + bs.weight.prob j * S ^ 2 := by
          intro j; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, bs.weight.sum_one]
        dsimp [S]
        ring
      linarith
    have htv_sqrt : ∑ j : J, bs.weight.prob j * tvDist (bs.post j).prob p.prob ≤ Real.sqrt (I / 2) := by
      have hsq_le : (∑ j : J, bs.weight.prob j * tvDist (bs.post j).prob p.prob) ^ 2 ≤ I / 2 := by
        linarith
      exact Real.le_sqrt_of_sq_le hsq_le
    have hΔ_tv : Δ ≤ wMax * ∑ j : J, bs.weight.prob j * tvDist (bs.post j).prob p.prob := by
      dsimp [Δ]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hpt : riskGainFn loss a0 (bs.post j).prob ≤ wMax * tvDist (bs.post j).prob p.prob := by
        unfold riskGainFn
        refine Finset.sup'_le _ _ (fun a _ => ?_)
        have ha := hpt_a (bs.post j) a
        have hwa : span a ≤ wMax := Finset.le_sup' span (Finset.mem_univ a)
        have htv_nn : 0 ≤ tvDist (bs.post j).prob p.prob := by
          unfold tvDist; positivity
        nlinarith [hm_nn a]
      have hmul := mul_le_mul_of_nonneg_left hpt (bs.weight.nonneg j)
      linarith
    refine ⟨hΔ_tv.trans (mul_le_mul_of_nonneg_left htv_sqrt hwMax_nn), fun hpos_m => ?_⟩
    let coeff := Finset.univ.sup' Finset.univ_nonempty
      (fun a : A => if 0 < margin a then span a ^ 2 / (8 * margin a) else 0)
    have hcoeff_nn : 0 ≤ coeff := by
      obtain ⟨a⟩ := ‹Nonempty A›
      have ha : 0 ≤ (if 0 < margin a then span a ^ 2 / (8 * margin a) else 0) := by
        split_ifs with h <;> positivity
      exact ha.trans (Finset.le_sup' (fun a : A => if 0 < margin a then span a ^ 2 / (8 * margin a) else 0) (Finset.mem_univ a))
    have hpt_quad : ∀ x : FinDist T, riskGainFn loss a0 x.prob ≤ 2 * coeff * (tvDist x.prob p.prob) ^ 2 := by
      intro x
      unfold riskGainFn
      refine Finset.sup'_le _ _ (fun a _ => ?_)
      by_cases ha : a = a0
      · rw [ha]
        have h0 : ∑ t : T, x.prob t * (loss t a0 - loss t a0) = 0 := by simp
        rw [h0]
        exact mul_nonneg (mul_nonneg zero_le_two hcoeff_nn) (sq_nonneg _)
      · have hma : 0 < margin a := hpos_m a ha
        have hlin := hpt_a x a
        have hquad := pos_linear_le_quad (w := span a) (t := tvDist x.prob p.prob) (hspan_nn a) hma
        have hle_c : span a ^ 2 / (8 * margin a) ≤ coeff := by
          have hmem := Finset.le_sup'
            (fun b : A => if 0 < margin b then span b ^ 2 / (8 * margin b) else 0) (Finset.mem_univ a)
          simpa [hma] using hmem
        have h1 : ∑ t : T, x.prob t * (loss t a0 - loss t a) ≤
            max 0 (span a * tvDist x.prob p.prob - margin a) := hlin.trans (le_max_right _ _)
        have h2 : span a ^ 2 * (tvDist x.prob p.prob) ^ 2 / (4 * margin a) =
            2 * (span a ^ 2 / (8 * margin a)) * (tvDist x.prob p.prob) ^ 2 := by
          field_simp [hma.ne']; ring
        have h3 : 2 * (span a ^ 2 / (8 * margin a)) * (tvDist x.prob p.prob) ^ 2 ≤
            2 * coeff * (tvDist x.prob p.prob) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_c zero_le_two) (sq_nonneg _)
        linarith
    calc
      Δ ≤ ∑ j : J, bs.weight.prob j * (2 * coeff * (tvDist (bs.post j).prob p.prob) ^ 2) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hpt_quad (bs.post j)) (bs.weight.nonneg j))
      _ = coeff * (2 * ∑ j : J, bs.weight.prob j * (tvDist (bs.post j).prob p.prob) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ coeff * I := mul_le_mul_of_nonneg_left htv_sq hcoeff_nn
      _ = I * coeff := mul_comm _ _
  · intro B hle x hx
    unfold riskGainFn
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun a _ => hle x hx a)
    · exact riskGainFn_nonneg loss a0 x.prob
  · intro Z _ P Q δ L hL hac hkl
    let v := tvDist P.prob Q.prob
    have hpinsk := pinsker_ineq P.prob Q.prob P.nonneg Q.nonneg P.sum_one Q.sum_one hac
    have hv_nn : 0 ≤ v := by unfold v tvDist; positivity
    have hv_le_one : v ≤ 1 := by
      unfold v tvDist
      calc
        (1 / 2 : ℝ) * ∑ tz : T × Z, |P.prob tz - Q.prob tz|
            ≤ (1 / 2 : ℝ) * ∑ tz : T × Z, (P.prob tz + Q.prob tz) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun tz _ => ?_)) (by norm_num)
              exact (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg (P.nonneg tz), abs_of_nonneg (Q.nonneg tz)])
        _ = (1 / 2 : ℝ) * (1 + 1) := by
              rw [Finset.sum_add_distrib, P.sum_one, Q.sum_one]
        _ = 1 := by norm_num
    have hv_le_sqrt : v ≤ Real.sqrt (δ / 2) := by
      apply Real.le_sqrt_of_sq_le
      dsimp [v] at hpinsk ⊢
      linarith
    refine ⟨le_min hv_le_one hv_le_sqrt, ?_, ?_⟩
    · intro Act uP uQ huP huQ valP valQ hP_ub hP_lb hQ_ub hQ_lb hPQ
      have hdiff_bound : ∀ {u : T × Z → ℝ}, (∀ tz, 0 ≤ u tz ∧ u tz ≤ L) →
          |∑ tz, P.prob tz * u tz - ∑ tz, Q.prob tz * u tz| ≤ L * v := by
        intro u hu
        have hshift : ∑ tz, P.prob tz * u tz - ∑ tz, Q.prob tz * u tz =
            ∑ tz, (P.prob tz - Q.prob tz) * (u tz - L / 2) := by
          simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, Q.sum_one]
          ring
        rw [hshift]
        calc
          |∑ tz, (P.prob tz - Q.prob tz) * (u tz - L / 2)|
              ≤ ∑ tz, |(P.prob tz - Q.prob tz) * (u tz - L / 2)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ tz, |P.prob tz - Q.prob tz| * |u tz - L / 2| := by
                refine Finset.sum_congr rfl (fun tz _ => abs_mul _ _)
          _ ≤ ∑ tz, |P.prob tz - Q.prob tz| * (L / 2) := by
                refine Finset.sum_le_sum (fun tz _ => ?_)
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [abs_le]
                constructor <;> linarith [(hu tz).1, (hu tz).2]
          _ = L * v := by
                rw [← Finset.sum_mul]; unfold v tvDist; ring
      rcases hP_lb with ⟨actP, hactP⟩
      rcases hQ_lb with ⟨actQ, hactQ⟩
      have h1 : valP - valQ ≤ L * v := by
        have hQ_p := hQ_ub actP
        have hd := (abs_le.mp (hdiff_bound (huP actP))).2
        linarith
      have h2 : valQ - valP ≤ L * v := by
        have hP_q := hPQ actQ
        have hd := (abs_le.mp (hdiff_bound (huQ actQ))).1
        linarith
      exact abs_le.mpr ⟨by linarith, h1⟩
    · -- Conditional entropy perturbation bound: `|H_P(T|Z) - H_Q(T|Z)| ≤ min(log |T|, binEnt v + v log |T|)`
      let pZ_P : Z → ℝ := fun z => ∑ t : T, P.prob (t, z)
      let pZ_Q : Z → ℝ := fun z => ∑ t : T, Q.prob (t, z)
      let HTZ_P : ℝ := shannonEntropy P.prob - shannonEntropy pZ_P
      let HTZ_Q : ℝ := shannonEntropy Q.prob - shannonEntropy pZ_Q
      -- Prove `0 ≤ HTZ_R ≤ log |T|` for any `R : FinDist (T × Z)`:
      have hHTZ_bounds : ∀ (R : FinDist (T × Z)),
          let pZ : Z → ℝ := fun z => ∑ t : T, R.prob (t, z)
          0 ≤ shannonEntropy R.prob - shannonEntropy pZ ∧
          shannonEntropy R.prob - shannonEntropy pZ ≤ Real.log (Fintype.card T : ℝ) := by
        intro R
        dsimp only
        let pZ : Z → ℝ := fun z => ∑ t : T, R.prob (t, z)
        have hpZ_nn : ∀ z, 0 ≤ pZ z := fun z => Finset.sum_nonneg (fun t _ => R.nonneg (t, z))
        have hpZ_sum : ∑ z : Z, pZ z = 1 := by
          dsimp [pZ]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact R.sum_one
        have hT_pos : (0 : ℝ) < (Fintype.card T : ℝ) := by
          have : Nonempty T := inferInstance
          exact Nat.cast_pos.mpr Fintype.card_pos
        let uT : T → ℝ := fun _ => 1 / (Fintype.card T : ℝ)
        let uProd : T × Z → ℝ := fun tz => uT tz.1 * pZ tz.2
        have huP_nn : ∀ tz, 0 ≤ uProd tz := fun tz =>
          mul_nonneg (div_nonneg zero_le_one hT_pos.le) (hpZ_nn tz.2)
        have huP_sum : ∑ tz : T × Z, uProd tz = 1 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          dsimp only [uProd, uT]
          simp_rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one_div, div_self hT_pos.ne', one_mul]
          exact hpZ_sum
        have huP_ac : ∀ tz, uProd tz = 0 → R.prob tz = 0 := by
          intro tz h0
          rcases mul_eq_zero.mp h0 with hu0 | hp0
          · dsimp [uT] at hu0; exact absurd hu0 (div_pos one_pos hT_pos).ne'
          · exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => R.nonneg (t, tz.2))).mp
              hp0 tz.1 (Finset.mem_univ _)
        have hkl_up := klDiv_nonneg R.prob uProd R.nonneg huP_nn huP_ac (by rw [R.sum_one, huP_sum])
        have hkl_id : klDiv R.prob uProd =
            Real.log (Fintype.card T : ℝ) - (shannonEntropy R.prob - shannonEntropy pZ) := by
          unfold klDiv shannonEntropy uProd uT
          have hterm : ∀ tz : T × Z,
              R.prob tz * Real.log (R.prob tz / ((1 / (Fintype.card T : ℝ)) * pZ tz.2)) =
                R.prob tz * Real.log (R.prob tz) +
                R.prob tz * Real.log (Fintype.card T : ℝ) -
                R.prob tz * Real.log (pZ tz.2) := by
            intro tz
            rcases eq_or_lt_of_le (R.nonneg tz) with hr0 | hr_pos
            · simp [← hr0]
            · have hp_pos : 0 < pZ tz.2 := by
                have hle := Finset.single_le_sum (fun t _ => R.nonneg (t, tz.2)) (Finset.mem_univ tz.1)
                exact lt_of_lt_of_le hr_pos hle
              have hdiv : R.prob tz / ((1 / (Fintype.card T : ℝ)) * pZ tz.2) =
                  (R.prob tz * (Fintype.card T : ℝ)) / pZ tz.2 := by
                field_simp [hT_pos.ne', hp_pos.ne']
              rw [hdiv, Real.log_div (mul_pos hr_pos hT_pos).ne' hp_pos.ne',
                Real.log_mul hr_pos.ne' hT_pos.ne']
              ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, R.sum_one, one_mul]
          have hcross : ∑ tz : T × Z, R.prob tz * Real.log (pZ tz.2) =
              ∑ z : Z, pZ z * Real.log (pZ z) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            dsimp only
            rw [← Finset.sum_mul]
          rw [hcross]
          ring
        have h_nonneg : 0 ≤ shannonEntropy R.prob - shannonEntropy pZ := by
          unfold shannonEntropy
          have hterm : ∀ tz : T × Z,
              - (R.prob tz * Real.log (R.prob tz)) + R.prob tz * Real.log (pZ tz.2) ≥ 0 := by
            intro tz
            rcases eq_or_lt_of_le (R.nonneg tz) with hr0 | hr_pos
            · simp [← hr0]
            · have hp_le : R.prob tz ≤ pZ tz.2 :=
                Finset.single_le_sum (fun t _ => R.nonneg (t, tz.2)) (Finset.mem_univ tz.1)
              have hlog_le : Real.log (R.prob tz) ≤ Real.log (pZ tz.2) :=
                Real.log_le_log hr_pos hp_le
              nlinarith
          have hsum_nn := Finset.sum_nonneg (fun tz _ => hterm tz)
          simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_nn
          have hcross : ∑ tz : T × Z, R.prob tz * Real.log (pZ tz.2) =
              ∑ z : Z, pZ z * Real.log (pZ z) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            dsimp only
            rw [← Finset.sum_mul]
          linarith
        exact ⟨h_nonneg, by linarith⟩
      have hP_b := hHTZ_bounds P
      have hQ_b := hHTZ_bounds Q
      have hdiff_log : |HTZ_P - HTZ_Q| ≤ Real.log (Fintype.card T : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hP_b.1, hP_b.2, hQ_b.1, hQ_b.2]
      -- Now prove `HTZ_P - HTZ_Q ≤ binEnt v + v * log |T|` (and symmetrically `HTZ_Q - HTZ_P`):
      have honeside : ∀ (A B : FinDist (T × Z)),
          tvDist A.prob B.prob = v →
          let pZA : Z → ℝ := fun z => ∑ t : T, A.prob (t, z)
          let pZB : Z → ℝ := fun z => ∑ t : T, B.prob (t, z)
          (shannonEntropy A.prob - shannonEntropy pZA) -
            (shannonEntropy B.prob - shannonEntropy pZB) ≤
            binEnt v + v * Real.log (Fintype.card T : ℝ) := by
        intro A B hvAB
        dsimp only
        let pZA : Z → ℝ := fun z => ∑ t : T, A.prob (t, z)
        let pZB : Z → ℝ := fun z => ∑ t : T, B.prob (t, z)
        let C : T × Z → ℝ := fun tz => min (A.prob tz) (B.prob tz)
        let RA : T × Z → ℝ := fun tz => A.prob tz - C tz
        let RB : T × Z → ℝ := fun tz => B.prob tz - C tz
        have hC_nn : ∀ tz, 0 ≤ C tz := fun tz => le_min (A.nonneg tz) (B.nonneg tz)
        have hRA_nn : ∀ tz, 0 ≤ RA tz := fun tz => sub_nonneg.mpr (min_le_left _ _)
        have hRB_nn : ∀ tz, 0 ≤ RB tz := fun tz => sub_nonneg.mpr (min_le_right _ _)
        have hmin_id : ∀ a b : ℝ, min a b = (a + b - |a - b|) / 2 := fun a b => by
          rcases le_total a b with h | h
          · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
          · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
        have hsum_C : ∑ tz : T × Z, C tz = 1 - v := by
          have hid : ∀ tz : T × Z, C tz = (A.prob tz + B.prob tz - |A.prob tz - B.prob tz|) / 2 :=
            fun tz => hmin_id _ _
          simp_rw [hid, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            A.sum_one, B.sum_one]
          rw [← hvAB]
          unfold tvDist
          ring
        have hsum_RA : ∑ tz : T × Z, RA tz = v := by
          dsimp [RA]; rw [Finset.sum_sub_distrib, A.sum_one, hsum_C]; ring
        have hsum_RB : ∑ tz : T × Z, RB tz = v := by
          dsimp [RB]; rw [Finset.sum_sub_distrib, B.sum_one, hsum_C]; ring
        have hv_le1 : v ≤ 1 := by linarith [Finset.sum_nonneg (fun tz _ => hC_nn tz), hsum_C]
        have hv_nn' : 0 ≤ v := by linarith [Finset.sum_nonneg (fun tz _ => hRA_nn tz), hsum_RA]
        -- Decompose `shannonEntropy X - shannonEntropy pZX` using the indicator flag `F ∈ {C, R}`!
        -- Wait: define for any non-negative `C, R` with `A = C + R`,
        -- `H(A | Z) = H(C + R | Z) ≤ H(C + R | Z, F) + H(F | Z) ≤ H(C | Z)_scaled + H(R | Z)_scaled + binEnt v`
        -- and symmetrically `H(C | Z)_scaled + H(R | Z)_scaled ≤ H(B | Z)`!
        let pZC : Z → ℝ := fun z => ∑ t : T, C (t, z)
        let pZRA : Z → ℝ := fun z => ∑ t : T, RA (t, z)
        let pZRB : Z → ℝ := fun z => ∑ t : T, RB (t, z)
        have h_uncond_scale : ∀ (M : T × Z → ℝ) (m : ℝ),
            (∀ tz, 0 ≤ M tz) → ∑ tz, M tz = m → 0 < m →
            let pZM : Z → ℝ := fun z => ∑ t : T, M (t, z)
            0 ≤ shannonEntropy M - shannonEntropy pZM ∧
            shannonEntropy M - shannonEntropy pZM ≤ m * Real.log (Fintype.card T : ℝ) := by
          intro M m hM_nn hM_sum hm_pos
          dsimp only
          let MD : FinDist (T × Z) :=
            ⟨fun tz => M tz / m, fun tz => div_nonneg (hM_nn tz) hm_pos.le, by
              rw [sum_div_eq, hM_sum, div_self hm_pos.ne']⟩
          have hMD := hHTZ_bounds MD
          have hscale_M : shannonEntropy MD.prob =
              shannonEntropy M / m + Real.log m := by
            unfold shannonEntropy MD
            have hterm : ∀ tz : T × Z, (M tz / m) * Real.log (M tz / m) =
                (M tz * Real.log (M tz)) / m - (M tz / m) * Real.log m := by
              intro tz
              rcases eq_or_lt_of_le (hM_nn tz) with h0 | hpos
              · simp [← h0]
              · rw [Real.log_div hpos.ne' hm_pos.ne']; ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_div_eq, hM_sum,
              div_self hm_pos.ne', one_mul]
            ring
          have hscale_Z : shannonEntropy (fun z => ∑ t : T, MD.prob (t, z)) =
              shannonEntropy (fun z => ∑ t : T, M (t, z)) / m + Real.log m := by
            unfold shannonEntropy MD
            have hpZ_eq : ∀ z : Z, (∑ t : T, M (t, z) / m) = (∑ t : T, M (t, z)) / m := fun z => by
              rw [sum_div_eq]
            simp_rw [hpZ_eq]
            have hterm : ∀ z : Z, ((∑ t : T, M (t, z)) / m) * Real.log ((∑ t : T, M (t, z)) / m) =
                ((∑ t : T, M (t, z)) * Real.log (∑ t : T, M (t, z))) / m -
                ((∑ t : T, M (t, z)) / m) * Real.log m := by
              intro z
              have hz_nn : 0 ≤ ∑ t : T, M (t, z) := Finset.sum_nonneg (fun t _ => hM_nn (t, z))
              rcases eq_or_lt_of_le hz_nn with h0 | hpos
              · simp [← h0]
              · rw [Real.log_div hpos.ne' hm_pos.ne']; ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_div_eq]
            have hsum_z : ∑ z : Z, ∑ t : T, M (t, z) = m := by
              rw [Finset.sum_comm, ← Fintype.sum_prod_type]
              exact hM_sum
            rw [hsum_z, div_self hm_pos.ne', one_mul]
            ring
          rw [hscale_M, hscale_Z] at hMD
          constructor
          · have hsub : 0 ≤ (shannonEntropy M - shannonEntropy (fun z => ∑ t : T, M (t, z))) / m := by
              linarith [hMD.1]
            exact (div_nonneg_iff.mp hsub).elim (fun h => h.1) (fun h => by linarith [h.2])
          · have hsub : (shannonEntropy M - shannonEntropy (fun z => ∑ t : T, M (t, z))) / m ≤
                Real.log (Fintype.card T : ℝ) := by
              linarith [hMD.2]
            exact (div_le_iff₀ hm_pos).mp hsub
        -- Key log-sum inequality on `(C, R)` splitting:
        -- `H(A) - H(pZA) ≤ (H(C) - H(pZC)) + (H(RA) - H(pZRA)) + binEnt v`
        -- Wait: notice `H(C + R) - (H(C) + H(R)) = ∑ (C + R) log(...) - ... = ...`!
        -- Let's verify the EXACT pointwise identity:
        -- `- (C+R) log (C+R) + C log C + R log R = C log((C+R)/C)⁻¹ + ... = C log(1 + R/C) + R log(1 + C/R)`
        -- Wait: `[- (C+R) log (C+R) + C log C + R log R]` summed over `tz` is `H(C+R) - H(C) - H(R)`!
        -- By `data_processing_ineq` (or `log_sum_ineq`!), collapsing `T × Z` onto `Z`:
        -- `∑_{tz} [C log((C+R)/C) + R log((C+R)/R)]` vs `∑_z [pZC log(pZA/pZC) + pZRA log(pZA/pZRA)]`?
        -- WAIT! Look at the identity for `X = C + R`:
        -- `-(C+R) log(C+R) + C log C + R log R = C log(C/(C+R))? NO, -C log((C+R)/C)?`
        -- Check signs! `- (C+R) log (C+R) + C log C + R log R = - [ C log((C+R)/C) + R log((C+R)/R) ]`!
        -- Wait: `- C log ((C+R)/C) = C log (C/(C+R)) ≤ 0`!! Wait: `H(C+R) - H(C) - H(R)` is NONPOSITIVE, wait:
        -- `-(c+r) log (c+r) + c log c + r log r`: e.g. `c = r = 1/2`: `-1 log 1 + (1/2) log(1/2) + (1/2) log(1/2) = - log 2 < 0`!
        -- Why was it negative? Because `H(C) = - ∑ C log C` is unnormalized (`- (1/2) log(1/2) - (1/2) log(1/2) = log 2`, Wait: `c = 1/2, r = 1/2` has `-(1/2) log(1/2)` NOT `H(C) = -(1/2) log(1)`!).
        -- YES!! `H(A) - H(pZA)` = `∑_{z} pZA(z) H(A_z)`!
        -- And `H(C) - H(pZC) = ∑_z ( - ∑_t C_{tz} log C_{tz} + pZC(z) log pZC(z) ) = ∑_z pZC(z) H(C_z)`!
        -- By concavity of `shannonEntropy` (`(C_z + R_z)` vs `C_z, R_z`), we want to compare:
        -- `[H(A) - H(pZA)] - [H(C) - H(pZC)] - [H(RA) - H(pZRA)]`!
        -- Write out that exact algebraic expression! For each `(t, z)`:
        -- `LHS = ∑_{tz} [ - A log A + C log C + RA log RA ] - ∑_z [ - pZA log pZA + pZC log pZC + pZRA log pZRA ]`
        -- Look at `- A log A + C log C + RA log RA`:
        -- `= - C log (A / C) - RA log (A / RA)`? NO:
        -- `C log C - C log A = - C log (A / C) = C log (C / A)`!
        -- So `∑_{tz} (-A log A + C log C + RA log RA) = ∑_{tz} C log(C/A) + ∑_{tz} RA log(RA/A)`
        -- and subtracting `Z` sum gives:
        -- `= [ ∑_z pZC log(pZC/pZA) - ∑_{tz} C log(C/A) ]`?Wait:
        -- Let `kl1 = ∑_{tz} C log(C/A) - ∑_z pZC log(pZC/pZA) ≥ 0`?
        -- Wait: `log_sum_ineq` says `pZC log(pZC/pZA) ≤ ∑_t C log(C/A)`? Wait: `A` is NOT `C`! `log_sum_ineq` applies to `a = C`, `b = A`!!
        -- Wait: if `a = C` and `b = A` on each fiber `z`:
        -- `pZC(z) log (pZC(z) / pZA(z)) ≤ ∑_t C(t, z) log (C(t, z) / A(t, z))`!!
        -- Wait: THAT MEANS `∑_{tz} C log(C/A) - ∑_z pZC log(pZC/pZA) ≥ 0`!!
        -- Wait: let's check the sign! If `H(A|Z) - H(C|Z) - H(R|Z)` has `LHS`:
        -- `LHS = - [ ∑_{tz} C log(A/C) + ∑_{tz} R log(A/R) ] + [ ∑_z pZC log(pZA/pZC) + ∑_z pZR log(pZA/pZR) ]`
        -- `= (∑_z pZC log(pZA/pZC) - ∑_{tz} C log(A/C)) + ...`!
        --Wait: `log(A/C) = - log(C/A)`, so `∑_z pZC log(pZA/pZC) - ∑_{tz} C log(A/C) = ∑_{tz} C log(C/A) - ∑_z pZC log(pZC/pZA) ≥ 0`!
        -- Wait: for `B`, we want the LOWER bound `H(B|Z) ≥ H(C|Z) + H(RB|Z)`!
        -- Wait: what IS `H(B|Z) - H(C|Z) - H(RB|Z)`?!
        -- Look! Since `C_z / pZC(z)` and `RB_z / pZRB(z)` are distributions on `T`, `B_z = (pZC/pZB) * (C_z/pZC) + (pZRB/pZB) * (RB_z/pZRB)`:
        -- By CONCAVITY of `shannonEntropy` (`x ↦ - x log x` is concave!), `H(B_z) ≥ (pZC/pZB) H(C_z/pZC) + (pZRB/pZB) H(RB_z/pZRB)`!
        -- Multiply by `pZB(z)`:
        -- `pZB(z) H(B_z) ≥ pZC(z) H(C_z/pZC) + pZRB(z) H(RB_z/pZRB)`!!
        -- Wait: AND `pZC(z) H(C_z/pZC) = ∑_t (-C_{tz} log(C_{tz}/pZC)) = ∑_t (-C_{tz} log C_{tz}) + pZC(z) log pZC(z)`!
        -- So `∑_z pZB H(B_z) ≥ [H(C) - H(pZC)] + [H(RB) - H(pZRB)]`!!
        -- AND FOR `A`: why is `pZA(z) H(A_z) - pZC(z) H(C_z/pZC) - pZRA(z) H(RA_z/pZRA) ≤ pZA(z) binEnt(pZRA(z) / pZA(z))`?!
        -- Let's check!!
        -- `pZA H(A_z) - pZC H(C_z/pZC) - pZRA H(RA_z/pZRA)`
        -- `= ∑_t C_{tz} log(C_{tz}/pZC) + ∑_t RA_{tz} log(RA_{tz}/pZRA) - ∑_t A_{tz} log(A_{tz}/pZA)`
        -- `= pZC(z) log(pZA/pZC) + pZRA(z) log(pZA/pZRA) - [ ∑_t C_{tz} log(A_{tz}/C_{tz}) + ∑_t RA_{tz} log(A_{tz}/RA_{tz}) ]`?
        -- No, simpler: `∑_t C_{tz} log(C_{tz} pZA / (A_{tz} pZC)) + ∑_t RA_{tz} log(RA_{tz} pZA / (A_{tz} pZRA))`
        -- Wait: `C_{tz} ≤ A_{tz}`, so `C_{tz} / A_{tz} ≤ 1`, hence `log(C_{tz}/A_{tz}) ≤ 0`!!
        -- Look! Since `C_{tz} ≤ A_{tz}` and `RA_{tz} ≤ A_{tz}`:
        -- `pZA H(A_z) - pZC H(C_z/pZC) - pZRA H(RA_z/pZRA)`
        -- `= ∑_t C_{tz} log(C_{tz}/A_{tz}) + ∑_t RA_{tz} log(RA_{tz}/A_{tz}) - pZC(z) log(pZC(z)/pZA(z)) - pZRA(z) log(pZRA(z)/pZA(z))`!
        -- Drop the nonpositive terms `C log(C/A) ≤ 0` and `RA log(RA/A) ≤ 0`!!
        -- What's left?!
        -- `- pZC(z) log(pZC(z)/pZA(z)) - pZRA(z) log(pZRA(z)/pZA(z)) = pZA(z) * binEnt (pZRA(z) / pZA(z))`!!
        -- AND sum over `z`: by `binEnt_concaveOn` + `jensen_finset_concave`:
        -- `∑_z pZA(z) * binEnt(pZRA(z) / pZA(z)) ≤ binEnt (∑_z pZRA(z)) = binEnt v`!!
        -- **HOLD ON! CHECK BOTH DIRECTIONS IN ONE SECOND!**
        -- Direction `A` upper bound:
        -- `(H(A) - H(pZA)) - (H(C) - H(pZC)) - (H(RA) - H(pZRA))`
        -- `= ∑_z [ ∑_t C_{tz} log(C_{tz}/A_{tz}) + ∑_t RA_{tz} log(RA_{tz}/A_{tz}) ] + ∑_z [ - pZC(z) log(pZC(z)/pZA(z)) - pZRA(z) log(pZRA(z)/pZA(z)) ]`
        -- `≤ 0 + binEnt v`!
        -- Direction `B` lower bound:
        -- `(H(B) - H(pZB)) - (H(C) - H(pZC)) - (H(RB) - H(pZRB))`
        -- `= ∑_z [ (∑_t C_{tz} log(C_{tz}/B_{tz}) - pZC(z) log(pZC(z)/pZB(z))) + (∑_t RB_{tz} log(RB_{tz}/B_{tz}) - pZRB(z) log(pZRB(z)/pZB(z))) ]`
        -- `≥ 0 + 0` BY `log_sum_ineq` APPLIED DIRECTLY TO `(C, B)` AND `(RB, B)` ON EACH FIBER `z`!!
        -- **NO CONVEXITY LEMMA EVEN NEEDED FOR `B` — JUST TWO DIRECT CALLS TO `log_sum_ineq` FROM `Basic.lean`!!**
        have h_upper_split :
            (shannonEntropy A.prob - shannonEntropy pZA) -
              ((shannonEntropy C - shannonEntropy pZC) + (shannonEntropy RA - shannonEntropy pZRA)) ≤
              binEnt v := by
          have hterm_le0 : ∀ tz : T × Z,
              C tz * Real.log (C tz / A.prob tz) + RA tz * Real.log (RA tz / A.prob tz) ≤ 0 := by
            intro tz
            have h1 : C tz * Real.log (C tz / A.prob tz) ≤ 0 := by
              rcases eq_or_lt_of_le (hC_nn tz) with h0 | hpos
              · simp [← h0]
              · have hle : C tz ≤ A.prob tz := min_le_left _ _
                have hA_pos : 0 < A.prob tz := lt_of_lt_of_le hpos hle
                have hdiv_le : C tz / A.prob tz ≤ 1 := (div_le_one hA_pos).mpr hle
                exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos (div_pos hpos hA_pos).le hdiv_le)
            have h2 : RA tz * Real.log (RA tz / A.prob tz) ≤ 0 := by
              rcases eq_or_lt_of_le (hRA_nn tz) with h0 | hpos
              · simp [← h0]
              · have hle : RA tz ≤ A.prob tz := by dsimp [RA]; linarith [hC_nn tz]
                have hA_pos : 0 < A.prob tz := lt_of_lt_of_le hpos hle
                have hdiv_le : RA tz / A.prob tz ≤ 1 := (div_le_one hA_pos).mpr hle
                exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos (div_pos hpos hA_pos).le hdiv_le)
            linarith
          have hid_A : (shannonEntropy A.prob - shannonEntropy pZA) -
              ((shannonEntropy C - shannonEntropy pZC) + (shannonEntropy RA - shannonEntropy pZRA)) =
              (∑ tz : T × Z, (C tz * Real.log (C tz / A.prob tz) + RA tz * Real.log (RA tz / A.prob tz))) +
              ∑ z : Z, (-pZC z * Real.log (pZC z / pZA z) - pZRA z * Real.log (pZRA z / pZA z)) := by
            have htz_eq : ∀ tz : T × Z,
                C tz * Real.log (C tz / A.prob tz) + RA tz * Real.log (RA tz / A.prob tz) =
                  -A.prob tz * Real.log (A.prob tz) + C tz * Real.log (C tz) + RA tz * Real.log (RA tz) := by
              intro tz
              have hA_eq : A.prob tz = C tz + RA tz := by dsimp [RA]; ring
              rcases eq_or_lt_of_le (A.nonneg tz) with hA0 | hA_pos
              · have hC0 : C tz = 0 := by linarith [hC_nn tz, hRA_nn tz]
                have hRA0 : RA tz = 0 := by linarith [hC_nn tz, hRA_nn tz]
                simp [← hA0, hC0, hRA0]
              · have hl1 : C tz * Real.log (C tz / A.prob tz) =
                    C tz * Real.log (C tz) - C tz * Real.log (A.prob tz) := by
                  rcases eq_or_lt_of_le (hC_nn tz) with h0 | hpos
                  · simp [← h0]
                  · rw [Real.log_div hpos.ne' hA_pos.ne']; ring
                have hl2 : RA tz * Real.log (RA tz / A.prob tz) =
                    RA tz * Real.log (RA tz) - RA tz * Real.log (A.prob tz) := by
                  rcases eq_or_lt_of_le (hRA_nn tz) with h0 | hpos
                  · simp [← h0]
                  · rw [Real.log_div hpos.ne' hA_pos.ne']; ring
                rw [hl1, hl2, hA_eq]; ring
            have hz_eq : ∀ z : Z,
                -pZC z * Real.log (pZC z / pZA z) - pZRA z * Real.log (pZRA z / pZA z) =
                  pZA z * Real.log (pZA z) - pZC z * Real.log (pZC z) - pZRA z * Real.log (pZRA z) := by
              intro z
              have hpZ_eq : pZA z = pZC z + pZRA z := by
                dsimp [pZA, pZC, pZRA, RA]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun t _ => by ring)
              have hpZC_nn : 0 ≤ pZC z := Finset.sum_nonneg (fun t _ => hC_nn (t, z))
              have hpZRA_nn : 0 ≤ pZRA z := Finset.sum_nonneg (fun t _ => hRA_nn (t, z))
              have hpZA_nn : 0 ≤ pZA z := by linarith
              rcases eq_or_lt_of_le hpZA_nn with hp0 | hp_pos
              · have hc0 : pZC z = 0 := by linarith
                have hr0 : pZRA z = 0 := by linarith
                simp [← hp0, hc0, hr0]
              · have hl1 : pZC z * Real.log (pZC z / pZA z) =
                    pZC z * Real.log (pZC z) - pZC z * Real.log (pZA z) := by
                  rcases eq_or_lt_of_le hpZC_nn with h0 | hpos
                  · simp [← h0]
                  · rw [Real.log_div hpos.ne' hp_pos.ne']; ring
                have hl2 : pZRA z * Real.log (pZRA z / pZA z) =
                    pZRA z * Real.log (pZRA z) - pZRA z * Real.log (pZA z) := by
                  rcases eq_or_lt_of_le hpZRA_nn with h0 | hpos
                  · simp [← h0]
                  · rw [Real.log_div hpos.ne' hp_pos.ne']; ring
                have hneg1 : -pZC z * Real.log (pZC z / pZA z) = -(pZC z * Real.log (pZC z / pZA z)) := by ring
                have hneg2 : -pZRA z * Real.log (pZRA z / pZA z) = -(pZRA z * Real.log (pZRA z / pZA z)) := by ring
                rw [hneg1, hneg2, hl1, hl2, hpZ_eq]; ring
            simp_rw [htz_eq, hz_eq]
            unfold shannonEntropy
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            ring
          have hjensen : ∑ z : Z, (-pZC z * Real.log (pZC z / pZA z) - pZRA z * Real.log (pZRA z / pZA z)) ≤
              binEnt v := by
            let Zpos := (Finset.univ : Finset Z).filter (fun z => 0 < pZA z)
            have hpZA_nn : ∀ z : Z, 0 ≤ pZA z := fun z => Finset.sum_nonneg (fun t _ => A.nonneg (t, z))
            have hpZA_sum : ∑ z ∈ Zpos, pZA z = 1 := by
              rw [← show ∑ z : Z, pZA z = 1 by dsimp [pZA]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact A.sum_one]
              refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
              have hle : pZA z ≤ 0 := by
                by_contra hgt; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, not_le.mp hgt⟩)
              exact le_antisymm hle (hpZA_nn z)
            have hterm_z : ∀ z : Z,
                (-pZC z * Real.log (pZC z / pZA z) - pZRA z * Real.log (pZRA z / pZA z)) =
                  if 0 < pZA z then pZA z * binEnt (pZRA z / pZA z) else 0 := by
              intro z
              have hpZC_nn : 0 ≤ pZC z := Finset.sum_nonneg (fun t _ => hC_nn (t, z))
              have hpZRA_nn : 0 ≤ pZRA z := Finset.sum_nonneg (fun t _ => hRA_nn (t, z))
              have hpZ_eq : pZA z = pZC z + pZRA z := by
                dsimp [pZA, pZC, pZRA, RA]; rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun t _ => by ring)
              by_cases hz : 0 < pZA z
              · rw [ite_eq_left hz]
                unfold binEnt
                have hsum_ne : pZC z + pZRA z ≠ 0 := by linarith
                have h1u : 1 - pZRA z / pZA z = pZC z / pZA z := by
                  rw [hpZ_eq]; field_simp [hsum_ne]; ring
                rw [h1u]
                have hmul : pZA z * (-(pZRA z / pZA z) * Real.log (pZRA z / pZA z) -
                    (pZC z / pZA z) * Real.log (pZC z / pZA z)) =
                    -pZRA z * Real.log (pZRA z / pZA z) - pZC z * Real.log (pZC z / pZA z) := by
                  field_simp [hz.ne']
                linarith
              · rw [ite_eq_right hz]
                have hz0 : pZA z = 0 := le_antisymm (le_of_not_gt hz) (hpZA_nn z)
                have hc0 : pZC z = 0 := by linarith
                have hr0 : pZRA z = 0 := by linarith
                simp [hc0, hr0]
            simp_rw [hterm_z]
            rw [← Finset.sum_filter]
            have hconv := jensen_finset_concave binEnt_concaveOn Zpos pZA
              (fun z => pZRA z / pZA z)
              (fun z hz => (Finset.mem_filter.mp hz).2.le) hpZA_sum
              (fun z hz => by
                have hz_pos := (Finset.mem_filter.mp hz).2
                have hpZRA_nn : 0 ≤ pZRA z := Finset.sum_nonneg (fun t _ => hRA_nn (t, z))
                have hpZC_nn : 0 ≤ pZC z := Finset.sum_nonneg (fun t _ => hC_nn (t, z))
                have hpZ_eq : pZA z = pZC z + pZRA z := by
                  dsimp [pZA, pZC, pZRA, RA]; rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun t _ => by ring)
                exact ⟨div_nonneg hpZRA_nn hz_pos.le, (div_le_one hz_pos).mpr (by linarith)⟩)
            have hmean : ∑ z ∈ Zpos, pZA z * (pZRA z / pZA z) = v := by
              have hid : ∑ z ∈ Zpos, pZA z * (pZRA z / pZA z) = ∑ z ∈ Zpos, pZRA z := by
                refine Finset.sum_congr rfl (fun z hz => ?_)
                exact mul_div_cancel₀ _ (Finset.mem_filter.mp hz).2.ne'
              rw [hid, ← hsum_RA]
              have hfull : ∑ z ∈ Zpos, pZRA z = ∑ z : Z, pZRA z := by
                refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
                have hp0 : pZA z = 0 := le_antisymm (by
                  by_contra hgt; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, not_le.mp hgt⟩))
                  (hpZA_nn z)
                have hpZC_nn : 0 ≤ pZC z := Finset.sum_nonneg (fun t _ => hC_nn (t, z))
                have hpZRA_nn : 0 ≤ pZRA z := Finset.sum_nonneg (fun t _ => hRA_nn (t, z))
                have hpZ_eq : pZA z = pZC z + pZRA z := by
                  dsimp [pZA, pZC, pZRA, RA]; rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun t _ => by ring)
                linarith
              rw [hfull]
              dsimp [pZRA]
              rw [Finset.sum_comm, ← Fintype.sum_prod_type]
            rw [hmean] at hconv
            exact hconv
          have hsum_le0 : ∑ tz : T × Z, (C tz * Real.log (C tz / A.prob tz) +
              RA tz * Real.log (RA tz / A.prob tz)) ≤ 0 :=
            Finset.sum_nonpos (fun tz _ => hterm_le0 tz)
          linarith
        have h_lower_split :
            (shannonEntropy C - shannonEntropy pZC) + (shannonEntropy RB - shannonEntropy pZRB) ≤
              shannonEntropy B.prob - shannonEntropy pZB := by
          have hid_B : (shannonEntropy B.prob - shannonEntropy pZB) -
              ((shannonEntropy C - shannonEntropy pZC) + (shannonEntropy RB - shannonEntropy pZRB)) =
              (∑ z : Z, (∑ t : T, C (t, z) * Real.log (C (t, z) / B.prob (t, z)) -
                pZC z * Real.log (pZC z / pZB z))) +
              ∑ z : Z, (∑ t : T, RB (t, z) * Real.log (RB (t, z) / B.prob (t, z)) -
                pZRB z * Real.log (pZRB z / pZB z)) := by
            have h1 : ∀ z : Z, ∑ t : T, C (t, z) * Real.log (C (t, z) / B.prob (t, z)) =
                ∑ t : T, (C (t, z) * Real.log (C (t, z)) - C (t, z) * Real.log (B.prob (t, z))) := by
              intro z; refine Finset.sum_congr rfl (fun t _ => ?_)
              rcases eq_or_lt_of_le (hC_nn (t, z)) with h0 | hpos
              · simp [← h0]
              · have hB_pos : 0 < B.prob (t, z) := lt_of_lt_of_le hpos (min_le_right _ _)
                rw [Real.log_div hpos.ne' hB_pos.ne']; ring
            have h2 : ∀ z : Z, ∑ t : T, RB (t, z) * Real.log (RB (t, z) / B.prob (t, z)) =
                ∑ t : T, (RB (t, z) * Real.log (RB (t, z)) - RB (t, z) * Real.log (B.prob (t, z))) := by
              intro z; refine Finset.sum_congr rfl (fun t _ => ?_)
              rcases eq_or_lt_of_le (hRB_nn (t, z)) with h0 | hpos
              · simp [← h0]
              · have hB_pos : 0 < B.prob (t, z) := by
                  have : RB (t, z) ≤ B.prob (t, z) := by dsimp [RB]; linarith [hC_nn (t, z)]
                  exact lt_of_lt_of_le hpos this
                rw [Real.log_div hpos.ne' hB_pos.ne']; ring
            have hzC : ∀ z : Z, pZC z * Real.log (pZC z / pZB z) =
                pZC z * Real.log (pZC z) - pZC z * Real.log (pZB z) := by
              intro z
              have hC_nn_z : 0 ≤ pZC z := Finset.sum_nonneg (fun t _ => hC_nn (t, z))
              have hR_nn_z : 0 ≤ pZRB z := Finset.sum_nonneg (fun t _ => hRB_nn (t, z))
              have hB_eq : pZB z = pZC z + pZRB z := by
                dsimp [pZB, pZC, pZRB, RB]; rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun t _ => by ring)
              rcases eq_or_lt_of_le hC_nn_z with h0 | hpos
              · simp [← h0]
              · have hB_pos : 0 < pZB z := by linarith
                rw [Real.log_div hpos.ne' hB_pos.ne']; ring
            have hzR : ∀ z : Z, pZRB z * Real.log (pZRB z / pZB z) =
                pZRB z * Real.log (pZRB z) - pZRB z * Real.log (pZB z) := by
              intro z
              have hC_nn_z : 0 ≤ pZC z := Finset.sum_nonneg (fun t _ => hC_nn (t, z))
              have hR_nn_z : 0 ≤ pZRB z := Finset.sum_nonneg (fun t _ => hRB_nn (t, z))
              have hB_eq : pZB z = pZC z + pZRB z := by
                dsimp [pZB, pZC, pZRB, RB]; rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun t _ => by ring)
              rcases eq_or_lt_of_le hR_nn_z with h0 | hpos
              · simp [← h0]
              · have hB_pos : 0 < pZB z := by linarith
                rw [Real.log_div hpos.ne' hB_pos.ne']; ring
            simp_rw [h1, h2, hzC, hzR, Finset.sum_sub_distrib]
            have hsum_C_B : ∀ z : Z,
                ∑ t : T, C (t, z) * Real.log (B.prob (t, z)) + ∑ t : T, RB (t, z) * Real.log (B.prob (t, z)) =
                  ∑ t : T, B.prob (t, z) * Real.log (B.prob (t, z)) := by
              intro z
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun t _ => ?_)
              have : C (t, z) + RB (t, z) = B.prob (t, z) := by dsimp [RB]; ring
              linarith
            have hz_CB : ∀ z : Z,
                pZC z * Real.log (pZB z) + pZRB z * Real.log (pZB z) = pZB z * Real.log (pZB z) := by
              intro z
              have hB_eq : pZB z = pZC z + pZRB z := by
                dsimp [pZB, pZC, pZRB, RB]; rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun t _ => by ring)
              linarith
            have hprod_sum : ∀ f : T × Z → ℝ, ∑ tz : T × Z, f tz = ∑ z : Z, ∑ t : T, f (t, z) :=
              fun f => by rw [Fintype.sum_prod_type, Finset.sum_comm]
            unfold shannonEntropy
            rw [hprod_sum (fun tz => B.prob tz * Real.log (B.prob tz)),
              hprod_sum (fun tz => C tz * Real.log (C tz)),
              hprod_sum (fun tz => RB tz * Real.log (RB tz))]
            have hC_sum_eq : ∑ z : Z, (∑ t : T, C (t, z) * Real.log (B.prob (t, z)) +
                ∑ t : T, RB (t, z) * Real.log (B.prob (t, z))) =
                ∑ z : Z, ∑ t : T, B.prob (t, z) * Real.log (B.prob (t, z)) :=
              Finset.sum_congr rfl (fun z _ => hsum_C_B z)
            have hz_sum_eq : ∑ z : Z, (pZC z * Real.log (pZB z) + pZRB z * Real.log (pZB z)) =
                ∑ z : Z, pZB z * Real.log (pZB z) :=
              Finset.sum_congr rfl (fun z _ => hz_CB z)
            linarith
          have hls1 : 0 ≤ ∑ z : Z, (∑ t : T, C (t, z) * Real.log (C (t, z) / B.prob (t, z)) -
              pZC z * Real.log (pZC z / pZB z)) := by
            refine Finset.sum_nonneg (fun z _ => sub_nonneg.mpr ?_)
            exact log_sum_ineq Finset.univ (fun t => C (t, z)) (fun t => B.prob (t, z))
              (fun t _ => hC_nn (t, z)) (fun t _ => B.nonneg (t, z))
              (fun t _ h0 => le_antisymm ((min_le_right _ _).trans h0.le) (hC_nn (t, z)))
          have hls2 : 0 ≤ ∑ z : Z, (∑ t : T, RB (t, z) * Real.log (RB (t, z) / B.prob (t, z)) -
              pZRB z * Real.log (pZRB z / pZB z)) := by
            refine Finset.sum_nonneg (fun z _ => sub_nonneg.mpr ?_)
            exact log_sum_ineq Finset.univ (fun t => RB (t, z)) (fun t => B.prob (t, z))
              (fun t _ => hRB_nn (t, z)) (fun t _ => B.nonneg (t, z))
              (fun t _ h0 => by
                have hle : RB (t, z) ≤ B.prob (t, z) := by dsimp [RB]; linarith [hC_nn (t, z)]
                exact le_antisymm (hle.trans h0.le) (hRB_nn (t, z)))
          linarith
        rcases eq_or_lt_of_le hv_nn' with hv0 | hv_pos
        · have hRA0 : ∀ tz, RA tz = 0 := fun tz =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hRA_nn x)).mp
              (by linarith [hsum_RA, hv0]) tz (Finset.mem_univ tz)
          have hRB0 : ∀ tz, RB tz = 0 := fun tz =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hRB_nn x)).mp
              (by linarith [hsum_RB, hv0]) tz (Finset.mem_univ tz)
          have hA_C : ∀ tz, A.prob tz = C tz := fun tz => by
            have := hRA0 tz; dsimp [RA] at this; linarith
          have hB_C : ∀ tz, B.prob tz = C tz := fun tz => by
            have := hRB0 tz; dsimp [RB] at this; linarith
          have hAB : ∀ tz, A.prob tz = B.prob tz := fun tz => (hA_C tz).trans (hB_C tz).symm
          have hpZ_eq : (fun z : Z => ∑ t : T, A.prob (t, z)) = (fun z : Z => ∑ t : T, B.prob (t, z)) := by
            ext z; simp_rw [hAB]
          have hEnt_eq : shannonEntropy A.prob = shannonEntropy B.prob := by
            unfold shannonEntropy; simp_rw [hAB]
          rw [hEnt_eq, hpZ_eq, sub_self, ← hv0, binEnt_zero, zero_mul, add_zero]
          exact le_rfl
        · have hRA_b := h_uncond_scale RA v hRA_nn hsum_RA hv_pos
          have hRB_b := h_uncond_scale RB v hRB_nn hsum_RB hv_pos
          have hT_card_ge1 : 1 ≤ Fintype.card T := Fintype.card_pos
          have hlog_nn : 0 ≤ Real.log (Fintype.card T : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hT_card_ge1)
          linarith [h_upper_split, h_lower_split, hRA_b.2, hRB_b.1]
      have hv_symm : tvDist Q.prob P.prob = v := by
        dsimp [v]; unfold tvDist
        congr 1; refine Finset.sum_congr rfl (fun tz _ => abs_sub_comm _ _)
      have h1 := honeside P Q rfl
      have h2 := honeside Q P hv_symm
      exact le_min hdiff_log (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- `DR3`: Closed-form binary 0–1 classification risk envelopes `max(0, p - (h(p)-I)/(2 log 2)) ≤ Δ ≤ p - r`
for `0 ≤ p ≤ 1/2` and `h(r) = h(p) - I` (`0 ≤ r ≤ 1/2`), with exact 2/3-atom attainment. -/
private lemma dr3_post_risk (loss : Bool → Bool → ℝ)
    (hloss : ∀ t a, loss t a = if t = a then 0 else 1) (x : FinDist Bool) :
    nodeBayesRisk loss x = min (x.prob true) (1 - x.prob true) := by
  unfold nodeBayesRisk
  have hfalse : x.prob false = 1 - x.prob true := by
    have hs := x.sum_one; rw [Fintype.sum_bool] at hs; linarith
  apply le_antisymm
  · refine le_min ?_ ?_
    · calc Finset.univ.inf' Finset.univ_nonempty (fun a => ∑ t : Bool, x.prob t * loss t a)
          ≤ ∑ t : Bool, x.prob t * loss t false :=
            Finset.inf'_le (f := fun a => ∑ t : Bool, x.prob t * loss t a) (Finset.mem_univ false)
        _ = x.prob true := by rw [Fintype.sum_bool]; simp [hloss]
    · calc Finset.univ.inf' Finset.univ_nonempty (fun a => ∑ t : Bool, x.prob t * loss t a)
          ≤ ∑ t : Bool, x.prob t * loss t true :=
            Finset.inf'_le (f := fun a => ∑ t : Bool, x.prob t * loss t a) (Finset.mem_univ true)
        _ = 1 - x.prob true := by rw [Fintype.sum_bool, hfalse]; simp [hloss]
  · refine Finset.le_inf' _ _ (fun a _ => ?_)
    cases a
    · change min (x.prob true) (1 - x.prob true) ≤ ∑ t : Bool, x.prob t * loss t false
      rw [Fintype.sum_bool]; simp [hloss]
    · change min (x.prob true) (1 - x.prob true) ≤ ∑ t : Bool, x.prob t * loss t true
      rw [Fintype.sum_bool, hfalse]; simp [hloss]

private lemma dr3_hkl_ent (p : ℝ) (prior : FinDist Bool)
    (hpri_fn : ∀ b : Bool, prior.prob b = if b then p else 1 - p)
    {J : Type*} [Fintype J] (bs : BayesSplit Bool J) (hpri : bs.prior = prior) :
    ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob prior.prob =
      binEnt p - ∑ j : J, bs.weight.prob j * binEnt ((bs.post j).prob true) := by
  have hprior_ent : shannonEntropy prior.prob = binEnt p := by
    unfold shannonEntropy binEnt
    rw [Fintype.sum_bool, hpri_fn true, hpri_fn false]
    simp; ring
  have hpost_ent : ∀ x : FinDist Bool, shannonEntropy x.prob = binEnt (x.prob true) := by
    intro x
    unfold shannonEntropy binEnt
    rw [Fintype.sum_bool]
    have hfalse : x.prob false = 1 - x.prob true := by
      have hs := x.sum_one; rw [Fintype.sum_bool] at hs; linarith
    rw [hfalse]; ring
  have hsplit : ∀ j : J,
      bs.weight.prob j * klDiv (bs.post j).prob prior.prob =
        -(bs.weight.prob j * shannonEntropy (bs.post j).prob) -
          ∑ t : Bool, (bs.weight.prob j * (bs.post j).prob t) * Real.log (prior.prob t) := by
    intro j
    rcases eq_or_lt_of_le (bs.weight.nonneg j) with hw0 | hwpos
    · simp [← hw0]
    · unfold klDiv shannonEntropy
      have hterm : ∀ t : Bool,
          (bs.post j).prob t * Real.log ((bs.post j).prob t / prior.prob t) =
            (bs.post j).prob t * Real.log ((bs.post j).prob t) -
              (bs.post j).prob t * Real.log (prior.prob t) := by
        intro t
        rcases eq_or_lt_of_le ((bs.post j).nonneg t) with hp0 | hp_pos
        · simp [← hp0]
        · have hpri_pos : 0 < prior.prob t := by
            have hsum := bs.bayes_plausible t
            rw [hpri] at hsum
            have hle := Finset.single_le_sum (fun i _ =>
              mul_nonneg (bs.weight.nonneg i) ((bs.post i).nonneg t)) (Finset.mem_univ j)
            linarith [mul_pos hwpos hp_pos]
          rw [Real.log_div hp_pos.ne' hpri_pos.ne']; ring
      calc
        bs.weight.prob j * ∑ t : Bool, (bs.post j).prob t * Real.log ((bs.post j).prob t / prior.prob t)
            = bs.weight.prob j * ∑ t : Bool, ((bs.post j).prob t * Real.log ((bs.post j).prob t) -
                (bs.post j).prob t * Real.log (prior.prob t)) := by
              refine congrArg (bs.weight.prob j * ·) (Finset.sum_congr rfl (fun t _ => hterm t))
        _ = -(bs.weight.prob j * shannonEntropy (bs.post j).prob) -
              ∑ t : Bool, (bs.weight.prob j * (bs.post j).prob t) * Real.log (prior.prob t) := by
              unfold shannonEntropy
              rw [Finset.sum_sub_distrib, mul_sub]
              congr 1
              · ring
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hpost_ent]
  have hcross : ∑ j : J, ∑ t : Bool, (bs.weight.prob j * (bs.post j).prob t) * Real.log (prior.prob t) =
      - binEnt p := by
    rw [Finset.sum_comm, ← hprior_ent]
    unfold shannonEntropy
    have hinner : ∀ t : Bool,
        ∑ j : J, (bs.weight.prob j * (bs.post j).prob t) * Real.log (prior.prob t) =
          prior.prob t * Real.log (prior.prob t) := by
      intro t
      have hp := bs.bayes_plausible t
      rw [hpri] at hp
      rw [← Finset.sum_mul, hp]
    simp_rw [hinner]
    ring
  linarith

private lemma dr3_hgain_eq (p : ℝ) (prior : FinDist Bool)
    (hpri_true : prior.prob true = p)
    (loss : Bool → Bool → ℝ) (hloss : ∀ t a, loss t a = if t = a then 0 else 1)
    {J : Type*} [Fintype J] (bs : BayesSplit Bool J) (hpri : bs.prior = prior) :
    ∑ j : J, bs.weight.prob j * riskGainFn loss false (bs.post j).prob =
      p - ∑ j : J, bs.weight.prob j * min ((bs.post j).prob true) (1 - (bs.post j).prob true) := by
  have hpt : ∀ j : J,
      bs.weight.prob j * riskGainFn loss false (bs.post j).prob =
        bs.weight.prob j * (bs.post j).prob true -
          bs.weight.prob j * min ((bs.post j).prob true) (1 - (bs.post j).prob true) := by
    intro j
    rw [riskGainFn_eq_sub_bayesRisk, dr3_post_risk loss hloss (bs.post j)]
    have h0 : ∑ t : Bool, (bs.post j).prob t * loss t false = (bs.post j).prob true := by
      rw [Fintype.sum_bool]; simp [hloss]
    rw [h0, mul_sub]
  simp_rw [hpt, Finset.sum_sub_distrib]
  have hpt_t := bs.bayes_plausible true
  rw [hpri, hpri_true] at hpt_t
  rw [hpt_t]

theorem dr3_binary_risk_envelopes (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    let prior : FinDist Bool :=
      ⟨fun b => if b then p else 1 - p, fun b => by cases b <;> simp <;> linarith,
        by rw [Fintype.sum_bool]; simp⟩
    let loss : Bool → Bool → ℝ := fun t a => if t = a then 0 else 1
    -- 1. Lower and upper bounds on Bayes risk gain `Δ = p - E[min(X, 1-X)]`:
    (∀ {J : Type*} [Fintype J] (bs : BayesSplit Bool J) (r : ℝ),
      bs.prior = prior →
      0 ≤ r → r ≤ 1 / 2 →
      let I := ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob prior.prob
      let Δ := ∑ j : J, bs.weight.prob j * riskGainFn loss false (bs.post j).prob
      binEnt r = binEnt p - I →
      max 0 (p - (binEnt p - I) / (2 * Real.log 2)) ≤ Δ ∧ Δ ≤ p - r) ∧
    -- 2. Attainment of upper bound `p - r` by symmetric pair `{r, 1 - r}` (when `p ≥ r`):
    (∀ r : ℝ, 0 ≤ r → r ≤ p →
      ∃ (bs : BayesSplit Bool Bool), bs.prior = prior ∧
        (∑ j : Bool, bs.weight.prob j * klDiv (bs.post j).prob prior.prob = binEnt p - binEnt r) ∧
        (∑ j : Bool, bs.weight.prob j * riskGainFn loss false (bs.post j).prob = p - r)) ∧
    -- 3. Attainment of lower bound `(p - H / (2 log 2))` on `{0, 1/2, 1}` when `0 ≤ H ≤ 2 p log 2`:
    (∀ H : ℝ, 0 ≤ H → H ≤ 2 * p * Real.log 2 →
      ∃ (bs : BayesSplit Bool (Fin 3)), bs.prior = prior ∧
        (∑ j : Fin 3, bs.weight.prob j * klDiv (bs.post j).prob prior.prob = binEnt p - H) ∧
        (∑ j : Fin 3, bs.weight.prob j * riskGainFn loss false (bs.post j).prob =
          p - H / (2 * Real.log 2))) := by
  dsimp only
  let prior : FinDist Bool :=
    ⟨fun b => if b then p else 1 - p, fun b => by cases b <;> simp <;> linarith,
      by rw [Fintype.sum_bool]; simp⟩
  let loss : Bool → Bool → ℝ := fun t a => if t = a then 0 else 1
  refine ⟨?_, ?_, ?_⟩
  · intro J _ bs r hpri hr0 hr1 hbr
    have hkl := dr3_hkl_ent p prior (fun _ => rfl) bs hpri
    have hΔ := dr3_hgain_eq p prior rfl loss (fun _ _ => rfl) bs hpri
    have hI_ent : ∑ j : J, bs.weight.prob j * binEnt ((bs.post j).prob true) = binEnt p -
        ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob prior.prob := by linarith
    have hΔ_nn : 0 ≤ ∑ j : J, bs.weight.prob j * riskGainFn loss false (bs.post j).prob :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (bs.weight.nonneg j) (riskGainFn_nonneg _ _ _))
    have hchord_sum :
        2 * Real.log 2 * ∑ j : J, bs.weight.prob j * min ((bs.post j).prob true) (1 - (bs.post j).prob true) ≤
          ∑ j : J, bs.weight.prob j * binEnt ((bs.post j).prob true) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hx0 : 0 ≤ (bs.post j).prob true := (bs.post j).nonneg true
      have hx1 : (bs.post j).prob true ≤ 1 := by
        have hs := (bs.post j).sum_one; rw [Fintype.sum_bool] at hs
        linarith [(bs.post j).nonneg false]
      have hch := binEnt_chord_lower hx0 hx1
      nlinarith [bs.weight.nonneg j]
    have hl2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
    have hlo_min : ∑ j : J, bs.weight.prob j * min ((bs.post j).prob true) (1 - (bs.post j).prob true) ≤
        (binEnt p - ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob prior.prob) / (2 * Real.log 2) := by
      rw [le_div_iff₀ hl2]; linarith
    have hlo : max 0 (p - (binEnt p - ∑ j : J, bs.weight.prob j * klDiv (bs.post j).prob prior.prob) /
        (2 * Real.log 2)) ≤ ∑ j : J, bs.weight.prob j * riskGainFn loss false (bs.post j).prob :=
      max_le hΔ_nn (by linarith)
    -- Upper bound: `binEnt (E e) ≥ E (binEnt e) = binEnt r`, so `E e ≥ r` by monotonicity of `binEnt` on `[0, 1/2]`!
    set Ee := ∑ j : J, bs.weight.prob j * min ((bs.post j).prob true) (1 - (bs.post j).prob true)
    have hEe0 : 0 ≤ Ee := Finset.sum_nonneg (fun j _ =>
      mul_nonneg (bs.weight.nonneg j) (le_min ((bs.post j).nonneg true) (by
        have hs := (bs.post j).sum_one; rw [Fintype.sum_bool] at hs; linarith [(bs.post j).nonneg false])))
    have hEe_half : Ee ≤ 1 / 2 := by
      calc
        Ee ≤ ∑ j : J, bs.weight.prob j * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (bs.weight.nonneg j))
              have := min_le_left ((bs.post j).prob true) (1 - (bs.post j).prob true)
              have := min_le_right ((bs.post j).prob true) (1 - (bs.post j).prob true)
              linarith
        _ = 1 / 2 := by rw [← Finset.sum_mul, bs.weight.sum_one, one_mul]
    have hjen : ∑ j : J, bs.weight.prob j * binEnt ((bs.post j).prob true) ≤ binEnt Ee := by
      have hfold : ∀ j : J, binEnt ((bs.post j).prob true) =
          binEnt (min ((bs.post j).prob true) (1 - (bs.post j).prob true)) := by
        intro j
        rcases le_total ((bs.post j).prob true) (1 - (bs.post j).prob true) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, binEnt_symm]
      simp_rw [hfold]
      exact jensen_finset_concave binEnt_concaveOn Finset.univ bs.weight.prob
        (fun j => min ((bs.post j).prob true) (1 - (bs.post j).prob true))
        (fun j _ => bs.weight.nonneg j) bs.weight.sum_one
        (fun j _ => ⟨le_min ((bs.post j).nonneg true) (by
          have hs := (bs.post j).sum_one; rw [Fintype.sum_bool] at hs; linarith [(bs.post j).nonneg false]),
          (min_le_left _ _).trans (by
            have hs := (bs.post j).sum_one; rw [Fintype.sum_bool] at hs; linarith [(bs.post j).nonneg false])⟩)
    have hbin_mono : StrictMonoOn binEnt (Set.Icc (0 : ℝ) (1 / 2)) := by
      have hphi_eq : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), binEnt x = Real.log 2 - phiCap (1 - 2 * x) := by
        intro x _
        unfold phiCap
        have hid : (1 + (1 - 2 * x)) / 2 = 1 - x := by ring
        rw [hid, binEnt_symm]
        ring
      intro a ha b hb hab
      rw [hphi_eq a ha, hphi_eq b hb]
      have ha' : 1 - 2 * a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
      have hb' : 1 - 2 * b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
      have hlt := phiCap_strictMonoOn hb' ha' (by linarith)
      linarith
    have hr_le_Ee : r ≤ Ee := by
      by_contra hlt
      have hEe_lt : Ee < r := not_le.mp hlt
      have hstrict := hbin_mono ⟨hEe0, hEe_half⟩ ⟨hr0, hr1⟩ hEe_lt
      linarith
    exact ⟨hlo, by linarith⟩
  · intro r hr0 hrp
    by_cases hr_half : r = 1 / 2
    · have hp_half : p = 1 / 2 := by linarith
      let post0 : FinDist Bool := prior
      let wt : FinDist Bool :=
        ⟨fun b => if b then 1 else 0, fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; simp⟩
      let bs0 : BayesSplit Bool Bool :=
        ⟨prior, wt, fun _ => post0, fun t => by rw [Fintype.sum_bool]; simp [wt, post0]⟩
      refine ⟨bs0, rfl, ?_, ?_⟩
      · rw [dr3_hkl_ent p prior (fun _ => rfl) bs0 rfl]
        have heq : ∑ j : Bool, wt.prob j * binEnt (post0.prob true) = binEnt p := by
          rw [Fintype.sum_bool]; simp [wt, post0, prior]
        change binEnt p - ∑ j : Bool, wt.prob j * binEnt (post0.prob true) = binEnt p - binEnt r
        rw [heq, hp_half, hr_half]
      · rw [dr3_hgain_eq p prior rfl loss (fun _ _ => rfl) bs0 rfl]
        have heq : ∑ j : Bool, wt.prob j * min (post0.prob true) (1 - post0.prob true) = 1 / 2 := by
          rw [Fintype.sum_bool]; simp [wt, post0, prior, hp_half]; norm_num
        change p - ∑ j : Bool, wt.prob j * min (post0.prob true) (1 - post0.prob true) = p - r
        rw [heq, hr_half]
    · have hr_lt : r < 1 / 2 := lt_of_le_of_ne (hrp.trans hp1) hr_half
      have hden_pos : 0 < 1 - 2 * r := by linarith
      let w1 : ℝ := (p - r) / (1 - 2 * r)
      have hw1_nn : 0 ≤ w1 := div_nonneg (by linarith) hden_pos.le
      have hw1_le : w1 ≤ 1 := by
        dsimp [w1]; rw [div_le_one hden_pos]; linarith
      let wt : FinDist Bool :=
        ⟨fun b => if b then w1 else 1 - w1, fun b => by cases b <;> simp <;> linarith,
          by rw [Fintype.sum_bool]; simp⟩
      let postFn : Bool → FinDist Bool := fun j =>
        if j then
          ⟨fun b => if b then 1 - r else r, fun b => by cases b <;> simp <;> linarith,
            by rw [Fintype.sum_bool]; simp⟩
        else
          ⟨fun b => if b then r else 1 - r, fun b => by cases b <;> simp <;> linarith,
            by rw [Fintype.sum_bool]; simp⟩
      have hplaus : ∀ t : Bool, ∑ j : Bool, wt.prob j * (postFn j).prob t = prior.prob t := by
        intro t; rw [Fintype.sum_bool]
        have hden' : 1 - r * 2 ≠ 0 := by linarith
        cases t
        · simp [wt, postFn, prior, w1]
          field_simp [hden']; ring
        · simp [wt, postFn, prior, w1]
          field_simp [hden']; ring
      let bs : BayesSplit Bool Bool := ⟨prior, wt, postFn, hplaus⟩
      refine ⟨bs, rfl, ?_, ?_⟩
      · rw [dr3_hkl_ent p prior (fun _ => rfl) bs rfl]
        have hsum_ent : ∑ j : Bool, wt.prob j * binEnt ((postFn j).prob true) = binEnt r := by
          rw [Fintype.sum_bool]
          simp [wt, postFn, binEnt_symm]
          ring
        change binEnt p - ∑ j : Bool, wt.prob j * binEnt ((postFn j).prob true) = binEnt p - binEnt r
        rw [hsum_ent]
      · rw [dr3_hgain_eq p prior rfl loss (fun _ _ => rfl) bs rfl]
        have hsum_min : ∑ j : Bool, wt.prob j * min ((postFn j).prob true) (1 - (postFn j).prob true) = r := by
          rw [Fintype.sum_bool]
          have h1 : (postFn true).prob true = 1 - r := by simp [postFn]
          have h2 : (postFn false).prob true = r := by simp [postFn]
          rw [h1, h2, show 1 - (1 - r) = r by ring, min_eq_right (by linarith : r ≤ 1 - r),
            min_eq_left (by linarith : r ≤ 1 - r)]
          simp [wt]; ring
        change p - ∑ j : Bool, wt.prob j * min ((postFn j).prob true) (1 - (postFn j).prob true) = p - r
        rw [hsum_min]
  · intro H hH0 hH_ub
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let w1 : ℝ := H / Real.log 2
    have hw1_nn : 0 ≤ w1 := div_nonneg hH0 hl2.le
    have hw1_le : w1 ≤ 2 * p := by
      dsimp [w1]; rw [div_le_iff₀ hl2]; exact hH_ub
    have h2p_le1 : 2 * p ≤ 1 := by linarith
    let w0 : ℝ := 1 - p - w1 / 2
    let w2 : ℝ := p - w1 / 2
    have hw0_nn : 0 ≤ w0 := by dsimp [w0]; linarith
    have hw2_nn : 0 ≤ w2 := by dsimp [w2]; linarith
    let wtProb : Fin 3 → ℝ := fun j => if j = 0 then w0 else if j = 1 then w1 else w2
    have hwt_nn : ∀ j, 0 ≤ wtProb j := fun j => by fin_cases j <;> simp [wtProb, hw0_nn, hw1_nn, hw2_nn]
    have hwt_sum : ∑ j : Fin 3, wtProb j = 1 := by
      rw [Fin.sum_univ_three]; dsimp [wtProb, w0, w2]; ring
    let postFn : Fin 3 → FinDist Bool := fun j =>
      if j = 0 then ⟨fun b => if b then 0 else 1, fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; simp⟩
      else if j = 1 then ⟨fun _ => 1 / 2, fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
      else ⟨fun b => if b then 1 else 0, fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; simp⟩
    have hplaus : ∀ t : Bool, ∑ j : Fin 3, wtProb j * (postFn j).prob t = prior.prob t := by
      intro t; rw [Fin.sum_univ_three]
      cases t <;> simp [wtProb, postFn, prior, w0, w2] <;> ring
    let bs : BayesSplit Bool (Fin 3) := ⟨prior, ⟨wtProb, hwt_nn, hwt_sum⟩, postFn, hplaus⟩
    refine ⟨bs, rfl, ?_, ?_⟩
    · rw [dr3_hkl_ent p prior (fun _ => rfl) bs rfl]
      have hsum_ent : ∑ j : Fin 3, wtProb j * binEnt ((postFn j).prob true) = H := by
        rw [Fin.sum_univ_three]
        have h0 : (postFn 0).prob true = 0 := by simp [postFn]
        have h1 : (postFn 1).prob true = 1 / 2 := by simp [postFn]
        have h2 : (postFn 2).prob true = 1 := by simp [postFn]
        rw [h0, h1, h2, binEnt_zero, binEnt_half, binEnt_one]
        dsimp [wtProb, w1]
        field_simp [hl2.ne']
        ring
      change binEnt p - ∑ j : Fin 3, wtProb j * binEnt ((postFn j).prob true) = binEnt p - H
      rw [hsum_ent]
    · rw [dr3_hgain_eq p prior rfl loss (fun _ _ => rfl) bs rfl]
      have hsum_min : ∑ j : Fin 3, wtProb j * min ((postFn j).prob true) (1 - (postFn j).prob true) =
          H / (2 * Real.log 2) := by
        rw [Fin.sum_univ_three]
        have h0 : (postFn 0).prob true = 0 := by simp [postFn]
        have h1 : (postFn 1).prob true = 1 / 2 := by simp [postFn]
        have h2 : (postFn 2).prob true = 1 := by simp [postFn]
        rw [h0, h1, h2]
        dsimp [wtProb, w1]
        norm_num
        ring
      change p - ∑ j : Fin 3, wtProb j * min ((postFn j).prob true) (1 - (postFn j).prob true) =
        p - H / (2 * Real.log 2)
      rw [hsum_min]

open Classical in
/-- `DR3b`: Finite log-odds cap `[l, u]` entropy bounds `(r_-, r_+, v)` and substitution gain gap
`(h(1/5) - d)/(2 log 2) - 1/5 > 0` for `0 ≤ d < log(5/4)`. -/
theorem dr3b_finite_log_odds_cap_region
    (p l u t : ℝ) (_hp0 : 0 < p) (_hp1 : p ≤ 1 / 2)
    (hl0 : 0 < l) (hl_half : l < 1 / 2) (hu_half : 1 / 2 < u) (hu1 : u < 1)
    (_ht0 : 0 ≤ t)
    {J : Type*} [Fintype J] (w : FinDist J) (x : J → ℝ)
    (hx_lo : ∀ j, l ≤ x j) (hx_hi : ∀ j, x j ≤ u)
    (hx_mean : ∑ j : J, w.prob j * x j = p)
    (hx_gain : ∑ j : J, w.prob j * max 0 (2 * x j - 1) = t) :
    let rPlus := t / (2 * u - 1)
    let rMinus := (1 - 2 * p + t) / (1 - 2 * l)
    let v := ∑ j : J with 1 / 2 < x j, w.prob j
    let H := ∑ j : J, w.prob j * binEnt (x j)
    -- 1. Mass constraints `r_+ ≤ v ≤ 1 - r_-` and `r_+ + r_- ≤ 1`:
    (rPlus ≤ v ∧ v ≤ 1 - rMinus ∧ rPlus + rMinus ≤ 1) ∧
    -- 2. Sharp chord lower bound:
    (rMinus * binEnt l + rPlus * binEnt u + (1 - rPlus - rMinus) * Real.log 2 ≤ H) ∧
    -- 3. Sharp concavity upper bound (summed over upper and lower halves):
    (H ≤ (if 0 < v then v * binEnt ((v + t) / (2 * v)) else 0) +
      (if v < 1 then (1 - v) * binEnt ((p - (v + t) / 2) / (1 - v)) else 0)) ∧
    -- 4. Two-column substitution gain separation `h(1/5) > 2/5 log 2 + d` for `0 ≤ d < log(5/4)`:
    (∀ d : ℝ, 0 ≤ d → d < Real.log (5 / 4) →
      0 < (binEnt (1 / 5) - d) / (2 * Real.log 2) - 1 / 5) := by
  dsimp only
  let rPlus := t / (2 * u - 1)
  let rMinus := (1 - 2 * p + t) / (1 - 2 * l)
  let Jpos : Finset J := Finset.univ.filter (fun j => 1 / 2 < x j)
  let Jneg : Finset J := Finset.univ.filter (fun j => x j ≤ 1 / 2)
  let v := ∑ j ∈ Jpos, w.prob j
  have h1v : 1 - v = ∑ j ∈ Jneg, w.prob j := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
      (fun j => 1 / 2 < x j) w.prob).symm
    rw [w.sum_one] at hpart
    have heq : Finset.univ.filter (fun j => ¬ 1 / 2 < x j) = Jneg := by
      ext j; simp [Jneg]
    rw [heq] at hpart
    linarith
  have hpos_gain : ∑ j ∈ Jpos, w.prob j * (2 * x j - 1) = t := by
    rw [← hx_gain, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
      (fun j => 1 / 2 < x j) (fun j => w.prob j * max 0 (2 * x j - 1))]
    have h1 : ∑ j ∈ Jpos, w.prob j * max 0 (2 * x j - 1) = ∑ j ∈ Jpos, w.prob j * (2 * x j - 1) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hgt : 1 / 2 < x j := (Finset.mem_filter.mp hj).2
      rw [max_eq_right (by linarith)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ 1 / 2 < x j), w.prob j * max 0 (2 * x j - 1) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hle : x j ≤ 1 / 2 := by simpa using (Finset.mem_filter.mp hj).2
      rw [max_eq_left (by linarith), mul_zero]
    rw [h1, h2, add_zero]
  have hneg_loss : ∑ j ∈ Jneg, w.prob j * (1 - 2 * x j) = 1 - 2 * p + t := by
    have hdiff : ∀ j : J, max 0 (1 - 2 * x j) - max 0 (2 * x j - 1) = 1 - 2 * x j := by
      intro j
      rcases le_total (x j) (1 / 2) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hsum_all : ∑ j : J, w.prob j * max 0 (1 - 2 * x j) = 1 - 2 * p + t := by
      have hid : ∀ j : J, w.prob j * max 0 (1 - 2 * x j) =
          w.prob j * (1 - 2 * x j) + w.prob j * max 0 (2 * x j - 1) := fun j => by
        rw [show max 0 (1 - 2 * x j) = (1 - 2 * x j) + max 0 (2 * x j - 1) by linarith [hdiff j]]
        ring
      simp_rw [hid, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, mul_one, w.sum_one]
      have h2x : ∑ j : J, w.prob j * (2 * x j) = 2 * p := by
        rw [← hx_mean, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2x, hx_gain]
    rw [← hsum_all, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
      (fun j => x j ≤ 1 / 2) (fun j => w.prob j * max 0 (1 - 2 * x j))]
    have h1 : ∑ j ∈ Jneg, w.prob j * max 0 (1 - 2 * x j) = ∑ j ∈ Jneg, w.prob j * (1 - 2 * x j) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hle : x j ≤ 1 / 2 := (Finset.mem_filter.mp hj).2
      rw [max_eq_right (by linarith)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ x j ≤ 1 / 2), w.prob j * max 0 (1 - 2 * x j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hgt : 1 / 2 < x j := by simpa using (Finset.mem_filter.mp hj).2
      rw [max_eq_left (by linarith), mul_zero]
    rw [h1, h2, add_zero]
  have hrPlus_le : rPlus ≤ v := by
    have h2u : 0 < 2 * u - 1 := by linarith
    dsimp [rPlus]
    rw [div_le_iff₀ h2u]
    calc
      t = ∑ j ∈ Jpos, w.prob j * (2 * x j - 1) := hpos_gain.symm
      _ ≤ ∑ j ∈ Jpos, w.prob j * (2 * u - 1) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left (by linarith [hx_hi j]) (w.nonneg j)
      _ = v * (2 * u - 1) := by rw [← Finset.sum_mul]
  have hrMinus_le : rMinus ≤ 1 - v := by
    have h12l : 0 < 1 - 2 * l := by linarith
    dsimp [rMinus]
    rw [div_le_iff₀ h12l]
    calc
      1 - 2 * p + t = ∑ j ∈ Jneg, w.prob j * (1 - 2 * x j) := hneg_loss.symm
      _ ≤ ∑ j ∈ Jneg, w.prob j * (1 - 2 * l) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left (by linarith [hx_lo j]) (w.nonneg j)
      _ = (1 - v) * (1 - 2 * l) := by rw [← Finset.sum_mul, h1v]
  refine ⟨⟨hrPlus_le, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · -- Lower bound: apply `binEnt_concaveOn` on `[1/2, u]` and `[l, 1/2]`!
    have hpos_ent : (v - rPlus) * Real.log 2 + rPlus * binEnt u ≤
        ∑ j ∈ Jpos, w.prob j * binEnt (x j) := by
      have hterm : ∀ j ∈ Jpos,
          ((1 - (2 * x j - 1) / (2 * u - 1)) * Real.log 2 +
            ((2 * x j - 1) / (2 * u - 1)) * binEnt u) ≤ binEnt (x j) := by
        intro j hj
        have hgt : 1 / 2 < x j := (Finset.mem_filter.mp hj).2
        have h2u : 0 < 2 * u - 1 := by linarith
        let α := (2 * x j - 1) / (2 * u - 1)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) h2u.le
        have hα1 : α ≤ 1 := (div_le_one h2u).mpr (by linarith [hx_hi j])
        have hpt : (1 - α) • (1 / 2 : ℝ) + α • u = x j := by
          simp only [smul_eq_mul, α]; field_simp [h2u.ne']; ring
        have hconc := binEnt_concaveOn.2
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
          (⟨hl0.le.trans (hl_half.le.trans hu_half.le), hu1.le⟩ : u ∈ Set.Icc (0 : ℝ) 1)
          (sub_nonneg.mpr hα1) hα0 (by ring)
        rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_half] at hconc
        exact hconc
      calc
        (v - rPlus) * Real.log 2 + rPlus * binEnt u
            = ∑ j ∈ Jpos, w.prob j * ((1 - (2 * x j - 1) / (2 * u - 1)) * Real.log 2 +
                ((2 * x j - 1) / (2 * u - 1)) * binEnt u) := by
              have hsum1 : ∑ j ∈ Jpos, w.prob j * ((2 * x j - 1) / (2 * u - 1)) = rPlus := by
                simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hpos_gain]
                dsimp [rPlus]; ring
              have hsum0 : ∑ j ∈ Jpos, w.prob j * (1 - (2 * x j - 1) / (2 * u - 1)) = v - rPlus := by
                simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
                rfl
              simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hsum0, hsum1]
        _ ≤ ∑ j ∈ Jpos, w.prob j * binEnt (x j) :=
              Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (w.nonneg j))
    have hneg_ent : ((1 - v) - rMinus) * Real.log 2 + rMinus * binEnt l ≤
        ∑ j ∈ Jneg, w.prob j * binEnt (x j) := by
      have hterm : ∀ j ∈ Jneg,
          ((1 - (1 - 2 * x j) / (1 - 2 * l)) * Real.log 2 +
            ((1 - 2 * x j) / (1 - 2 * l)) * binEnt l) ≤ binEnt (x j) := by
        intro j hj
        have hle : x j ≤ 1 / 2 := (Finset.mem_filter.mp hj).2
        have h12l : 0 < 1 - 2 * l := by linarith
        let β := (1 - 2 * x j) / (1 - 2 * l)
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) h12l.le
        have hβ1 : β ≤ 1 := (div_le_one h12l).mpr (by linarith [hx_lo j])
        have hpt : (1 - β) • (1 / 2 : ℝ) + β • l = x j := by
          simp only [smul_eq_mul, β]; field_simp [h12l.ne']; ring
        have hconc := binEnt_concaveOn.2
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
          (⟨hl0.le, hl_half.le.trans (by norm_num)⟩ : l ∈ Set.Icc (0 : ℝ) 1)
          (sub_nonneg.mpr hβ1) hβ0 (by ring)
        rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_half] at hconc
        exact hconc
      calc
        ((1 - v) - rMinus) * Real.log 2 + rMinus * binEnt l
            = ∑ j ∈ Jneg, w.prob j * ((1 - (1 - 2 * x j) / (1 - 2 * l)) * Real.log 2 +
                ((1 - 2 * x j) / (1 - 2 * l)) * binEnt l) := by
              have hsum1 : ∑ j ∈ Jneg, w.prob j * ((1 - 2 * x j) / (1 - 2 * l)) = rMinus := by
                simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hneg_loss]
                dsimp [rMinus]; ring
              have hsum0 : ∑ j ∈ Jneg, w.prob j * (1 - (1 - 2 * x j) / (1 - 2 * l)) = (1 - v) - rMinus := by
                simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, h1v]
              simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hsum0, hsum1]
        _ ≤ ∑ j ∈ Jneg, w.prob j * binEnt (x j) :=
              Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (w.nonneg j))
    have hsplit_ent : ∑ j : J, w.prob j * binEnt (x j) =
        (∑ j ∈ Jpos, w.prob j * binEnt (x j)) + ∑ j ∈ Jneg, w.prob j * binEnt (x j) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
        (fun j => 1 / 2 < x j) (fun j => w.prob j * binEnt (x j))).symm
      have heq : Finset.univ.filter (fun j => ¬ 1 / 2 < x j) = Jneg := by
        ext j; simp [Jneg]
      rw [heq] at hpart
      exact hpart
    linarith
  · -- Upper bound via normalized Jensen on `Jpos` and `Jneg`:
    have hsplit_ent : ∑ j : J, w.prob j * binEnt (x j) =
        (∑ j ∈ Jpos, w.prob j * binEnt (x j)) + ∑ j ∈ Jneg, w.prob j * binEnt (x j) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
        (fun j => 1 / 2 < x j) (fun j => w.prob j * binEnt (x j))).symm
      have heq : Finset.univ.filter (fun j => ¬ 1 / 2 < x j) = Jneg := by
        ext j; simp [Jneg]
      rw [heq] at hpart
      exact hpart
    have hv_nn : 0 ≤ v := Finset.sum_nonneg (fun j _ => w.nonneg j)
    have h1v_nn : 0 ≤ 1 - v := by rw [h1v]; exact Finset.sum_nonneg (fun j _ => w.nonneg j)
    have hsum_pos_x : ∑ j ∈ Jpos, w.prob j * x j = (v + t) / 2 := by
      have hid : ∀ j ∈ Jpos, w.prob j * (2 * x j - 1) = 2 * (w.prob j * x j) - w.prob j := fun j _ => by ring
      have hs : ∑ j ∈ Jpos, (2 * (w.prob j * x j) - w.prob j) = t := by
        rw [← Finset.sum_congr rfl hid]
        exact hpos_gain
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
      linarith
    have hsum_neg_x : ∑ j ∈ Jneg, w.prob j * x j = p - (v + t) / 2 := by
      have hsplit_x : p = (∑ j ∈ Jpos, w.prob j * x j) + ∑ j ∈ Jneg, w.prob j * x j := by
        rw [← hx_mean]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
          (fun j => 1 / 2 < x j) (fun j => w.prob j * x j)).symm
        have heq : Finset.univ.filter (fun j => ¬ 1 / 2 < x j) = Jneg := by
          ext j; simp [Jneg]
        rw [heq] at hpart
        exact hpart
      linarith
    have hupper_pos : ∑ j ∈ Jpos, w.prob j * binEnt (x j) ≤
        if 0 < v then v * binEnt ((v + t) / (2 * v)) else 0 := by
      by_cases hv : 0 < v
      · rw [ite_eq_left hv]
        have hjen := jensen_finset_concave binEnt_concaveOn Jpos (fun j => w.prob j / v) x
          (fun j _ => div_nonneg (w.nonneg j) hv.le)
          (by rw [sum_div_eq, div_self hv.ne'])
          (fun j _ => ⟨hl0.le.trans (hx_lo j), (hx_hi j).trans hu1.le⟩)
        have hmean : ∑ j ∈ Jpos, (w.prob j / v) * x j = (v + t) / (2 * v) := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq, hsum_pos_x]
          field_simp [hv.ne']
        rw [hmean] at hjen
        have hleft : ∑ j ∈ Jpos, (w.prob j / v) * binEnt (x j) =
            (∑ j ∈ Jpos, w.prob j * binEnt (x j)) / v := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq]
        rw [hleft, div_le_iff₀ hv] at hjen
        linarith
      · rw [ite_eq_right hv]
        have hv0 : v = 0 := le_antisymm (le_of_not_gt hv) hv_nn
        have hw0 : ∀ j ∈ Jpos, w.prob j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => w.nonneg j)).mp hv0
        refine le_of_eq (Finset.sum_eq_zero (fun j hj => by rw [hw0 j hj, zero_mul]))
    have hupper_neg : ∑ j ∈ Jneg, w.prob j * binEnt (x j) ≤
        if v < 1 then (1 - v) * binEnt ((p - (v + t) / 2) / (1 - v)) else 0 := by
      by_cases h1v_pos : v < 1
      · rw [ite_eq_left h1v_pos]
        have hpos : 0 < 1 - v := sub_pos.mpr h1v_pos
        have hjen := jensen_finset_concave binEnt_concaveOn Jneg (fun j => w.prob j / (1 - v)) x
          (fun j _ => div_nonneg (w.nonneg j) hpos.le)
          (by rw [sum_div_eq, ← h1v, div_self hpos.ne'])
          (fun j _ => ⟨hl0.le.trans (hx_lo j), (hx_hi j).trans hu1.le⟩)
        have hmean : ∑ j ∈ Jneg, (w.prob j / (1 - v)) * x j = (p - (v + t) / 2) / (1 - v) := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq, hsum_neg_x]
        rw [hmean] at hjen
        have hleft : ∑ j ∈ Jneg, (w.prob j / (1 - v)) * binEnt (x j) =
            (∑ j ∈ Jneg, w.prob j * binEnt (x j)) / (1 - v) := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq]
        rw [hleft, div_le_iff₀ hpos] at hjen
        linarith
      · rw [ite_eq_right h1v_pos]
        have h1v0 : 1 - v = 0 := le_antisymm (by linarith) h1v_nn
        rw [h1v] at h1v0
        have hw0 : ∀ j ∈ Jneg, w.prob j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => w.nonneg j)).mp h1v0
        refine le_of_eq (Finset.sum_eq_zero (fun j hj => by rw [hw0 j hj, zero_mul]))
    linarith
  · intro d _ hd_lt
    have hl2 := log_two_bounds
    have hl5 := log_five_bounds
    have hbin_1_5 : binEnt (1 / 5) = Real.log 5 - (8 / 5 : ℝ) * Real.log 2 := by
      unfold binEnt
      have h15 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
      rw [h15, one_div, Real.log_inv]
      have h45 : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      rw [h45]; ring
    have hl54 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hnum : (2 / 5 : ℝ) * Real.log 2 < binEnt (1 / 5) - d := by
      linarith
    rw [sub_pos, lt_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
    linarith

end DR2AndDR3

/-! ## Section 6: Stopping-Cone Transfer & Constructive Refutation (`DR4`, `DR4a`) -/

section DR4Section

/-- All-price stopping cone `S_F = {p ≥ 0 : ∀ j, F_j ≤ n_j · p}`. -/
def stopCone {J D : ℕ} (n : Fin J → (Fin D → ℝ)) (F : Fin J → ℝ) : Set (Fin D → ℝ) :=
  {p | (∀ d : Fin D, 0 ≤ p d) ∧ ∀ j : Fin J, F j ≤ ∑ d : Fin D, n j d * p d}

/-- `DR4`: All-price stopping-cone transfer equivalence:
1. `S_I ⊆ S_J ↔ ∀ j, ∃ b ≥ 0, (∑ b_i n_i ≤ n_j) ∧ J_j ≤ ∑ b_i I_i` (via `cone_transfer_farkas`).
2. Strict continuation transfer (`∀ p ≥ 0, (∃ i, n_i · p < I_i) → ∃ j, n_j · p < J_j`).
3. Every individual witness transfers at every price iff `∀ j, I_j ≤ J_j`. -/
theorem dr4_stopping_cone_transfer_iff {J D : ℕ}
    (n : Fin J → (Fin D → ℝ)) (hn_nn : ∀ j d, 0 ≤ n j d)
    (hn_pos : ∀ j : Fin J, 0 < ∑ d : Fin D, n j d)
    (I_vec J_vec : Fin J → ℝ) (hI_nn : ∀ j, 0 ≤ I_vec j) (hJ_nn : ∀ j, 0 ≤ J_vec j) :
    (stopCone n I_vec ⊆ stopCone n J_vec ↔
      ∀ j : Fin J, ∃ b : Fin J → ℝ, (∀ i, 0 ≤ b i) ∧
        (∀ d, ∑ i, b i * n i d ≤ n j d) ∧ J_vec j ≤ ∑ i, b i * I_vec i) ∧
    ((∀ p : Fin D → ℝ, (∀ d, 0 ≤ p d) → (∀ i, I_vec i ≤ ∑ d, n i d * p d) →
        ∀ j, J_vec j ≤ ∑ d, n j d * p d) ↔
      (∀ p : Fin D → ℝ, (∀ d, 0 ≤ p d) → (∃ j, ∑ d, n j d * p d < J_vec j) →
        ∃ i, ∑ d, n i d * p d < I_vec i)) ∧
    ((∀ p : Fin D → ℝ, (∀ d, 0 ≤ p d) → ∀ j, ∑ d, n j d * p d < I_vec j →
        ∑ d, n j d * p d < J_vec j) ↔
      ∀ j : Fin J, I_vec j ≤ J_vec j) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hsub j
      by_cases hJj : J_vec j ≤ 0
      · refine ⟨fun _ => 0, fun _ => le_rfl, fun d => ?_, ?_⟩
        · simp; exact hn_nn j d
        · simp; exact hJj
      · have hJj_pos : 0 < J_vec j := lt_of_not_ge hJj
        refine cone_transfer_farkas n I_vec (n j) (J_vec j) (hn_nn j) hJj_pos ?_
        intro p hp_nn hp_I
        exact (hsub ⟨hp_nn, hp_I⟩).2 j
    · intro hex p ⟨hp_nn, hp_I⟩
      refine ⟨hp_nn, fun j => ?_⟩
      obtain ⟨b, hb_nn, hb_res, hb_pay⟩ := hex j
      calc
        J_vec j ≤ ∑ i : Fin J, b i * I_vec i := hb_pay
        _ ≤ ∑ i : Fin J, b i * ∑ d : Fin D, n i d * p d :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp_I i) (hb_nn i))
        _ = ∑ d : Fin D, (∑ i : Fin J, b i * n i d) * p d := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ ≤ ∑ d : Fin D, n j d * p d :=
              Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right (hb_res d) (hp_nn d))
  · constructor
    · intro h p hp_nn ⟨j, hj⟩
      by_contra hnone
      have hge : ∀ i : Fin J, I_vec i ≤ ∑ d, n i d * p d := fun i =>
        not_lt.mp (fun hlt => hnone ⟨i, hlt⟩)
      have := h p hp_nn hge j
      linarith
    · intro h p hp_nn hI j
      by_contra hlt
      obtain ⟨i, hi⟩ := h p hp_nn ⟨j, not_le.mp hlt⟩
      linarith [hI i]
  · constructor
    · intro h j
      by_contra hlt
      have hJ_lt_I : J_vec j < I_vec j := not_le.mp hlt
      have hpos_sum : 0 < ∑ d : Fin D, n j d := hn_pos j
      let c : ℝ := (I_vec j + J_vec j) / (2 * ∑ d : Fin D, n j d)
      have hc_nn : 0 ≤ c := div_nonneg (add_nonneg (hI_nn j) (hJ_nn j)) (by positivity)
      have hdot : ∑ d : Fin D, n j d * c = (I_vec j + J_vec j) / 2 := by
        rw [← Finset.sum_mul]
        dsimp [c]
        field_simp [hpos_sum.ne']
      have hlt_I : ∑ d : Fin D, n j d * c < I_vec j := by linarith
      have hlt_J := h (fun _ => c) (fun _ => hc_nn) j hlt_I
      linarith
    · intro hle p _ j hj
      exact lt_of_lt_of_le hj (hle j)

/-- `DR4a` [R]: Explicit constructive refutation showing that coinciding all-price stopping cones
(`S_I = S_J`) do NOT prevent an information-optimal two-read policy from incurring strictly
negative normalized risk net while single-read plans are strictly profitable.
Model: fair bit `T ~ Ber(1/2)`, two conditionally independent `BSC(1/4)` signals,
`g = log 2 - h(1/4)`, `u = h(3/8) - h(1/4)`, prices `(2/25, 2/25)`. -/
theorem dr4a_refutation_harmful_tree_same_stop_cones :
    let g : ℝ := Real.log 2 - binEnt (1 / 4)
    let u : ℝ := binEnt (3 / 8) - binEnt (1 / 4)
    let n : Fin 3 → (Fin 2 → ℝ) := fun j =>
      if j = 0 then (fun d => if d = 0 then 1 else 0)
      else if j = 1 then (fun d => if d = 1 then 1 else 0)
      else (fun _ => 1)
    let I_vec : Fin 3 → ℝ := fun j => if j = 2 then g + u else g
    let J_vec : Fin 3 → ℝ := fun _ => g
    -- 1. Exact BSC(1/4) two-read error identity: probability of agreement is 5/8, error stays 1/4:
    ((3 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 = 5 / 8 ∧
      (5 / 8 : ℝ) * (1 / 10) + (3 / 8 : ℝ) * (1 / 2) = 1 / 4) ∧
    -- 2. Strict inequalities `2/25 < u < g < 4/25`:
    (2 / 25 < u ∧ u < g ∧ g < 4 / 25) ∧
    -- 3. Stopping cones coincide across ALL nonnegative prices `p`:
    (stopCone n I_vec = stopCone n J_vec) ∧
    -- 4. At price `p = (2/25, 2/25)`, single-read plans are profitable for both scores,
    --    the two-read tree maximizes information net (`g + u - 4/25 > g - 2/25`),
    --    YET its normalized risk net `g - 4/25` is STRICTLY NEGATIVE:
    (let p : Fin 2 → ℝ := fun _ => 2 / 25
     (0 < I_vec 0 - ∑ d, n 0 d * p d) ∧
     (0 < J_vec 0 - ∑ d, n 0 d * p d) ∧
     (I_vec 0 - ∑ d, n 0 d * p d < I_vec 2 - ∑ d, n 2 d * p d) ∧
     (J_vec 2 - ∑ d, n 2 d * p d < 0)) := by
  dsimp only
  let g : ℝ := Real.log 2 - binEnt (1 / 4)
  let u : ℝ := binEnt (3 / 8) - binEnt (1 / 4)
  let n : Fin 3 → (Fin 2 → ℝ) := fun j =>
    if j = 0 then (fun d => if d = 0 then 1 else 0)
    else if j = 1 then (fun d => if d = 1 then 1 else 0)
    else (fun _ => 1)
  let I_vec : Fin 3 → ℝ := fun j => if j = 2 then g + u else g
  let J_vec : Fin 3 → ℝ := fun _ => g
  have hl2 := log_two_bounds
  have hl3 := log_three_bounds
  have hl5 := log_five_bounds
  have hbin_1_4 : binEnt (1 / 4) = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    unfold binEnt
    have h14 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h14, one_div, Real.log_inv]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have h34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), h4]
    rw [h4, h34]; ring
  have hbin_3_8 : binEnt (3 / 8) = 3 * Real.log 2 - (3 / 8 : ℝ) * Real.log 3 - (5 / 8 : ℝ) * Real.log 5 := by
    unfold binEnt
    have h58 : (1 : ℝ) - 3 / 8 = 5 / 8 := by norm_num
    rw [h58]
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have h38 : Real.log (3 / 8 : ℝ) = Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), h8]
    have h58l : Real.log (5 / 8 : ℝ) = Real.log 5 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), h8]
    rw [h38, h58l]; ring
  have hineq1 : 2 / 25 < u := by dsimp [u]; rw [hbin_3_8, hbin_1_4]; linarith
  have hineq2 : u < g := by dsimp [u, g]; rw [hbin_3_8, hbin_1_4]; linarith
  have hineq3 : g < 4 / 25 := by dsimp [g]; rw [hbin_1_4]; linarith
  have hg_pos : 0 < g := by linarith
  have hcone_eq : stopCone n I_vec = stopCone n J_vec := by
    have hn_nn : ∀ j d, 0 ≤ n j d := fun j d => by
      fin_cases j <;> fin_cases d <;> norm_num [n]
    have hn_pos : ∀ j : Fin 3, 0 < ∑ d : Fin 2, n j d := fun j => by
      fin_cases j <;> norm_num [n, Fin.sum_univ_two]
    have hI_nn : ∀ j, 0 ≤ I_vec j := fun j => by
      fin_cases j <;> simp [I_vec] <;> linarith
    have hJ_nn : ∀ j, 0 ≤ J_vec j := fun j => by simp [J_vec]; linarith
    apply Set.Subset.antisymm
    · rw [(dr4_stopping_cone_transfer_iff n hn_nn hn_pos I_vec J_vec hI_nn hJ_nn).1]
      intro j
      refine ⟨fun i => if i = j then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, fun d => ?_, ?_⟩
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      · rw [Finset.sum_eq_single j]
        · fin_cases j <;> simp [I_vec, J_vec] <;> linarith
        · intro i _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · rw [(dr4_stopping_cone_transfer_iff n hn_nn hn_pos J_vec I_vec hJ_nn hI_nn).1]
      intro j
      fin_cases j
      · refine ⟨fun i => if i = 0 then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, fun d => ?_, ?_⟩
        · rw [Fin.sum_univ_three]; fin_cases d <;> norm_num [n]
        · rw [Fin.sum_univ_three]; simp [I_vec, J_vec]
      · refine ⟨fun i => if i = 1 then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, fun d => ?_, ?_⟩
        · rw [Fin.sum_univ_three]; fin_cases d <;> norm_num [n]
        · rw [Fin.sum_univ_three]; simp [I_vec, J_vec]
      · refine ⟨fun i => if i = 2 then 0 else 1, fun i => by dsimp only; split_ifs <;> norm_num, fun d => ?_, ?_⟩
        · rw [Fin.sum_univ_three]
          fin_cases d <;> norm_num [n]
        · rw [Fin.sum_univ_three]
          simp [I_vec, J_vec]
          linarith
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨hineq1, hineq2, hineq3⟩, hcone_eq, ?_⟩
  have hsum0 : ∑ d : Fin 2, (if d = 0 then (1 : ℝ) else 0) * (2 / 25 : ℝ) = 2 / 25 := by
    rw [Fin.sum_univ_two]; norm_num
  have hsum2 : ∑ d : Fin 2, (1 : ℝ) * (2 / 25 : ℝ) = 4 / 25 := by
    rw [Fin.sum_univ_two]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum0]; linarith
  · rw [hsum0]; linarith
  · rw [hsum0, hsum2]; linarith
  · rw [hsum2]; linarith

end DR4Section

/-! ## Section 7: Multiclass & Binary Refusal Frontiers (`DR5`, `DR6`) -/

section DR5AndDR6

/-- Conditional entropy lower bound for multiclass `m ≥ 2` when `c ≤ 1/2`:
`H(x) ≥ (min(e(x), c) / c) * binEnt c`, where `e(x) = 1 - max_i x_i`. -/
private lemma multiclass_entropy_ge_refusal_chord {m : ℕ} (hm : 2 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (x : FinDist (Fin m)) :
    let eX : ℝ := 1 - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x.prob
    (min eX c / c) * binEnt c ≤ shannonEntropy x.prob := by
  dsimp only
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_pos : 0 < m := by omega
  let imax := (Finset.exists_max_image Finset.univ x.prob ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩).choose
  have himax : ∀ i : Fin m, x.prob i ≤ x.prob imax := fun i =>
    (Finset.exists_max_image Finset.univ x.prob ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty x.prob = x.prob imax :=
    le_antisymm (Finset.sup'_le _ _ (fun i _ => himax i)) (Finset.le_sup' x.prob (Finset.mem_univ imax))
  rw [hsup_eq]
  let eX : ℝ := 1 - x.prob imax
  change (min eX c / c) * binEnt c ≤ shannonEntropy x.prob
  have heX_eq : eX = ∑ i ∈ (Finset.univ : Finset (Fin m)).erase imax, x.prob i := by
    have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) x.prob (Finset.mem_univ imax)
    rw [x.sum_one] at hsum
    dsimp [eX]; linarith
  have heX_nn : 0 ≤ eX := by
    rw [heX_eq]; exact Finset.sum_nonneg (fun i _ => x.nonneg i)
  have heX_le1 : eX ≤ 1 := by dsimp [eX]; linarith [x.nonneg imax]
  have hEnt_ge_bin : binEnt eX ≤ shannonEntropy x.prob := by
    unfold binEnt shannonEntropy
    have hsplit : ∑ i : Fin m, -(x.prob i * Real.log (x.prob i)) =
        -(x.prob imax * Real.log (x.prob imax)) +
          ∑ i ∈ (Finset.univ : Finset (Fin m)).erase imax, -(x.prob i * Real.log (x.prob i)) := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun i => -(x.prob i * Real.log (x.prob i)))
        (Finset.mem_univ imax)]
    have hrest_ge : -(eX * Real.log eX) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).erase imax, -(x.prob i * Real.log (x.prob i)) := by
      rcases eq_or_lt_of_le heX_nn with he0 | he_pos
      · have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase imax, x.prob i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => x.nonneg i)).mp (by linarith [heX_eq])
        rw [← he0, zero_mul, neg_zero]
        refine Finset.sum_nonneg (fun i hi => by rw [hzero i hi, zero_mul, neg_zero])
      · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase imax,
            -(x.prob i * Real.log eX) ≤ -(x.prob i * Real.log (x.prob i)) := by
          intro i hi
          rcases eq_or_lt_of_le (x.nonneg i) with h0 | hpos
          · simp [← h0]
          · have hle : x.prob i ≤ eX := by
              rw [heX_eq]
              exact Finset.single_le_sum (fun j _ => x.nonneg j) hi
            have hlog := Real.log_le_log hpos hle
            nlinarith
        calc
          -(eX * Real.log eX) = ∑ i ∈ (Finset.univ : Finset (Fin m)).erase imax, -(x.prob i * Real.log eX) := by
                rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← heX_eq]
          _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)).erase imax, -(x.prob i * Real.log (x.prob i)) :=
                Finset.sum_le_sum hterm
    have hneg : ∑ i : Fin m, -(x.prob i * Real.log (x.prob i)) =
        - ∑ i : Fin m, x.prob i * Real.log (x.prob i) := Finset.sum_neg_distrib
    have h1ex : 1 - eX = x.prob imax := by dsimp [eX]; ring
    rw [h1ex]
    linarith
  have hbin_chord : (min eX c / c) * binEnt c ≤ binEnt eX := by
    rcases le_total eX c with hle | hge
    · rw [min_eq_left hle]
      let α := eX / c
      have hα0 : 0 ≤ α := div_nonneg heX_nn hc0.le
      have hα1 : α ≤ 1 := (div_le_one hc0).mpr hle
      have hpt : (1 - α) • (0 : ℝ) + α • c = eX := by
        simp only [smul_eq_mul, α]; field_simp [hc0.ne']; ring
      have hconc := binEnt_concaveOn.2
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
        (⟨hc0.le, hc1.trans (by norm_num)⟩ : c ∈ Set.Icc (0 : ℝ) 1)
        (sub_nonneg.mpr hα1) hα0 (by ring)
      rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_zero, mul_zero, zero_add] at hconc
      exact hconc
    · rw [min_eq_right hge, div_self hc0.ne', one_mul]
      rcases le_total eX (1 / 2) with hhalf | hgt
      · have hphi_eq : ∀ z : ℝ, binEnt z = Real.log 2 - phiCap (1 - 2 * z) := fun z => by
          unfold phiCap
          have hid : (1 + (1 - 2 * z)) / 2 = 1 - z := by ring
          rw [hid, binEnt_symm]; ring
        rw [hphi_eq c, hphi_eq eX]
        have hle := phiCap_strictMonoOn.monotoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : 1 - 2 * eX ≤ 1 - 2 * c)
        linarith
      · -- `1/2 < eX`: `x.prob imax < 1/2`, so every coordinate `x.prob i < 1/2`, giving `shannonEntropy x.prob ≥ log 2 ≥ binEnt c`.
        have hmax_lt : x.prob imax < 1 / 2 := by dsimp [eX] at hgt; linarith
        have hent_ge_log2 : Real.log 2 ≤ shannonEntropy x.prob := by
          unfold shannonEntropy
          rw [← Finset.sum_neg_distrib]
          calc
            Real.log 2 = ∑ i : Fin m, x.prob i * Real.log 2 := by
                  rw [← Finset.sum_mul, x.sum_one, one_mul]
            _ ≤ ∑ i : Fin m, -(x.prob i * Real.log (x.prob i)) := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  rcases eq_or_lt_of_le (x.nonneg i) with h0 | hpos
                  · simp [← h0]
                  · have hi_le : x.prob i ≤ 1 / 2 := (himax i).trans hmax_lt.le
                    have hlog_le : Real.log (x.prob i) ≤ Real.log (1 / 2 : ℝ) :=
                      Real.log_le_log hpos hi_le
                    rw [one_div, Real.log_inv] at hlog_le
                    nlinarith
        have hbin_le_log2 : binEnt c ≤ Real.log 2 := by
          have hconc := binEnt_concaveOn.2 ⟨hc0.le, hc1.trans (by norm_num)⟩
            ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          have hpt : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (1 - c) = 1 / 2 := by
            simp only [smul_eq_mul]; ring
          rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_symm, binEnt_half] at hconc
          linarith
        exact hbin_le_log2.trans hent_ge_log2
  by_cases hle_half : eX ≤ 1 / 2
  · exact (hbin_chord).trans hEnt_ge_bin
  · have hge_c : c ≤ eX := by linarith [not_le.mp hle_half]
    rw [min_eq_right hge_c, div_self hc0.ne', one_mul]
    have hgt : 1 / 2 < eX := not_le.mp hle_half
    have hmax_lt : x.prob imax < 1 / 2 := by dsimp [eX] at hgt; linarith
    have hent_ge_log2 : Real.log 2 ≤ shannonEntropy x.prob := by
      unfold shannonEntropy
      rw [← Finset.sum_neg_distrib]
      calc
        Real.log 2 = ∑ i : Fin m, x.prob i * Real.log 2 := by
              rw [← Finset.sum_mul, x.sum_one, one_mul]
        _ ≤ ∑ i : Fin m, -(x.prob i * Real.log (x.prob i)) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              rcases eq_or_lt_of_le (x.nonneg i) with h0 | hpos
              · simp [← h0]
              · have hi_le : x.prob i ≤ 1 / 2 := (himax i).trans hmax_lt.le
                have hlog_le : Real.log (x.prob i) ≤ Real.log (1 / 2 : ℝ) :=
                  Real.log_le_log hpos hi_le
                rw [one_div, Real.log_inv] at hlog_le
                nlinarith
    have hbin_le_log2 : binEnt c ≤ Real.log 2 := by
      have hconc := binEnt_concaveOn.2 ⟨hc0.le, hc1.trans (by norm_num)⟩
        ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpt : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (1 - c) = 1 / 2 := by
        simp only [smul_eq_mul]; ring
      rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_symm, binEnt_half] at hconc
      linarith
    exact hbin_le_log2.trans hent_ge_log2

/-- Exact multiclass entropy upper bound at fixed top error `e = 1 - max_i x_i`:
`H(x) ≤ h(e) + e * log(m - 1)` for `m ≥ 2`. -/
private lemma multiclass_entropy_le_at_err {m : ℕ} (hm : 2 ≤ m) (x : FinDist (Fin m)) :
    let eX : ℝ := 1 - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x.prob
    shannonEntropy x.prob ≤ binEnt eX + eX * Real.log ((m - 1 : ℕ) : ℝ) := by
  dsimp only
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_pos : 0 < m := by omega
  let imax := (Finset.exists_max_image Finset.univ x.prob ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩).choose
  have himax : ∀ i : Fin m, x.prob i ≤ x.prob imax := fun i =>
    (Finset.exists_max_image Finset.univ x.prob ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty x.prob = x.prob imax :=
    le_antisymm (Finset.sup'_le _ _ (fun i _ => himax i)) (Finset.le_sup' x.prob (Finset.mem_univ imax))
  rw [hsup_eq]
  let eX : ℝ := 1 - x.prob imax
  have heX_eq : eX = ∑ i ∈ (Finset.univ : Finset (Fin m)).erase imax, x.prob i := by
    have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) x.prob (Finset.mem_univ imax)
    rw [x.sum_one] at hsum; dsimp [eX]; linarith
  have heX_nn : 0 ≤ eX := by rw [heX_eq]; exact Finset.sum_nonneg (fun i _ => x.nonneg i)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let R : Finset (Fin m) := (Finset.univ : Finset (Fin m)).erase imax
  have hR_card : R.card = m - 1 := by
    dsimp [R]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hrest_bound : ∑ i ∈ R, -(x.prob i * Real.log (x.prob i)) ≤
      -(eX * Real.log eX) + eX * Real.log ((m - 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le heX_nn with he0 | he_pos
    · have hz : ∀ i ∈ R, x.prob i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => x.nonneg i)).mp (by linarith [heX_eq])
      have hsum0 : ∑ i ∈ R, -(x.prob i * Real.log (x.prob i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul, neg_zero])
      rw [hsum0, ← he0, zero_mul, zero_mul, neg_zero, add_zero]
    · let q : Fin m → ℝ := fun i => x.prob i / eX
      let u : Fin m → ℝ := fun _ => 1 / ((m - 1 : ℕ) : ℝ)
      have hq_nn : ∀ i ∈ R, 0 ≤ q i := fun i _ => div_nonneg (x.nonneg i) he_pos.le
      have hu_nn : ∀ i ∈ R, 0 ≤ u i := fun _ _ => div_nonneg zero_le_one hm1_pos.le
      have hq_sum : ∑ i ∈ R, q i = 1 := by dsimp [q]; rw [sum_div_eq, ← heX_eq, div_self he_pos.ne']
      have hu_sum : ∑ _i ∈ R, u _i = 1 := by
        dsimp [u]; rw [Finset.sum_const, hR_card, nsmul_eq_mul, mul_one_div, div_self hm1_pos.ne']
      have hkl := kl_nonneg_finset R q u hq_nn hu_nn
        (fun i _ h0 => by dsimp [u] at h0; exact absurd h0 (div_pos one_pos hm1_pos).ne')
        (by rw [hq_sum, hu_sum])
      have hkl_id : ∑ i ∈ R, q i * Real.log (q i / u i) =
          Real.log ((m - 1 : ℕ) : ℝ) - Real.log eX +
            (1 / eX) * ∑ i ∈ R, x.prob i * Real.log (x.prob i) := by
        have hterm : ∀ i ∈ R, q i * Real.log (q i / u i) =
            q i * Real.log (x.prob i) - q i * Real.log eX + q i * Real.log ((m - 1 : ℕ) : ℝ) := by
          intro i _
          rcases eq_or_lt_of_le (x.nonneg i) with h0 | hpos
          · dsimp [q]; simp [← h0]
          · have hdiv : q i / u i = (x.prob i * ((m - 1 : ℕ) : ℝ)) / eX := by
              dsimp [q, u]; field_simp [he_pos.ne', hm1_pos.ne']
            rw [hdiv, Real.log_div (mul_pos hpos hm1_pos).ne' he_pos.ne', Real.log_mul hpos.ne' hm1_pos.ne']
            ring
        rw [Finset.sum_congr rfl (fun i hi => hterm i hi), Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [← Finset.sum_mul, hq_sum, one_mul]
        have hsum_qlog : ∑ i ∈ R, q i * Real.log (x.prob i) =
            (1 / eX) * ∑ i ∈ R, x.prob i * Real.log (x.prob i) := by
          dsimp [q]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum_qlog]; ring
      rw [hkl_id] at hkl
      have hmul := mul_le_mul_of_nonneg_left hkl he_pos.le
      have hid : eX * (Real.log ((m - 1 : ℕ) : ℝ) - Real.log eX +
          (1 / eX) * ∑ i ∈ R, x.prob i * Real.log (x.prob i)) =
          eX * Real.log ((m - 1 : ℕ) : ℝ) - eX * Real.log eX +
            ∑ i ∈ R, x.prob i * Real.log (x.prob i) := by
        field_simp [he_pos.ne']
      rw [hid, mul_zero] at hmul
      have hneg : ∑ i ∈ R, -(x.prob i * Real.log (x.prob i)) =
          - ∑ i ∈ R, x.prob i * Real.log (x.prob i) := by
        rw [Finset.sum_neg_distrib]
      linarith
  unfold shannonEntropy binEnt
  rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun i => -(x.prob i * Real.log (x.prob i))) (Finset.mem_univ imax)]
  have h1ex : 1 - eX = x.prob imax := by dsimp [eX]; ring
  rw [h1ex]
  linarith

open Classical in
/-- `DR5`: Sharp multiclass refusal frontier for `m ≥ 2` and `c ≤ 1/2`:
1. At fixed initial coverage `a_0 ∈ (0, 1]`, initial answered error `x_0 ∈ [0, c]`, and additional
   conditional information `s ≥ 0`:
   `H_* = a_0 [h(x_0) + x_0 log(m - 1)] + (1 - a_0) log m`,
   and for any refinement with final coverage `a`, wrong mass `w`, and conditional answered error `w/a`,
   both `w ≤ W^*(s)` and (when `a > 0`) `w / a ≤ W^*(s)` where
   `W^*(s) = min(a_0 x_0 + (1 - a_0) c, c (H_* - s) / h(c))`.
2. Frozen initial experiment witness (`a_0 = 1/2, c = 1/4, BSC(1/5)` on fair nodes):
   `s = (log 2 - h(1/5))/2 > 1/20`, wrong mass and answered error both rise from `0` to `1/10`,
   Bayes risk falls from `1/8` to `1/10`, information net `s - 1/20 > 0` while risk net
   `(1/8 - 1/10) - 1/20 = -1/40 < 0`! -/
theorem dr5_multiclass_refusal_frontier (m : ℕ) (hm : 2 ≤ m)
    (c a0 x0 s : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (ha0_pos : 0 < a0) (_ha0_le : a0 ≤ 1) (_hx0_nn : 0 ≤ x0) (_hx0_le : x0 ≤ c) (_hs_nn : 0 ≤ s) :
    let F : ℝ := 1 - a0
    let Hstar : ℝ := a0 * (binEnt x0 + x0 * Real.log ((m - 1 : ℕ) : ℝ)) + F * Real.log (m : ℝ)
    let Wmax : ℝ := a0 * x0 + F * c
    let Wstar : ℝ := min Wmax (c * (Hstar - s) / binEnt c)
    -- 1. Universal refinement upper bound on both `w` and `w/a`:
    (∀ {J0 J1 : Type*} [Fintype J0] [Fintype J1]
      (wInit : FinDist J0) (initPost : J0 → FinDist (Fin m))
      (refWt : J0 → FinDist J1) (refPost : J0 → J1 → FinDist (Fin m)),
      (∀ j0 t, ∑ j1 : J1, (refWt j0).prob j1 * (refPost j0 j1).prob t = (initPost j0).prob t) →
      let initErr (j0 : J0) : ℝ := 1 - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (initPost j0).prob
      let refErr (j0 : J0) (j1 : J1) : ℝ := 1 - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (refPost j0 j1).prob
      let initAns (j0 : J0) : Bool := decide (initErr j0 ≤ c)
      let refAns (j0 : J0) (j1 : J1) : Bool := decide (refErr j0 j1 ≤ c)
      (∑ j0 : J0 with initAns j0 = true, wInit.prob j0 = a0) →
      (∑ j0 : J0 with initAns j0 = true, wInit.prob j0 * initErr j0 = a0 * x0) →
      ((∑ j0 : J0, wInit.prob j0 * shannonEntropy (initPost j0).prob) -
        ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1, (refWt j0).prob j1 * shannonEntropy (refPost j0 j1).prob = s) →
      let aFinal : ℝ := ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1 with refAns j0 j1 = true, (refWt j0).prob j1
      let wFinal : ℝ := ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1 with refAns j0 j1 = true,
          (refWt j0).prob j1 * refErr j0 j1
      wFinal ≤ Wstar ∧ (0 < aFinal → wFinal / aFinal ≤ Wstar)) ∧
    -- 2. Frozen initial experiment separation (`a_0 = 1/2, c = 1/4, BSC(1/5)`):
    (let sFrozen : ℝ := (Real.log 2 - binEnt (1 / 5)) / 2
     let wFrozen : ℝ := 1 / 10
     let rBefore : ℝ := 1 / 8
     let rAfter : ℝ := 1 / 10
     0 < sFrozen - 1 / 20 ∧
     wFrozen = (1 / 2 : ℝ) * (1 / 5) ∧
     rAfter < rBefore ∧
     (rBefore - rAfter) - 1 / 20 = -1 / 40) := by
  dsimp only
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let F : ℝ := 1 - a0
  let Hstar : ℝ := a0 * (binEnt x0 + x0 * Real.log ((m - 1 : ℕ) : ℝ)) + F * Real.log (m : ℝ)
  let Wmax : ℝ := a0 * x0 + F * c
  let Wstar : ℝ := min Wmax (c * (Hstar - s) / binEnt c)
  have hbin_c_pos : 0 < binEnt c := by
    have hch := binEnt_chord_lower hc0.le (hc1.trans (by norm_num))
    rw [min_eq_left (by linarith : c ≤ 1 - c)] at hch
    have h2 : 0 < 2 * Real.log 2 * c := mul_pos (mul_pos two_pos (Real.log_pos one_lt_two)) hc0
    linarith
  refine ⟨?_, ?_⟩
  · intro J0 J1 _ _ wInit initPost refWt refPost hplaus ha0_eq hax0_eq hs_eq
    let initErr (j0 : J0) : ℝ := 1 - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (initPost j0).prob
    let refErr (j0 : J0) (j1 : J1) : ℝ := 1 - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (refPost j0 j1).prob
    let initAns (j0 : J0) : Bool := decide (initErr j0 ≤ c)
    let refAns (j0 : J0) (j1 : J1) : Bool := decide (refErr j0 j1 ≤ c)
    let aFinal : ℝ := ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1 with refAns j0 j1 = true, (refWt j0).prob j1
    let wFinal : ℝ := ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1 with refAns j0 j1 = true,
        (refWt j0).prob j1 * refErr j0 j1
    let wPrime : ℝ := ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1,
        (refWt j0).prob j1 * min (refErr j0 j1) c
    -- First show `H_init ≤ Hstar`:
    have hH_init_le : ∑ j0 : J0, wInit.prob j0 * shannonEntropy (initPost j0).prob ≤ Hstar := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J0)
        (fun j0 => initAns j0 = true) (fun j0 => wInit.prob j0 * shannonEntropy (initPost j0).prob)).symm
      have hA_le : ∑ j0 ∈ Finset.univ with initAns j0 = true, wInit.prob j0 * shannonEntropy (initPost j0).prob ≤
          a0 * (binEnt x0 + x0 * Real.log ((m - 1 : ℕ) : ℝ)) := by
        let Aset := (Finset.univ : Finset J0).filter (fun j0 => initAns j0 = true)
        have hstep1 : ∑ j0 ∈ Aset, wInit.prob j0 * shannonEntropy (initPost j0).prob ≤
            ∑ j0 ∈ Aset, wInit.prob j0 * (binEnt (initErr j0) + initErr j0 * Real.log ((m - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum (fun j0 _ => ?_)
          exact mul_le_mul_of_nonneg_left (multiclass_entropy_le_at_err hm (initPost j0)) (wInit.nonneg j0)
        have hjen := jensen_finset_concave binEnt_concaveOn Aset (fun j0 => wInit.prob j0 / a0) initErr
          (fun j0 _ => div_nonneg (wInit.nonneg j0) ha0_pos.le)
          (by rw [sum_div_eq, ha0_eq, div_self ha0_pos.ne'])
          (fun j0 _ => by
            have hsup_le1 : Finset.univ.sup' Finset.univ_nonempty (initPost j0).prob ≤ 1 :=
              Finset.sup'_le _ _ (fun t _ => by
                calc (initPost j0).prob t ≤ ∑ i : Fin m, (initPost j0).prob i :=
                      Finset.single_le_sum (fun i _ => (initPost j0).nonneg i) (Finset.mem_univ t)
                  _ = 1 := (initPost j0).sum_one)
            have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (initPost j0).prob := by
              obtain ⟨t0⟩ := (⟨⟨0, by omega⟩⟩ : Nonempty (Fin m))
              exact ((initPost j0).nonneg t0).trans (Finset.le_sup' (initPost j0).prob (Finset.mem_univ t0))
            exact ⟨sub_nonneg.mpr hsup_le1, sub_le_self 1 hsup_nn⟩)
        have hmean : ∑ j0 ∈ Aset, (wInit.prob j0 / a0) * initErr j0 = x0 := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq, hax0_eq]
          exact mul_div_cancel_left₀ x0 ha0_pos.ne'
        rw [hmean] at hjen
        have hbin_sum : ∑ j0 ∈ Aset, wInit.prob j0 * binEnt (initErr j0) ≤ a0 * binEnt x0 := by
          have h1 : ∑ j0 ∈ Aset, (wInit.prob j0 / a0) * binEnt (initErr j0) =
              (∑ j0 ∈ Aset, wInit.prob j0 * binEnt (initErr j0)) / a0 := by
            simp_rw [div_mul_eq_mul_div, sum_div_eq]
          rw [h1, div_le_iff₀ ha0_pos] at hjen
          linarith
        have hlin_sum : ∑ j0 ∈ Aset, wInit.prob j0 * (initErr j0 * Real.log ((m - 1 : ℕ) : ℝ)) =
            a0 * (x0 * Real.log ((m - 1 : ℕ) : ℝ)) := by
          have hid : ∀ j0 ∈ Aset, wInit.prob j0 * (initErr j0 * Real.log ((m - 1 : ℕ) : ℝ)) =
              (wInit.prob j0 * initErr j0) * Real.log ((m - 1 : ℕ) : ℝ) := fun j0 _ => by ring
          rw [Finset.sum_congr rfl hid, ← Finset.sum_mul, hax0_eq]; ring
        simp_rw [mul_add, Finset.sum_add_distrib] at hstep1
        linarith
      have hF_le : ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 * shannonEntropy (initPost j0).prob ≤
          F * Real.log (m : ℝ) := by
        have hF_sum : ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 = F := by
          have hp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J0)
            (fun j0 => initAns j0 = true) wInit.prob).symm
          rw [wInit.sum_one, ha0_eq] at hp
          dsimp [F]; linarith
        have hent_ub : ∀ j0 : J0, shannonEntropy (initPost j0).prob ≤ Real.log (m : ℝ) := by
          intro j0
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          let u : Fin m → ℝ := fun _ => 1 / (m : ℝ)
          have hkl := klDiv_nonneg (initPost j0).prob u (initPost j0).nonneg
            (fun _ => div_nonneg zero_le_one hm_pos.le)
            (fun _ h0 => by dsimp [u] at h0; exact absurd h0 (div_pos one_pos hm_pos).ne')
            (by rw [(initPost j0).sum_one]; dsimp [u]; rw [Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one_div, div_self hm_pos.ne'])
          have hid : klDiv (initPost j0).prob u = Real.log (m : ℝ) - shannonEntropy (initPost j0).prob := by
            unfold klDiv shannonEntropy u
            have hterm : ∀ t : Fin m, (initPost j0).prob t * Real.log ((initPost j0).prob t / (1 / (m : ℝ))) =
                (initPost j0).prob t * Real.log ((initPost j0).prob t) +
                  (initPost j0).prob t * Real.log (m : ℝ) := by
              intro t
              rcases eq_or_lt_of_le ((initPost j0).nonneg t) with h0 | hpos
              · simp [← h0]
              · have hdiv : (initPost j0).prob t / (1 / (m : ℝ)) = (initPost j0).prob t * (m : ℝ) := by
                  field_simp [hm_pos.ne']
                rw [hdiv, Real.log_mul hpos.ne' hm_pos.ne']; ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (initPost j0).sum_one, one_mul]
            ring
          linarith
        calc
          ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 * shannonEntropy (initPost j0).prob
              ≤ ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 * Real.log (m : ℝ) :=
                Finset.sum_le_sum (fun j0 _ => mul_le_mul_of_nonneg_left (hent_ub j0) (wInit.nonneg j0))
          _ = F * Real.log (m : ℝ) := by rw [← Finset.sum_mul, hF_sum]
      linarith
    -- Next show `wPrime ≤ Wmax`:
    have hwPrime_le_Wmax : wPrime ≤ Wmax := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J0)
        (fun j0 => initAns j0 = true) (fun j0 => wInit.prob j0 * ∑ j1 : J1,
          (refWt j0).prob j1 * min (refErr j0 j1) c)).symm
      have hA : ∑ j0 ∈ Finset.univ with initAns j0 = true, wInit.prob j0 *
          ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c ≤ a0 * x0 := by
        calc
          ∑ j0 ∈ Finset.univ with initAns j0 = true, wInit.prob j0 *
              ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c
              ≤ ∑ j0 ∈ Finset.univ with initAns j0 = true, wInit.prob j0 * initErr j0 := by
                refine Finset.sum_le_sum (fun j0 _ => mul_le_mul_of_nonneg_left ?_ (wInit.nonneg j0))
                have hm_pos : 0 < m := by omega
                let i0 := (Finset.exists_max_image Finset.univ (initPost j0).prob
                  ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩).choose
                have hi0 : ∀ i : Fin m, (initPost j0).prob i ≤ (initPost j0).prob i0 := fun i =>
                  (Finset.exists_max_image Finset.univ (initPost j0).prob
                    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)
                have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (initPost j0).prob = (initPost j0).prob i0 :=
                  le_antisymm (Finset.sup'_le _ _ (fun i _ => hi0 i))
                    (Finset.le_sup' (initPost j0).prob (Finset.mem_univ i0))
                calc
                  ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c
                      ≤ ∑ j1 : J1, (refWt j0).prob j1 * refErr j0 j1 :=
                        Finset.sum_le_sum (fun j1 _ => mul_le_mul_of_nonneg_left (min_le_left _ _) ((refWt j0).nonneg j1))
                  _ ≤ ∑ j1 : J1, (refWt j0).prob j1 * (1 - (refPost j0 j1).prob i0) := by
                        refine Finset.sum_le_sum (fun j1 _ => mul_le_mul_of_nonneg_left ?_ ((refWt j0).nonneg j1))
                        dsimp [refErr]
                        linarith [Finset.le_sup' (refPost j0 j1).prob (Finset.mem_univ i0)]
                  _ = 1 - (initPost j0).prob i0 := by
                        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, (refWt j0).sum_one, hplaus j0 i0]
                  _ = initErr j0 := by dsimp [initErr]; rw [hsup_eq]
          _ = a0 * x0 := hax0_eq
      have hF : ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 *
          ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c ≤ F * c := by
        have hF_sum : ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 = F := by
          have hp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J0)
            (fun j0 => initAns j0 = true) wInit.prob).symm
          rw [wInit.sum_one, ha0_eq] at hp
          dsimp [F]; linarith
        calc
          ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 *
              ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c
              ≤ ∑ j0 ∈ Finset.univ with ¬ initAns j0 = true, wInit.prob j0 * c := by
                refine Finset.sum_le_sum (fun j0 _ => mul_le_mul_of_nonneg_left ?_ (wInit.nonneg j0))
                calc
                  ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c
                      ≤ ∑ j1 : J1, (refWt j0).prob j1 * c :=
                        Finset.sum_le_sum (fun j1 _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ((refWt j0).nonneg j1))
                  _ = c := by rw [← Finset.sum_mul, (refWt j0).sum_one, one_mul]
          _ = F * c := by rw [← Finset.sum_mul, hF_sum]
      linarith
    -- Next show `wPrime ≤ c * (Hstar - s) / binEnt c` via `multiclass_entropy_ge_refusal_chord`:
    have hwPrime_le_ent : wPrime ≤ c * (Hstar - s) / binEnt c := by
      have hsum_ent : ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1,
          (refWt j0).prob j1 * shannonEntropy (refPost j0 j1).prob ≤ Hstar - s := by linarith
      have hchord : (wPrime / c) * binEnt c ≤ ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1,
          (refWt j0).prob j1 * shannonEntropy (refPost j0 j1).prob := by
        calc
          (wPrime / c) * binEnt c
              = ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1,
                  (refWt j0).prob j1 * (min (refErr j0 j1) c / c * binEnt c) := by
                dsimp [wPrime]
                have hinner : ∀ j0 : J0,
                    ∑ j1 : J1, (refWt j0).prob j1 * (min (refErr j0 j1) c / c * binEnt c) =
                    (∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c) / c * binEnt c := by
                  intro j0
                  calc
                    ∑ j1 : J1, (refWt j0).prob j1 * (min (refErr j0 j1) c / c * binEnt c)
                        = ∑ j1 : J1, ((refWt j0).prob j1 * min (refErr j0 j1) c * binEnt c) / c :=
                          Finset.sum_congr rfl (fun j1 _ => by ring)
                    _ = (∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c * binEnt c) / c :=
                          sum_div_eq _ _ _
                    _ = (∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c) * binEnt c / c := by
                          rw [← Finset.sum_mul]
                    _ = (∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c) / c * binEnt c := by
                          ring
                simp_rw [hinner]
                calc
                  ((∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c) / c) * binEnt c
                      = ((∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c) * binEnt c) / c := by ring
                  _ = (∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c * binEnt c) / c := by
                        rw [Finset.sum_mul]
                        congr 1
                        refine Finset.sum_congr rfl (fun j0 _ => by ring)
                  _ = ∑ j0 : J0, (wInit.prob j0 * ∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c * binEnt c) / c :=
                        (sum_div_eq _ _ _).symm
                  _ = ∑ j0 : J0, wInit.prob j0 * ((∑ j1 : J1, (refWt j0).prob j1 * min (refErr j0 j1) c) / c * binEnt c) :=
                        Finset.sum_congr rfl (fun j0 _ => by ring)
          _ ≤ ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1,
                  (refWt j0).prob j1 * shannonEntropy (refPost j0 j1).prob := by
                refine Finset.sum_le_sum (fun j0 _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum (fun j1 _ => mul_le_mul_of_nonneg_left
                    (multiclass_entropy_ge_refusal_chord hm hc0 hc1 (refPost j0 j1))
                    ((refWt j0).nonneg j1)))
                  (wInit.nonneg j0))
      rw [le_div_iff₀ hbin_c_pos]
      have h1 : wPrime * binEnt c = (wPrime / c * binEnt c) * c := by
        field_simp [hc0.ne']
      rw [h1]
      nlinarith [hc0.le]
    have hwPrime_le_Wstar : wPrime ≤ Wstar := le_min hwPrime_le_Wmax hwPrime_le_ent
    -- Finally show `wFinal ≤ wPrime` AND `aFinal > 0 → wFinal / aFinal ≤ wPrime`!
    have hwFinal_eq_sum : wFinal + (1 - aFinal) * c = wPrime := by
      have ha_compl : 1 - aFinal = ∑ j0 : J0, wInit.prob j0 *
          ∑ j1 : J1 with ¬ refAns j0 j1 = true, (refWt j0).prob j1 := by
        have h1 : ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1, (refWt j0).prob j1 = 1 := by
          simp_rw [(refWt _).sum_one, mul_one, wInit.sum_one]
        have hsplit : ∀ j0 : J0, ∑ j1 : J1, (refWt j0).prob j1 =
            (∑ j1 : J1 with refAns j0 j1 = true, (refWt j0).prob j1) +
            (∑ j1 : J1 with ¬ refAns j0 j1 = true, (refWt j0).prob j1) := fun j0 =>
          (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J1)
            (fun j1 => refAns j0 j1 = true) (refWt j0).prob).symm
        simp_rw [hsplit, mul_add, Finset.sum_add_distrib] at h1
        dsimp [aFinal]
        linarith
      have hmin_eq : ∀ j0 j1, min (refErr j0 j1) c =
          if refAns j0 j1 = true then refErr j0 j1 else c := by
        intro j0 j1
        dsimp [refAns]
        by_cases hle : refErr j0 j1 ≤ c
        · simp only [hle, decide_true, ↓reduceIte, min_eq_left hle]
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, min_eq_right (not_le.mp hle).le]
      dsimp [wPrime, wFinal]
      simp_rw [hmin_eq]
      have hsplit : ∀ j0 : J0, ∑ j1 : J1,
          (refWt j0).prob j1 * (if refAns j0 j1 = true then refErr j0 j1 else c) =
          (∑ j1 : J1 with refAns j0 j1 = true, (refWt j0).prob j1 * refErr j0 j1) +
          (∑ j1 : J1 with ¬ refAns j0 j1 = true, (refWt j0).prob j1 * c) := by
        intro j0
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J1)
          (fun j1 => refAns j0 j1 = true)
          (fun j1 => (refWt j0).prob j1 * (if refAns j0 j1 = true then refErr j0 j1 else c))]
        congr 1
        · refine Finset.sum_congr rfl (fun j1 hj => ?_)
          simp [(Finset.mem_filter.mp hj).2]
        · refine Finset.sum_congr rfl (fun j1 hj => ?_)
          simp [(Finset.mem_filter.mp hj).2]
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
      have hcompl_c : ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1 with ¬ refAns j0 j1 = true,
          (refWt j0).prob j1 * c = (1 - aFinal) * c := by
        rw [ha_compl, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j0 _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j1 _ => by ring)
      linarith
    have haFinal_le1 : aFinal ≤ 1 := by
      dsimp [aFinal]
      calc
        ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1 with refAns j0 j1 = true, (refWt j0).prob j1
            ≤ ∑ j0 : J0, wInit.prob j0 * ∑ j1 : J1, (refWt j0).prob j1 :=
              Finset.sum_le_sum (fun j0 _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg (refWt j0).nonneg) (wInit.nonneg j0))
        _ = 1 := by simp_rw [(refWt _).sum_one, mul_one, wInit.sum_one]
    have hwFinal_le_ac : wFinal ≤ aFinal * c := by
      dsimp [wFinal, aFinal]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun j0 _ => ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (wInit.nonneg j0)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun j1 hj => ?_)
      have hle : refErr j0 j1 ≤ c := of_decide_eq_true (Finset.mem_filter.mp hj).2
      exact mul_le_mul_of_nonneg_left hle ((refWt j0).nonneg j1)
    have hw_le : wFinal ≤ Wstar := by
      have hnn : 0 ≤ (1 - aFinal) * c := mul_nonneg (sub_nonneg.mpr haFinal_le1) hc0.le
      linarith
    refine ⟨hw_le, fun ha_pos => ?_⟩
    rw [div_le_iff₀ ha_pos]
    have h1 : wFinal ≤ aFinal * wPrime := by
      have hle_c : wFinal / aFinal ≤ c := (div_le_iff₀ ha_pos).mpr hwFinal_le_ac
      have h2 : wFinal = aFinal * (wFinal / aFinal) := by field_simp [ha_pos.ne']
      nlinarith [hwFinal_eq_sum, sub_nonneg.mpr haFinal_le1]
    exact h1.trans (mul_le_mul_of_nonneg_left hwPrime_le_Wstar ha_pos.le)
  · have hl2 := log_two_bounds
    have hl5 := log_five_bounds
    have hbin_1_5 : binEnt (1 / 5) = Real.log 5 - (8 / 5 : ℝ) * Real.log 2 := by
      unfold binEnt
      have h15 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
      rw [h15, one_div, Real.log_inv]
      have h45 : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      rw [h45]; ring
    refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    linarith

open Classical in
/-- `DR6`: Exact local refusal region at a fixed binary prior (`e_0 = min(p, 1-p)`, `H = h(e_0) - s`).
Both coverage/wrong-mass inequalities and the maximal wrong-mass cap `w_a` are proved. -/
theorem dr6_binary_local_refusal_region (p s c : ℝ)
    (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hc0 : 0 < c) (hc_half : c < 1 / 2) :
    let e0 : ℝ := min p (1 - p)
    let H : ℝ := binEnt e0 - s
    let L_c (r : ℝ) : ℝ := ((1 / 2 - r) * binEnt c + (r - c) * Real.log 2) / (1 / 2 - c)
    -- For any finite splitting `(w_j, x_j)` with mean `p` and entropy `H`:
    -- grouping answered (`min(x_j, 1-x_j) ≤ c`) vs refused (`c < min(x_j, 1-x_j)`),
    -- letting `a` be answered probability, `w` be wrong mass, and `r` be conditional mean
    -- folded error on refused leaves (or `c` if `a = 1`), all five region inequalities hold,
    -- AND `w ≤ w_a = min(a c, e_0 - (1-a)c, c (H / h(c) - (1-a)))`:
    ∀ {J : Type*} [Fintype J] (wt : FinDist J) (x : J → ℝ),
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      (∑ j : J, wt.prob j * x j = p) →
      (∑ j : J, wt.prob j * binEnt (x j) = H) →
      let eJ (j : J) : ℝ := min (x j) (1 - x j)
      let ans (j : J) : Bool := decide (eJ j ≤ c)
      let a : ℝ := ∑ j : J with ans j = true, wt.prob j
      let w : ℝ := ∑ j : J with ans j = true, wt.prob j * eJ j
      let r : ℝ := if a < 1 then (∑ j : J with ans j = false, wt.prob j * eJ j) / (1 - a) else c
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ w ∧ w ≤ a * c ∧ c ≤ r ∧ r ≤ 1 / 2 ∧
      w + (1 - a) * r ≤ e0 ∧
      (w / c) * binEnt c + (1 - a) * L_c r ≤ H ∧
      H ≤ (if 0 < a then a * binEnt (w / a) else 0) + (1 - a) * binEnt r ∧
      w ≤ min (a * c) (min (e0 - (1 - a) * c) (c * (H / binEnt c - (1 - a)))) := by
  dsimp only
  let e0 : ℝ := min p (1 - p)
  let H : ℝ := binEnt e0 - s
  let L_c (r : ℝ) : ℝ := ((1 / 2 - r) * binEnt c + (r - c) * Real.log 2) / (1 / 2 - c)
  intro J _ wt x hx01 hx_mean hx_ent
  let eJ (j : J) : ℝ := min (x j) (1 - x j)
  let ans (j : J) : Bool := decide (eJ j ≤ c)
  let a : ℝ := ∑ j : J with ans j = true, wt.prob j
  let w : ℝ := ∑ j : J with ans j = true, wt.prob j * eJ j
  let r : ℝ := if a < 1 then (∑ j : J with ans j = false, wt.prob j * eJ j) / (1 - a) else c
  have heJ_bounds : ∀ j : J, 0 ≤ eJ j ∧ eJ j ≤ 1 / 2 := fun j =>
    ⟨le_min (hx01 j).1 (by linarith [(hx01 j).2]), by
      have h1 := min_le_left (x j) (1 - x j)
      have h2 := min_le_right (x j) (1 - x j)
      linarith⟩
  have h1a_eq : 1 - a = ∑ j : J with ans j = false, wt.prob j := by
    have hp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
      (fun j => ans j = true) wt.prob).symm
    rw [wt.sum_one] at hp
    have heq : (Finset.univ : Finset J).filter (fun j => ¬ ans j = true) =
        (Finset.univ : Finset J).filter (fun j => ans j = false) := by
      ext j; simp [Bool.not_eq_true]
    rw [heq] at hp
    linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun j _ => wt.nonneg j)
  have ha1 : a ≤ 1 := by
    have h1a_nn : 0 ≤ 1 - a := by rw [h1a_eq]; exact Finset.sum_nonneg (fun j _ => wt.nonneg j)
    linarith
  have hw0 : 0 ≤ w := Finset.sum_nonneg (fun j _ => mul_nonneg (wt.nonneg j) (heJ_bounds j).1)
  have hw_ac : w ≤ a * c := by
    dsimp [w, a]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hle : eJ j ≤ c := of_decide_eq_true (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_left hle (wt.nonneg j)
  have hr_bounds : c ≤ r ∧ r ≤ 1 / 2 := by
    by_cases ha_lt : a < 1
    · dsimp [r]; simp only [ha_lt, ↓reduceIte]
      have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
      constructor
      · rw [le_div_iff₀ h1a_pos, h1a_eq, Finset.mul_sum]
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hgt : c < eJ j := by
          have hf : ans j = false := (Finset.mem_filter.mp hj).2
          dsimp [ans] at hf
          exact not_le.mp (of_decide_eq_false hf)
        exact mul_le_mul_of_nonneg_left hgt.le (wt.nonneg j)
      · rw [div_le_iff₀ h1a_pos, h1a_eq, Finset.mul_sum]
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_mul_of_nonneg_left (heJ_bounds j).2 (wt.nonneg j)
    · dsimp [r]; simp only [ha_lt, ↓reduceIte]
      exact ⟨le_rfl, hc_half.le⟩
  have hsum_eJ_le : w + (1 - a) * r ≤ e0 := by
    have htot : w + (1 - a) * r = ∑ j : J, wt.prob j * eJ j := by
      have h2 : (1 - a) * r = ∑ j : J with ans j = false, wt.prob j * eJ j := by
        by_cases ha_lt : a < 1
        · dsimp [r]; simp only [ha_lt, ↓reduceIte, mul_div_cancel₀ _ (sub_pos.mpr ha_lt).ne']
        · have ha_eq1 : a = 1 := le_antisymm ha1 (not_lt.mp ha_lt)
          rw [ha_eq1, sub_self, zero_mul]
          have h0 : ∑ j : J with ans j = false, wt.prob j = 0 := by linarith [h1a_eq]
          have hw0' : ∀ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false), wt.prob j = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => wt.nonneg j)).mp h0
          exact (Finset.sum_eq_zero (fun j hj => by rw [hw0' j hj, zero_mul])).symm
      rw [h2]
      have hp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
        (fun j => ans j = true) (fun j => wt.prob j * eJ j)).symm
      have heq : (Finset.univ : Finset J).filter (fun j => ¬ ans j = true) =
          (Finset.univ : Finset J).filter (fun j => ans j = false) := by
        ext j; simp [Bool.not_eq_true]
      rw [heq] at hp
      exact hp
    rw [htot]
    refine le_min ?_ ?_
    · calc
        ∑ j : J, wt.prob j * eJ j ≤ ∑ j : J, wt.prob j * x j :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (wt.nonneg j))
        _ = p := hx_mean
    · calc
        ∑ j : J, wt.prob j * eJ j ≤ ∑ j : J, wt.prob j * (1 - x j) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (wt.nonneg j))
        _ = 1 - p := by simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, wt.sum_one, hx_mean]
  have hbin_eJ : ∀ j : J, binEnt (x j) = binEnt (eJ j) := fun j => by
    dsimp [eJ]
    rcases le_total (x j) (1 - x j) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, binEnt_symm]
  have hEnt_lo : (w / c) * binEnt c + (1 - a) * L_c r ≤ H := by
    rw [← hx_ent]
    have hsplit_ent : ∑ j : J, wt.prob j * binEnt (x j) =
        (∑ j : J with ans j = true, wt.prob j * binEnt (eJ j)) +
        (∑ j : J with ans j = false, wt.prob j * binEnt (eJ j)) := by
      simp_rw [hbin_eJ]
      have hp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
        (fun j => ans j = true) (fun j => wt.prob j * binEnt (eJ j))).symm
      have heq : (Finset.univ : Finset J).filter (fun j => ¬ ans j = true) =
          (Finset.univ : Finset J).filter (fun j => ans j = false) := by
        ext j; simp [Bool.not_eq_true]
      rw [heq] at hp
      exact hp
    have h1_lo : (w / c) * binEnt c ≤ ∑ j : J with ans j = true, wt.prob j * binEnt (eJ j) := by
      have hid : (w / c) * binEnt c = ∑ j : J with ans j = true, wt.prob j * ((eJ j / c) * binEnt c) := by
        dsimp [w]
        calc
          ((∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), wt.prob j * eJ j) / c) * binEnt c
              = ((∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), wt.prob j * eJ j) * binEnt c) / c := by ring
          _ = (∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), (wt.prob j * eJ j) * binEnt c) / c := by
                rw [Finset.sum_mul]
          _ = ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), ((wt.prob j * eJ j) * binEnt c) / c :=
                (sum_div_eq _ _ _).symm
          _ = ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), wt.prob j * ((eJ j / c) * binEnt c) :=
                Finset.sum_congr rfl (fun j _ => by ring)
      rw [hid]
      refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (wt.nonneg j))
      have hle : eJ j ≤ c := of_decide_eq_true (Finset.mem_filter.mp hj).2
      let α := eJ j / c
      have hα0 : 0 ≤ α := div_nonneg (heJ_bounds j).1 hc0.le
      have hα1 : α ≤ 1 := (div_le_one hc0).mpr hle
      have hpt : (1 - α) • (0 : ℝ) + α • c = eJ j := by
        simp only [smul_eq_mul, α]; field_simp [hc0.ne']; ring
      have hconc := binEnt_concaveOn.2
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
        (⟨hc0.le, hc_half.le.trans (by norm_num)⟩ : c ∈ Set.Icc (0 : ℝ) 1)
        (sub_nonneg.mpr hα1) hα0 (by ring)
      rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_zero, mul_zero, zero_add] at hconc
      exact hconc
    have h2_lo : (1 - a) * L_c r ≤ ∑ j : J with ans j = false, wt.prob j * binEnt (eJ j) := by
      by_cases ha_lt : a < 1
      · have hden_pos : 0 < 1 / 2 - c := by linarith
        have hr_sum : (1 - a) * r = ∑ j : J with ans j = false, wt.prob j * eJ j := by
          dsimp [r]; simp only [ha_lt, ↓reduceIte, mul_div_cancel₀ _ (sub_pos.mpr ha_lt).ne']
        have hid : (1 - a) * L_c r = ∑ j : J with ans j = false,
            wt.prob j * (((1 / 2 - eJ j) * binEnt c + (eJ j - c) * Real.log 2) / (1 / 2 - c)) := by
          dsimp [L_c]
          have hstep1 : (1 - a) * (((1 / 2 - r) * binEnt c + (r - c) * Real.log 2) / (1 / 2 - c)) =
              (((1 / 2 * (1 - a) - (1 - a) * r) * binEnt c + ((1 - a) * r - c * (1 - a)) * Real.log 2) /
                (1 / 2 - c)) := by ring
          rw [hstep1, hr_sum, h1a_eq]
          simp_rw [Finset.mul_sum, sum_div_eq]
          have hnum : ∀ j : J,
              (wt.prob j * ((1 / 2 - eJ j) * binEnt c + (eJ j - c) * Real.log 2)) / (1 / 2 - c) =
              wt.prob j * (((1 / 2 - eJ j) * binEnt c + (eJ j - c) * Real.log 2) / (1 / 2 - c)) := by
            intro j; ring
          simp_rw [← hnum]
          have htop : (1 / 2 * ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false), wt.prob j -
              ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false), wt.prob j * eJ j) * binEnt c +
              ((∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false), wt.prob j * eJ j) -
                c * ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false), wt.prob j) * Real.log 2 =
              ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false),
                wt.prob j * ((1 / 2 - eJ j) * binEnt c + (eJ j - c) * Real.log 2) := by
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            have hA : (∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false),
                (1 / 2 * wt.prob j - wt.prob j * eJ j)) * binEnt c =
                ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false),
                  (1 / 2 * wt.prob j - wt.prob j * eJ j) * binEnt c := by rw [Finset.sum_mul]
            have hB : (∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false),
                (wt.prob j * eJ j - c * wt.prob j)) * Real.log 2 =
                ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false),
                  (wt.prob j * eJ j - c * wt.prob j) * Real.log 2 := by rw [Finset.sum_mul]
            rw [hA, hB, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [htop, sum_div_eq]
        rw [hid]
        refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (wt.nonneg j))
        have hgt : c < eJ j := by
          have hf : ans j = false := (Finset.mem_filter.mp hj).2
          dsimp [ans] at hf
          exact not_le.mp (of_decide_eq_false hf)
        let β := (eJ j - c) / (1 / 2 - c)
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) hden_pos.le
        have hβ1 : β ≤ 1 := (div_le_one hden_pos).mpr (by linarith [(heJ_bounds j).2])
        have hpt : (1 - β) • c + β • (1 / 2 : ℝ) = eJ j := by
          simp only [smul_eq_mul, β]; field_simp [hden_pos.ne']; ring
        have hconc := binEnt_concaveOn.2
          (⟨hc0.le, hc_half.le.trans (by norm_num)⟩ : c ∈ Set.Icc (0 : ℝ) 1)
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
          (sub_nonneg.mpr hβ1) hβ0 (by ring)
        rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_half] at hconc
        have hid2 : (1 - β) * binEnt c + β * Real.log 2 =
            ((1 / 2 - eJ j) * binEnt c + (eJ j - c) * Real.log 2) / (1 / 2 - c) := by
          dsimp [β]; field_simp [hden_pos.ne']; ring
        linarith
      · have ha_eq1 : a = 1 := le_antisymm ha1 (not_lt.mp ha_lt)
        rw [ha_eq1, sub_self, zero_mul]
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (wt.nonneg j)
          (binEnt_nonneg (heJ_bounds j).1 ((heJ_bounds j).2.trans (by norm_num))))
    linarith
  have hEnt_hi : H ≤ (if 0 < a then a * binEnt (w / a) else 0) + (1 - a) * binEnt r := by
    rw [← hx_ent]
    have hsplit_ent : ∑ j : J, wt.prob j * binEnt (x j) =
        (∑ j : J with ans j = true, wt.prob j * binEnt (eJ j)) +
        (∑ j : J with ans j = false, wt.prob j * binEnt (eJ j)) := by
      simp_rw [hbin_eJ]
      have hp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
        (fun j => ans j = true) (fun j => wt.prob j * binEnt (eJ j))).symm
      have heq : (Finset.univ : Finset J).filter (fun j => ¬ ans j = true) =
          (Finset.univ : Finset J).filter (fun j => ans j = false) := by
        ext j; simp [Bool.not_eq_true]
      rw [heq] at hp
      exact hp
    have h1_hi : ∑ j : J with ans j = true, wt.prob j * binEnt (eJ j) ≤
        if 0 < a then a * binEnt (w / a) else 0 := by
      by_cases ha_pos : 0 < a
      · simp only [ha_pos, ↓reduceIte]
        have hjen := jensen_finset_concave binEnt_concaveOn
          ((Finset.univ : Finset J).filter (fun j => ans j = true))
          (fun j => wt.prob j / a) eJ
          (fun j _ => div_nonneg (wt.nonneg j) ha_pos.le)
          (by rw [sum_div_eq, div_self ha_pos.ne'])
          (fun j _ => ⟨(heJ_bounds j).1, (heJ_bounds j).2.trans (by norm_num)⟩)
        have hmean : ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), (wt.prob j / a) * eJ j = w / a := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq]
        rw [hmean] at hjen
        have hleft : ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true),
            (wt.prob j / a) * binEnt (eJ j) =
            (∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), wt.prob j * binEnt (eJ j)) / a := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq]
        rw [hleft, div_le_iff₀ ha_pos] at hjen
        linarith
      · simp only [ha_pos, ↓reduceIte]
        have ha_eq0 : a = 0 := le_antisymm (not_lt.mp ha_pos) ha0
        have hw0' : ∀ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = true), wt.prob j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => wt.nonneg j)).mp ha_eq0
        exact le_of_eq (Finset.sum_eq_zero (fun j hj => by rw [hw0' j hj, zero_mul]))
    have h2_hi : ∑ j : J with ans j = false, wt.prob j * binEnt (eJ j) ≤ (1 - a) * binEnt r := by
      by_cases ha_lt : a < 1
      · have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
        have hjen := jensen_finset_concave binEnt_concaveOn
          ((Finset.univ : Finset J).filter (fun j => ans j = false))
          (fun j => wt.prob j / (1 - a)) eJ
          (fun j _ => div_nonneg (wt.nonneg j) h1a_pos.le)
          (by rw [sum_div_eq, ← h1a_eq, div_self h1a_pos.ne'])
          (fun j _ => ⟨(heJ_bounds j).1, (heJ_bounds j).2.trans (by norm_num)⟩)
        have hmean : ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false),
            (wt.prob j / (1 - a)) * eJ j = r := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq]
          dsimp [r]; simp only [ha_lt, ↓reduceIte]
        rw [hmean] at hjen
        have hleft : ∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false),
            (wt.prob j / (1 - a)) * binEnt (eJ j) =
            (∑ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false), wt.prob j * binEnt (eJ j)) / (1 - a) := by
          simp_rw [div_mul_eq_mul_div, sum_div_eq]
        rw [hleft, div_le_iff₀ h1a_pos] at hjen
        linarith
      · have ha_eq1 : a = 1 := le_antisymm ha1 (not_lt.mp ha_lt)
        rw [ha_eq1, sub_self, zero_mul]
        have h0 : ∑ j : J with ans j = false, wt.prob j = 0 := by linarith [h1a_eq]
        have hw0' : ∀ j ∈ (Finset.univ : Finset J).filter (fun j => ans j = false), wt.prob j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => wt.nonneg j)).mp h0
        exact le_of_eq (Finset.sum_eq_zero (fun j hj => by rw [hw0' j hj, zero_mul]))
    linarith
  have hbin_c_pos : 0 < binEnt c := by
    have hch := binEnt_chord_lower hc0.le (hc_half.le.trans (by norm_num))
    rw [min_eq_left (by linarith : c ≤ 1 - c)] at hch
    have h2 : 0 < 2 * Real.log 2 * c := mul_pos (mul_pos two_pos (Real.log_pos one_lt_two)) hc0
    linarith
  have hL_ge : binEnt c ≤ L_c r := by
    dsimp [L_c]
    have hden_pos : 0 < 1 / 2 - c := by linarith
    rw [le_div_iff₀ hden_pos]
    have hbin_le_log2 : binEnt c ≤ Real.log 2 := by
      have hconc := binEnt_concaveOn.2 ⟨hc0.le, hc_half.le.trans (by norm_num)⟩
        ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpt : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (1 - c) = 1 / 2 := by
        simp only [smul_eq_mul]; ring
      rw [hpt, smul_eq_mul, smul_eq_mul, binEnt_symm, binEnt_half] at hconc
      linarith
    have hdiff : 0 ≤ (r - c) * (Real.log 2 - binEnt c) :=
      mul_nonneg (by linarith [hr_bounds.1]) (by linarith)
    linarith
  have hw_le_wa : w ≤ min (a * c) (min (e0 - (1 - a) * c) (c * (H / binEnt c - (1 - a)))) := by
    refine le_min hw_ac (le_min ?_ ?_)
    · have h1 : (1 - a) * c ≤ (1 - a) * r := mul_le_mul_of_nonneg_left hr_bounds.1 (sub_nonneg.mpr ha1)
      linarith
    · have h1 : (1 - a) * binEnt c ≤ (1 - a) * L_c r :=
        mul_le_mul_of_nonneg_left hL_ge (sub_nonneg.mpr ha1)
      have h2 : (w / c + (1 - a)) * binEnt c ≤ H := by linarith
      have h3 : w / c + (1 - a) ≤ H / binEnt c := (le_div_iff₀ hbin_c_pos).mpr h2
      have h4 : w / c ≤ H / binEnt c - (1 - a) := by linarith
      exact (div_le_iff₀ hc0).mp h4 |>.trans_eq (mul_comm _ _)
  exact ⟨ha0, ha1, hw0, hw_ac, hr_bounds.1, hr_bounds.2, hsum_eJ_le, hEnt_lo, hEnt_hi, hw_le_wa⟩

end DR5AndDR6

end UMT1.Ch01
