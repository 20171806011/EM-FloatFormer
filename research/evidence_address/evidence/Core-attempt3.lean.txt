import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace EvidenceAddress

/-- Actual addresses hit by a message-selected all-miss path, at fixed content. -/
def hitAddresses {N B K : ℕ} {X : Type*} (enc : Fin N→X→Fin B)
    (path : Fin B→Fin K→Fin N) (x : X) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun a => a∈Finset.univ.image (path (enc a x)))

/-- The encoder may depend jointly on address and content. No posterior uniformity. -/
theorem joint_code_hit_count {N B K : ℕ} {X : Type*} (enc : Fin N→X→Fin B)
    (path : Fin B→Fin K→Fin N) (x : X) :
    (hitAddresses enc path x).card≤B*K := by
  classical
  let pool : Finset (Fin N) := Finset.univ.image (fun z:Fin B×Fin K => path z.1 z.2)
  have hsub : hitAddresses enc path x⊆pool := by
    intro a ha
    obtain ⟨i,hi,hpath⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨(enc a x,i),Finset.mem_univ _,hpath⟩
  calc
    _ ≤ pool.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin B×Fin K)).card := Finset.card_image_le
    _ = B*K := by simp

theorem hit_fraction_bound {N B K : ℕ} {X : Type*} (hN : 0<N)
    (enc : Fin N→X→Fin B) (path : Fin B→Fin K→Fin N) (x : X) :
    ((hitAddresses enc path x).card:ℝ)/N≤min 1 ((B:ℝ)*K/N) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hb : ((hitAddresses enc path x).card:ℝ)≤(B:ℝ)*K := by
    exact_mod_cast joint_code_hit_count enc path x
  have hn : ((hitAddresses enc path x).card:ℝ)≤(N:ℝ) := by
    have hn0 : (hitAddresses enc path x).card≤N := by
      simpa using Finset.card_le_univ (hitAddresses enc path x)
    exact_mod_cast hn0
  apply le_min
  · exact (div_le_iff₀ hN').mpr (by simpa using hn)
  · exact div_le_div_of_nonneg_right hb hN'.le

def ghost (noise : ℕ→ℝ) : ℕ→List ℝ
  | 0 => []
  | n+1 => noise n :: ghost noise n

/-- signal can represent any content-dependent legal linear mask at the selected history. -/
def observed {N : ℕ} (policy : List ℝ→Fin N) (target : Fin N)
    (signal : List ℝ→ℝ) (noise : ℕ→ℝ) : ℕ→List ℝ
  | 0 => []
  | n+1 =>
    let past := observed policy target signal noise n
    ((if policy past=target then signal past else 0)+noise n)::past

/-- Equality of complete real histories, not merely equality of their mean. -/
theorem histories_equal_without_hit {N : ℕ} (policy : List ℝ→Fin N)
    (target : Fin N) (signal : List ℝ→ℝ) (noise : ℕ→ℝ) (n : ℕ)
    (hmiss : ∀i<n,policy (ghost noise i)≠target) :
    observed policy target signal noise n=ghost noise n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : observed policy target signal noise n=ghost noise n :=
      ih (fun i hi => hmiss i (by omega))
    simp [observed,ghost,hp,hmiss n (by omega)]

def error (prediction target : Bool) : ℝ := if prediction=target then 0 else 1

/-- Unconditional indicator domination; no claim about X conditioned on a miss. -/
theorem coupled_error (actual virtual target : Bool) (hit : Prop) [Decidable hit]
    (heq : ¬hit → actual=virtual) :
    error virtual target≤error actual target+(if hit then 1 else 0) := by
  by_cases hh : hit
  · simp only [if_pos hh,error]
    split_ifs <;> norm_num
  · rw [heq hh]
    simp [hh]

/-- A one-bit joint code can make the no-hit event determine a content bit. -/
theorem xor_miss_determines_content (a x : Bool) :
    Bool.xor a x≠a ↔ x=true := by cases a <;> cases x <;> decide

/-- The final exchange inequality retains the memory term rather than declaring misses useless. -/
theorem exchange_budget {epsilon e0 hit rho info : ℝ}
    (hrac : 1/2-info≤e0) (hcouple : e0≤epsilon+hit) (hhit : hit≤rho) :
    1/2≤epsilon+rho+info := by linarith

theorem small_memory_term {b M : ℝ} (hb : 0≤b) (hM : 0<M) (hsmall : b≤M/32) :
    Real.sqrt (b*Real.log 2/(2*M))≤1/8 := by
  have hlog0 : 0≤Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log (2:ℝ)≤1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2) using 1 <;> norm_num
  have hn : 0≤b*Real.log 2/(2*M) := by positivity
  have hbound : b*Real.log 2/(2*M)≤1/64 := by
    apply (div_le_iff₀ (by positivity : 0<2*M)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hb]
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (b*Real.log 2/(2*M))
  nlinarith

theorem constant_exchange {epsilon info N B K : ℝ} (hN : 0<N)
    (he : epsilon≤1/4) (hi : info≤1/8)
    (hbound : 1/2≤epsilon+B*K/N+info) : N≤8*B*K := by
  have h : (1/8:ℝ)≤B*K/N := by linarith
  have hh := (le_div_iff₀ hN).mp h
  nlinarith

/-- Extra uniform leakage enters through a complete-transcript comparison, not a miss claim. -/
theorem leakage_exchange {ideal perturbed rho info tv : ℝ}
    (hideal : 1/2 ≤ ideal+rho+info) (htransfer : ideal≤perturbed+tv) :
    1/2≤perturbed+rho+info+tv := by linarith

end EvidenceAddress
#print axioms EvidenceAddress.joint_code_hit_count
#print axioms EvidenceAddress.hit_fraction_bound
#print axioms EvidenceAddress.histories_equal_without_hit
#print axioms EvidenceAddress.coupled_error
#print axioms EvidenceAddress.xor_miss_determines_content
#print axioms EvidenceAddress.exchange_budget
#print axioms EvidenceAddress.small_memory_term
#print axioms EvidenceAddress.constant_exchange
#print axioms EvidenceAddress.leakage_exchange
