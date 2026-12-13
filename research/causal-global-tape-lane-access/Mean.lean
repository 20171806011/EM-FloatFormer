import Threshold
namespace Probe
open Dimension Weave TapeGap Finset
set_option maxRecDepth 4096
attribute [local irreducible] TapeGap.p760
noncomputable section
variable {U R : Type} [Fintype R] {d j n g m : ℕ} {F : Word → Bool}

/-- Size of the sampled instruction; no claim about physical loads on a particular word. -/
def mean (μ : Law R) (f : R → Mask d) := ∑ x, μ.p x * ((f x).card:ℝ)
def slots (f : R → Mask d) (a : List R) := ∑ i : Fin a.length, (f (a.get i)).card

omit [Fintype R] in
theorem slot_bound (f : R → Mask d) (a : List R) :
    (covered f a).card≤slots f a :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

omit [Fintype R] in
theorem slots_step (f : R → Mask d) (x : R) (a : List R) :
    slots f (x::a)=(f x).card+slots f a :=
  Fin.sum_univ_succ (fun i : Fin (a.length+1) => (f ((x::a).get i)).card)

theorem add_to (μ : Law R) (k : ℕ) (c : ℝ) (g : List R → ℝ) :
    E μ k (fun a => c+g a)=c+E μ k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [E,E]
    have p (x : R) := ih (g:=fun a => g (x::a))
    simp only [p,mul_add,sum_add_distrib,←sum_mul,μ.total,one_mul]

theorem expected (μ : Law R) (f : R → Mask d) (k : ℕ) :
    E μ k (fun a => (slots f a : ℝ))=k*mean μ f := by
  induction k with
  | zero => simp [E,slots]
  | succ k ih =>
    rw [E,Nat.cast_succ]
    have h (x : R) : E μ k (fun a => (slots f (x::a):ℝ))=(f x).card+k*mean μ f := by
      simp only [slots_step,Nat.cast_add,add_to,ih]
    simp only [h,mul_add,sum_add_distrib,←sum_mul,μ.total,one_mul]
    unfold mean
    ring

theorem slot_risk (e : Core U m F) (w : Witness e j) (u : m≤j)
    (μ : Law R) (f : R → Mask d) (n : ℕ) :
    (d:ℝ)*mass μ ((j+n)*d) (win e f (j+n))≤(j*d:ℕ)*mean μ f := by
  rw [←expected]
  unfold mass
  rw [←scale,Nat.add_mul,combine]
  apply Dimension.mono
  intro a la
  rw [←constant μ (n*d) (slots f a : ℝ)]
  apply Dimension.mono
  intro b lb
  by_cases q : win e f (j+n) (a++b)
  · have s := slot_bound f a
    rw [(coverage e f w u q la lb).1,card_univ,Fintype.card_fin] at s
    rw [yes q,mul_one]
    exact_mod_cast s
  · rw [no q,mul_zero];positivity

theorem lower_mean (e : Core U m F) (w : Witness e j) (u : m≤j)
    (μ : Law R) (f : R → Mask d) (p : 0<d)
    (won : 99/100<mass μ ((j+n)*d) (win e f (j+n))) :
    (99:ℝ)/100<j*mean μ f := by
  have h := slot_risk e w u μ f n
  push_cast at h
  apply lt_of_lt_of_le won
  apply le_of_mul_le_mul_left _ (by positivity : 0<(d:ℝ))
  linarith only [h]

theorem broadcast_mean (p : 0<d) (e : Core U m F) (guard : Guard e g)
    (tail : 0<n) (long : n*760≤g) :
    ∃ μ : Law Bool, (99:ℝ)/100<mass μ ((m+g+n)*d) (win e (allOrNone d) (m+g+n)) ∧
      9913*(n:ℝ)*mean μ (allOrNone d)≤87 := by
  have span : n*d*760≤g*d := by rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right d long
  obtain ⟨q,lo,hi,eq⟩ := select (x:=9913/10000) (by norm_num) (by norm_num) (Nat.mul_pos tail p)
  have a : 0≤1-q := by linarith
  have b : 1-q≤1 := by linarith
  let μ := law (1-q) a b
  refine ⟨μ,?_,?_⟩
  · have upper := pow_le_pow_of_le_one lo hi span
    rw [pow_mul q (n*d) 760,eq] at upper
    have c := mul_le_mul_of_nonneg_right upper (by norm_num : (0:ℝ)≤9913/10000)
    rw [←pow_succ] at c
    have cmp : q^(g*d)*(9913/10000)≤p760 := by unfold p760; exact c
    rw [win,entire]
    apply lt_of_lt_of_le _ (guard_mass e guard d n μ)
    rw [show μ.p false=q by change 1-(1-q)=q;ring,eq]
    linarith only [cmp,pow_760]
  · have h := small_power b (n*d)
    rw [sub_sub_cancel,eq] at h
    push_cast at h
    have price : mean μ (allOrNone d)=(1-q)*d := by simp [mean,μ,law,allOrNone]
    rw [price]
    linarith only [h]

#print axioms slot_bound
#print axioms slots_step
#print axioms add_to
#print axioms expected
#print axioms slot_risk
#print axioms lower_mean
#print axioms broadcast_mean
end
end Probe
