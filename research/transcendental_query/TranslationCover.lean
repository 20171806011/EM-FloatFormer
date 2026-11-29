import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite translations, rounded projection clusters and one-read guards.
The external Mahler theorem is NOT an axiom here. Separation is an explicit
hypothesis in the decoding lemmas. See VERIFICATION.md for the remaining assembly. -/
namespace TranslatedPatterns
noncomputable section

/-- No wrap: every pattern element gives a different eligible translation. -/
theorem translation_fiber {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A V : Finset G) (x : G) (hV : ∀ a ∈ A, x-a ∈ V) :
    (V.filter (fun v => x-v ∈ A)).card=A.card := by
  classical
  have he : V.filter (fun v => x-v ∈ A)=A.image (fun a => x-a) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · intro hv
      exact ⟨x-v,hv.2,by abel⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨hV a ha,by simpa using ha⟩
  rw [he]
  exact Finset.card_image_of_injective A (fun a b hab => by simpa using hab)

/-- One common translation covers the average number of uncovered points. -/
theorem greedy_average {X Y : Type*} (U : Finset X) (V : Finset Y)
    (rel : X → Y → Prop) [DecidableRel rel] (hV : V.Nonempty) (k : ℕ)
    (hk : ∀ x ∈ U, k≤(V.filter (rel x)).card) :
    ∃ v ∈ V, U.card*k≤V.card*(U.filter (fun x => rel x v)).card := by
  classical
  obtain ⟨v,hv,hmax⟩:=V.exists_max_image (fun v => (U.filter (fun x => rel x v)).card) hV
  refine ⟨v,hv,?_⟩
  exact Finset.card_mul_le_card_mul rel hk hmax

theorem greedy_remainder (u v k removed : ℝ) (hv : 0<v)
    (havg : u*k≤v*removed) : u-removed≤u*(1-k/v) := by
  have hh : u*(k/v)≤removed := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hv).mpr (by nlinarith)
  nlinarith

theorem geometric_remainder (u : ℕ → ℝ) (ρ : ℝ) (hρ : 0≤ρ)
    (hstep : ∀ n, u (n+1)≤ρ*u n) (n : ℕ) : u n≤u 0*ρ^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh:=mul_le_mul_of_nonneg_left ih hρ
    rw [pow_succ]
    nlinarith [hstep n]

/-- Converts the greedy geometric bound to the exponential cutoff used in the cover. -/
theorem geometric_exp_bound (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1) (n : ℕ) :
    (1-ρ)^n≤Real.exp (-ρ*(n:ℝ)) := by
  have h : 1-ρ≤Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
  calc
    (1-ρ)^n ≤ (Real.exp (-ρ))^n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-ρ*(n:ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem exponential_cover_cutoff (R ρ m : ℝ) (hR : 0<R)
    (hm : Real.log R+1≤ρ*m) : R*Real.exp (-ρ*m)<1 := by
  have he : -ρ*m≤-Real.log R-1 := by linarith
  have hb:=Real.exp_le_exp.mpr he
  have hi : R*Real.exp (-Real.log R-1)=Real.exp (-1) := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log hR]
    field_simp
  have hl:=mul_le_mul_of_nonneg_left hb hR.le
  rw [hi] at hl
  have hlt : Real.exp (-1)<(1:ℝ) := by simpa using (Real.exp_lt_exp.mpr (show (-1:ℝ)<0 by norm_num))
  linarith

theorem integral_remainder_zero (n : ℕ) (x : ℝ) (hn : (n:ℝ)≤x)
    (hx : x<1) : n=0 := by
  have hh : (n:ℝ)<1 := lt_of_le_of_lt hn hx
  have : n<1 := by exact_mod_cast hh
  omega

/-- The uncovered set is a whole group of source grid points, not pairwise tests. -/
def remaining {X Y : Type*} (U : Finset X) (rel : X → Y → Prop) (C : Finset Y) : Finset X := by
  classical
  exact U.filter (fun x => ∀ v ∈ C, ¬rel x v)

/-- Actual finite greedy-cover existence, including the cost of every translate. -/
theorem finite_greedy_bound {X Y : Type*} [DecidableEq Y]
    (U : Finset X) (V : Finset Y) (rel : X → Y → Prop) [DecidableRel rel]
    (hV : V.Nonempty) (k : ℕ) (hkV : k≤V.card)
    (hk : ∀ x ∈ U, k≤(V.filter (rel x)).card) (n : ℕ) :
    ∃ C : Finset Y, C⊆V ∧ C.card≤n ∧
      ((remaining U rel C).card:ℝ)≤(U.card:ℝ)*(1-(k:ℝ)/V.card)^n := by
  classical
  have hv : (0:ℝ)<V.card := by exact_mod_cast Finset.card_pos.mpr hV
  have hρ : (0:ℝ)≤1-(k:ℝ)/V.card := by
    have hkR : (k:ℝ)≤V.card := by exact_mod_cast hkV
    have hh : (k:ℝ)/V.card≤1 := (div_le_one hv).mpr hkR
    linarith
  induction n with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    simp [remaining]
  | succ n ih =>
    obtain ⟨C,hCV,hCn,hrem⟩:=ih
    let W:=remaining U rel C
    have hWU : W⊆U := by
      intro x hx
      have hm : x ∈ U ∧ ∀ v ∈ C, ¬rel x v := by simpa [W,remaining] using hx
      exact hm.1
    obtain ⟨v,hvV,havg⟩:=greedy_average W V rel hV k (fun x hx => hk x (hWU hx))
    have hnew : remaining U rel (insert v C)=W.filter (fun x => ¬rel x v) := by
      ext x
      simp [remaining,W,and_assoc,and_left_comm,and_comm]
    have hparts := Finset.filter_card_add_filter_neg_card_eq_card (s:=W) (fun x => rel x v)
    have hpartsR : ((W.filter (fun x => rel x v)).card:ℝ)+
        ((W.filter (fun x => ¬rel x v)).card:ℝ)=W.card := by exact_mod_cast hparts
    have havgR : (W.card:ℝ)*(k:ℝ)≤(V.card:ℝ)*(W.filter (fun x => rel x v)).card := by
      exact_mod_cast havg
    have hshrink:=greedy_remainder (W.card:ℝ) (V.card:ℝ) (k:ℝ)
      ((W.filter (fun x => rel x v)).card:ℝ) hv havgR
    have hmul:=mul_le_mul_of_nonneg_right hrem hρ
    refine ⟨insert v C,Finset.insert_subset hvV hCV,?_,?_⟩
    · exact le_trans (Finset.card_insert_le v C) (Nat.add_le_add_right hCn 1)
    · rw [hnew,pow_succ]
      change (W.card:ℝ)≤_ at hrem
      change (W.card:ℝ)*(1-(k:ℝ)/V.card)≤_ at hmul
      nlinarith

/-- A strict geometric cutoff turns the finite bound into a complete cover. -/
theorem finite_cover {X Y : Type*} [DecidableEq Y]
    (U : Finset X) (V : Finset Y) (rel : X → Y → Prop) [DecidableRel rel]
    (hV : V.Nonempty) (k : ℕ) (hkV : k≤V.card)
    (hk : ∀ x ∈ U, k≤(V.filter (rel x)).card) (n : ℕ)
    (hcut : (U.card:ℝ)*(1-(k:ℝ)/V.card)^n<1) :
    ∃ C : Finset Y, C⊆V ∧ C.card≤n ∧ ∀ x ∈ U, ∃ v ∈ C, rel x v := by
  classical
  obtain ⟨C,hCV,hCn,hrem⟩:=finite_greedy_bound U V rel hV k hkV hk n
  have hz:=integral_remainder_zero (remaining U rel C).card _ hrem hcut
  have he:=Finset.card_eq_zero.mp hz
  refine ⟨C,hCV,hCn,?_⟩
  intro x hx
  by_contra hn
  push_neg at hn
  have hm : x ∈ remaining U rel C := by
    simpa only [remaining,Finset.mem_filter] using And.intro hx hn
  simpa [he] using hm

/-- Every scalar rounding contributes half a fine step. -/
theorem rounded_projection (z u zq uq t Δ : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hΔ : 0≤Δ) (hz : |zq-z|≤Δ/2) (hu : |uq-u|≤Δ/2) :
    |(zq-t*uq)-(z-t*u)|≤Δ := by
  have hid : (zq-t*uq)-(z-t*u)=(zq-z)-t*(uq-u) := by ring
  rw [hid]
  have hh:=abs_sub (zq-z) (t*(uq-u))
  rw [abs_mul,abs_of_nonneg ht.1] at hh
  have hm:=mul_le_mul_of_nonneg_left hu ht.1
  have ht1:=mul_le_mul_of_nonneg_right ht.2 (show 0≤Δ/2 by positivity)
  linarith

theorem same_cluster (a b center Δ : ℝ) (ha : |a-center|≤Δ)
    (hb : |b-center|≤Δ) : |a-b|≤2*Δ := by
  have hh:=abs_sub_le a center b
  rw [abs_sub_comm center b] at hh
  linarith

theorem separated_clusters (a b aq bq Δ g : ℝ) (hgap : g≤|a-b|)
    (ha : |aq-a|≤Δ) (hb : |bq-b|≤Δ) : g-2*Δ≤|aq-bq| := by
  have h1:=abs_sub_le a aq b
  have h2:=abs_sub_le aq bq b
  rw [abs_sub_comm a aq] at h1
  linarith

/-- Any nearest candidate must belong to the true projection cluster. -/
theorem nearest_stays_in_cluster (y truth out E gap : ℝ)
    (he : |y-truth|≤E) (hnear : |y-out|≤|y-truth|)
    (hfar : gap≤|out-truth|) (hsep : 2*E<gap) : False := by
  have h:=abs_sub_le out y truth
  rw [abs_sub_comm out y] at h
  linarith

theorem reconstruction_error (target quant output Δ : ℝ)
    (hsource : |quant-target|≤Δ) (hcluster : |output-quant|≤2*Δ) :
    |output-target|≤3*Δ := by
  have h:=abs_sub_le output quant target
  linarith

/-- Same colour means at least three whole blocks, uniformly for every real t in [0,1]. -/
theorem remote_block_gap (k k' B h Δ z z' u u' t : ℝ)
    (hB : 0≤B) (ht : t ∈ Set.Icc (0:ℝ) 1) (hwidth : 0≤3*h+Δ)
    (hk : 3≤k'-k) (hz : z≤k*B+B+Δ) (hz' : k'*B≤z')
    (hu : u'-u≤3*h+Δ) :
    2*B-3*h-2*Δ≤(z'-t*u')-(z-t*u) := by
  have hkk:=mul_le_mul_of_nonneg_right hk hB
  have hu1:=mul_le_mul_of_nonneg_left hu ht.1
  have hu2:=mul_le_mul_of_nonneg_right ht.2 hwidth
  nlinarith

theorem gaussian_guard_separates (σ r U Δ : ℝ)
    (hσ : 0<σ) (hr : 0≤r) (hU : 0≤U) (hΔ : Δ≤r/32) :
    2*(σ+3*σ*U+Δ)<16*(16*(σ+r+3*σ*U))-2*Δ := by
  nlinarith [mul_nonneg hσ.le hU]

/-- Clipping has diameter below four; the external Gaussian tail enters explicitly. -/
theorem risk_budget (risk r : ℝ) (hr : 0<r)
    (hb : risk≤9*(r/32)^2+16*r^2/64) :
    risk≤(265/1024:ℝ)*r^2 ∧ risk<r^2 := by
  constructor <;> nlinarith [sq_pos_of_pos hr]

theorem fixed_degree_rate (d η : ℝ) (hden : d+1+η≠0) :
    (9/8:ℝ)-d/(4*(d+1+η))=7/8+(1+η)/(4*(d+1+η)) := by
  field_simp
  <;> ring

theorem degree_two_witness : (7/8:ℝ)+(1+1/2)/(4*(2+1+1/2))=55/56 := by norm_num

/-- Limiting degree is taken after each all-scale limsup; no uniform threshold is presumed. -/
theorem degree_squeeze (b : ℝ)
    (hb : ∀ d : ℕ, 2≤d → b≤7/8+3/(8*(d:ℝ)+12)) : b≤7/8 := by
  by_contra hh
  have hd : 0<b-7/8 := by linarith
  obtain ⟨d,hdn⟩:=exists_nat_gt (max 2 (3/(8*(b-7/8))))
  have hd2 : 2≤d := by
    have h : (2:ℝ)<d := lt_of_le_of_lt (le_max_left _ _) hdn
    have : 2<d := by exact_mod_cast h
    omega
  have hd3 : 3/(8*(b-7/8))<(d:ℝ) := lt_of_le_of_lt (le_max_right _ _) hdn
  have hmul : 3<(d:ℝ)*(8*(b-7/8)) := (div_lt_iff₀ (by positivity)).mp hd3
  have hb':=hb d hd2
  have hden : (0:ℝ)<8*(d:ℝ)+12 := by positivity
  have hfrac : (b-7/8)*(8*(d:ℝ)+12)≤3 :=
    (le_div_iff₀ hden).mp (by linarith : b-7/8≤3/(8*(d:ℝ)+12))
  nlinarith

theorem rational_function_rate (d k η : ℝ) (hden : d+k+η≠0) :
    (9/8:ℝ)-d/(4*(d+k+η))=7/8+(k+η)/(4*(d+k+η)) := by
  field_simp
  <;> ring
end
end TranslatedPatterns
#print axioms TranslatedPatterns.translation_fiber
#print axioms TranslatedPatterns.greedy_average
#print axioms TranslatedPatterns.greedy_remainder
#print axioms TranslatedPatterns.geometric_remainder
#print axioms TranslatedPatterns.geometric_exp_bound
#print axioms TranslatedPatterns.exponential_cover_cutoff
#print axioms TranslatedPatterns.integral_remainder_zero
#print axioms TranslatedPatterns.rounded_projection
#print axioms TranslatedPatterns.same_cluster
#print axioms TranslatedPatterns.separated_clusters
#print axioms TranslatedPatterns.nearest_stays_in_cluster
#print axioms TranslatedPatterns.reconstruction_error
#print axioms TranslatedPatterns.remote_block_gap
#print axioms TranslatedPatterns.gaussian_guard_separates
#print axioms TranslatedPatterns.risk_budget
#print axioms TranslatedPatterns.fixed_degree_rate
#print axioms TranslatedPatterns.degree_two_witness
#print axioms TranslatedPatterns.degree_squeeze
#print axioms TranslatedPatterns.rational_function_rate

#print axioms TranslatedPatterns.finite_greedy_bound
#print axioms TranslatedPatterns.finite_cover
