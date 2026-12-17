import Geometry
import GaussianPair
import PairBudget
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Real.Irrational
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Dense/sparse ACTUAL-cell kernels. The two Dirichlet/quadratic lemmas
below are reused from four_query_rigidity/AliasPair.lean, not new claims. -/
namespace ContinuumGrid
open A2Curvature

theorem tau_irrational : Irrational (Real.sqrt 2-1) := by
  simpa using irrational_sqrt_two.sub_ratCast (1:ℚ)

/-- Actual Dirichlet approximation, with numerator inside the action range. -/
theorem action_approx (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (N : ℕ) (hN : 0 < N) :
    ∃ p q : ℤ, 0 < q ∧ q ≤ N ∧ 0 ≤ p ∧ p ≤ q ∧
      |(p:ℝ)-a*q| ≤ 1/(N:ℝ) := by
  obtain ⟨p,q,hq,hqN,he⟩ := Real.exists_int_int_abs_mul_sub_le a hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hsmall : (1:ℝ)/((N:ℝ)+1) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have herr : |(q:ℝ)*a-p| < 1 := he.trans_lt hsmall
  have hp : 0 ≤ p := by
    by_contra hh
    have hh' : p ≤ -1 := by omega
    have hhR : (p:ℝ) ≤ -1 := by exact_mod_cast hh'
    have hqa := mul_nonneg hqr.le ha.1
    have hab := (abs_lt.mp herr).2
    linarith
  have hpq : p ≤ q := by
    by_contra hh
    have hh' : q+1 ≤ p := by omega
    have hhR : (q:ℝ)+1 ≤ p := by exact_mod_cast hh'
    have hqa := mul_le_mul_of_nonneg_left ha.2 hqr.le
    have hab := (abs_lt.mp herr).1
    linarith
  refine ⟨p,q,hq,hqN,hp,hpq,?_⟩
  have hfrac : (1:ℝ)/((N:ℝ)+1) ≤ 1/(N:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hNr).mpr
    linarith
  simpa [abs_sub_comm,mul_comm] using he.trans hfrac

/-- A quantitative irrationality bound for the actual fourth question. -/
theorem quadratic_gap (p q : ℤ) (hq : 0 < q) (hp : 0 ≤ p) (hpq : p ≤ q) :
    1/(4*(q:ℝ)) ≤ |(p:ℝ)-(Real.sqrt 2-1)*q| := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hpr : (0:ℝ) ≤ p := by exact_mod_cast hp
  have hpqr : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hs2 : Real.sqrt 2 < 2 := by nlinarith
  let D : ℤ := (p+q)^2-2*q^2
  have hid : (D:ℝ) = ((p:ℝ)-(Real.sqrt 2-1)*q)*
      ((p:ℝ)+(Real.sqrt 2+1)*q) := by
    dsimp [D]
    push_cast
    have hmul := congrArg (fun x : ℝ => x*(q:ℝ)^2) hs
    nlinarith
  have he : (p:ℝ)-(Real.sqrt 2-1)*q ≠ 0 := by
    intro hz
    apply tau_irrational.ne_rational p q
    apply (eq_div_iff (ne_of_gt hqr)).mpr
    linarith
  have hf : 0 < (p:ℝ)+(Real.sqrt 2+1)*q := by positivity
  have hD : D ≠ 0 := by
    intro hz
    have hzR : (D:ℝ)=0 := by exact_mod_cast hz
    rw [hid] at hzR
    exact (mul_ne_zero he (ne_of_gt hf)) hzR
  have hi : (1:ℝ) ≤ |(D:ℝ)| := by exact_mod_cast Int.one_le_abs hD
  rw [hid,abs_mul,abs_of_pos hf] at hi
  have hupper : (p:ℝ)+(Real.sqrt 2+1)*q ≤ 4*(q:ℝ) := by nlinarith
  have hb := mul_le_mul_of_nonneg_left hupper
    (abs_nonneg ((p:ℝ)-(Real.sqrt 2-1)*q))
  apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(q:ℝ))).mpr
  nlinarith

/-- An actual ceil choice, including D=sigma. -/
theorem ceil_scale {D σ : ℝ} (hσ : 0<σ) (hD : σ≤D) :
    0<⌈D/σ⌉₊ ∧ σ/2≤D/(⌈D/σ⌉₊:ℝ) ∧ D/(⌈D/σ⌉₊:ℝ)≤σ := by
  have hd : 0<D := lt_of_lt_of_le hσ hD
  have hlo := Nat.le_ceil (D/σ)
  have hhi := Nat.ceil_lt_add_one (show 0≤D/σ by positivity)
  have hq : (0:ℝ)<(⌈D/σ⌉₊:ℕ) := lt_of_lt_of_le (by positivity : 0<D/σ) hlo
  have hqn : 0<⌈D/σ⌉₊ := by exact_mod_cast hq
  refine ⟨hqn,?_,?_⟩
  · apply (le_div_iff₀ hq).mpr
    have hi := (lt_div_iff₀ hσ).mp (show (⌈D/σ⌉₊:ℝ)-1<D/σ by linarith)
    nlinarith
  · apply (div_le_iff₀ hq).mpr
    simpa [mul_comm] using (div_le_iff₀ hσ).mp hlo

/-- An injective endpoint map can lose no more vertices than there are empty boxes. -/
theorem lost_card {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (bad : Finset Y) (f : X→Y) (hf : Function.Injective f) :
    (S.filter (fun x => f x∈bad)).card≤bad.card := by
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    exact hf hxy

/-- Actual finite matching: empty boxes remove at most two edges per empty box. -/
theorem surviving_card {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (bad : Finset Y) (f g : X→Y)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    S.card≤(S.filter (fun x => f x∉bad ∧ g x∉bad)).card+2*bad.card := by
  let L := S.filter (fun x => f x∈bad)
  let R := S.filter (fun x => g x∈bad)
  have hl : L.card≤bad.card := lost_card S bad f hf
  have hr : R.card≤bad.card := lost_card S bad g hg
  have hu : L∪R⊆S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hcount := Finset.card_sdiff_add_card_eq_card hu
  have hbad := Finset.card_union_le L R
  have he : S \ (L∪R)=S.filter (fun x => f x∉bad ∧ g x∉bad) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter,L,R]
    tauto
  rw [he] at hcount
  omega

def grid (m : ℕ) : Finset (ℕ×ℕ) := (Finset.range m).product (Finset.range m)
def shift (k N : ℕ) (p : ℕ×ℕ) : ℕ×ℕ := (p.1+k,p.2+N)

theorem shift_injective (k N : ℕ) : Function.Injective (shift k N) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext <;> dsimp [shift] at * <;> omega

theorem translated_grid_inside {m Q k N : ℕ} (hk : k≤Q) (hN : N≤Q)
    {p : ℕ×ℕ} (hp : p∈grid (m-Q)) :
    p∈grid m ∧ shift k N p∈grid m := by
  have hp' : p.1<m-Q ∧ p.2<m-Q := by simpa [grid] using hp
  have h1 : p.1<m ∧ p.2<m := by omega
  have h2 : p.1+k<m ∧ p.2+N<m := by omega
  constructor
  · simpa [grid] using h1
  · simpa [grid,shift] using h2

theorem grid_survivors (m Q k N : ℕ) (bad : Finset (ℕ×ℕ)) :
    (m-Q)^2≤((grid (m-Q)).filter (fun p => p∉bad ∧ shift k N p∉bad)).card+
      2*bad.card := by
  have h := surviving_card (grid (m-Q)) bad id (shift k N)
    Function.injective_id (shift_injective k N)
  simpa [grid,Finset.card_product,pow_two] using h

/-- Count arithmetic; the margin remains valid at m=8Q and one-eighth holes. -/
theorem half_survivors_real {m Q E K : ℝ} (hm : 0≤m) (hQ : 8*Q≤m)
    (hE : 8*E≤m^2) (hcount : (m-Q)^2≤K+2*E) : m^2/2≤K := by
  have hmq : 8*m*Q≤m^2 := by nlinarith [mul_nonneg hm (sub_nonneg.mpr hQ)]
  nlinarith [sq_nonneg Q]

theorem dense_grid_half {m Q : ℕ} (k N : ℕ) (bad : Finset (ℕ×ℕ))
    (hQ : 8*Q≤m) (hE : 8*bad.card≤m^2) :
    m^2≤2*((grid (m-Q)).filter (fun p => p∉bad ∧ shift k N p∉bad)).card := by
  have hQm : Q≤m := by omega
  have hcount := grid_survivors m Q k N bad
  have hcR : ((m:ℝ)-Q)^2≤
      (((grid (m-Q)).filter (fun p => p∉bad ∧ shift k N p∉bad)).card:ℝ)+2*bad.card := by
    simpa only [Nat.cast_sub hQm] using
      (show ((m-Q:ℕ):ℝ)^2≤
        (((grid (m-Q)).filter (fun p => p∉bad ∧ shift k N p∉bad)).card:ℝ)+2*bad.card by exact_mod_cast hcount)
  have hh := half_survivors_real (m:=(m:ℝ)) (Q:=(Q:ℝ))
    (E:=(bad.card:ℝ)) (by positivity) (by exact_mod_cast hQ) (by exact_mod_cast hE) hcR
  exact_mod_cast (show (m:ℝ)^2≤2*
    (((grid (m-Q)).filter (fun p => p∉bad ∧ shift k N p∉bad)).card:ℝ) by linarith)

/-- Fine-box uncertainty perturbs the true action or query projection by at most4rho. -/
theorem projection_error {dz du D k N a ρ : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) (hz : |dz-D*k|≤2*ρ) (hu : |du-D*N|≤2*ρ) :
    |(dz-a*du)-D*(k-a*N)|≤4*ρ := by
  have hi : (dz-a*du)-D*(k-a*N)=(dz-D*k)-a*(du-D*N) := by ring
  rw [hi]
  have hb : |a*(du-D*N)|≤2*ρ := by
    rw [abs_mul,abs_of_nonneg ha.1]
    have hρ : 0≤2*ρ := (abs_nonneg _).trans hu
    nlinarith [mul_le_mul_of_nonneg_left hu ha.1,ha.2]
  exact (abs_sub _ _).trans (by linarith)

/-- Fixed irrational query remains separated for the action-dependent Dirichlet pair. -/
theorem dense_center_gap (k N : ℤ) {D Q σ : ℝ}
    (hN : 0<N) (hk : 0≤k) (hkN : k≤N) (hNQ : (N:ℝ)≤Q)
    (hD : 0<D) (hσ : σ/2≤D/Q) :
    σ/8≤|D*((k:ℝ)-(Real.sqrt 2-1)*N)| := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hq : 0<Q := lt_of_lt_of_le hn hNQ
  have hg := quadratic_gap k N hN hk hkN
  have hfrac : 1/(4*Q)≤1/(4*(N:ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  rw [abs_mul,abs_of_pos hD]
  have he := mul_le_mul_of_nonneg_left (hfrac.trans hg) hD.le
  have hi : D*(1/(4*Q))=(D/Q)/4 := by ring
  rw [hi] at he
  linarith

theorem perturbed_dense_gap {target center σ : ℝ}
    (hg : σ/8≤|center|) (he : |target-center|≤σ/16) : σ/16≤|target| := by
  have ht : |center|≤|center-target|+|target| := by
    simpa using abs_add_le (center-target) target
  rw [abs_sub_comm center target] at ht
  linarith

/-- Dense-cell mean closeness uses the actual same-anchor remainder; no hDQ loss is needed. -/
theorem dense_sensor_close {P W R a c σ μ : ℝ}
    (hc : 2≤c) (hσ : 0≤σ) (ha : a∈Set.Icc (0:ℝ) 1)
    (hP : |P|≤2*σ) (hW : |W|≤σ) (hR : |R|≤σ)
    (hid : c*μ=P-W+a*R) : |μ|≤3*σ := by
  have hr : |a*R|≤σ := by
    rw [abs_mul,abs_of_nonneg ha.1]
    nlinarith [mul_le_mul_of_nonneg_left hR ha.1,ha.2]
  have ht : |c*μ|≤4*σ := by
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith [abs_sub P W])
  rw [abs_mul,abs_of_pos (by linarith : 0<c)] at ht
  nlinarith [abs_nonneg μ]

/-- Both marginal budgets together with balanced actual mass give the unconditional theorem. -/
theorem dense_risk_budget {κ mass C σ pair risk : ℝ}
    (hκ : 0≤κ) (hC : 0<C) (hmass : mass/(2*C)≤pair)
    (hpair : κ*pair*σ^2/512≤2*risk) :
    κ*mass*σ^2/(2048*C)≤risk := by
  have he := mul_le_mul_of_nonneg_left hmass (show 0≤κ*σ^2 by positivity)
  have he' : κ*mass*σ^2/(2*C)≤κ*pair*σ^2 := by convert he using 1 <;> ring
  have hi : κ*mass*σ^2/(2048*C)=(κ*mass*σ^2/(2*C))/1024 := by ring
  rw [hi]
  linarith

/-- Sparse integer address: two distinct grid indices have a common action separating them. -/
theorem sparse_integer_gap (k N m : ℤ) (hm : 0<m) (hN : |N|<m)
    (hkn : k≠0 ∨ N≠0) : 1/(2*(m:ℝ))≤|(k:ℝ)-(N:ℝ)/(2*(m:ℝ))| := by
  let A : ℤ := 2*m*k-N
  have hA : A≠0 := by
    intro hz
    have hid : N=2*m*k := by dsimp [A] at hz; omega
    by_cases hk : k=0
    · have hn : N=0 := by simpa [hk] using hid
      exact hkn.elim (fun h => h hk) (fun h => h hn)
    · have ha := Int.one_le_abs hk
      have he : |N|=2*m*|k| := by rw [hid,abs_mul,abs_of_pos (by positivity : (0:ℤ)<2*m)]
      nlinarith
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have ha : (1:ℝ)≤|(A:ℝ)| := by exact_mod_cast Int.one_le_abs hA
  have hi : (A:ℝ)=(2*(m:ℝ))*((k:ℝ)-(N:ℝ)/(2*(m:ℝ))) := by
    dsimp [A]
    push_cast
    field_simp <;> ring
  rw [hi,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*(m:ℝ))] at ha
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(m:ℝ))).mpr
  nlinarith

/-- Curvature is attenuated by a=1/(2m) for the sparse address. -/
theorem sparse_sensor_gap {m c D σ d R μ : ℝ}
    (hm : 0<m) (hc : 0<c) (hc3 : c≤3) (hσ : 0≤σ) (hD : 2*σ≤D)
    (hg : 1/(2*m)≤|d|) (hR : |R|≤σ)
    (hid : c*μ=D*d+R/(2*m)) : D/(12*m)≤|μ| := by
  have hd : 0≤D := by linarith
  have ht : |D*d|≤|c*μ|+|R/(2*m)| := by
    have hi : D*d=c*μ-R/(2*m) := by linarith
    rw [hi]
    exact abs_sub _ _
  rw [abs_mul,abs_of_nonneg hd,abs_mul,abs_of_pos hc,abs_div,
    abs_of_pos (by positivity : 0<2*m)] at ht
  have hr : |R|/(2*m)≤σ/(2*m) := div_le_div_of_nonneg_right hR (by positivity)
  have hg' := mul_le_mul_of_nonneg_left hg hd
  have heq : D*(1/(2*m))=D/(2*m) := by ring
  rw [heq] at hg'
  have hh : D/(2*m)≤c*|μ|+σ/(2*m) := by linarith
  have hh' := (div_le_iff₀ (by positivity : 0<2*m)).mp hh
  have hi : (c*|μ|+σ/(2*m))*(2*m)=2*m*c*|μ|+σ := by field_simp <;> ring
  rw [hi] at hh'
  have hc' : 2*m*c*|μ|≤6*m*|μ| := by
    nlinarith [mul_le_mul_of_nonneg_left hc3 (show 0≤2*m*|μ| by positivity)]
  apply (div_le_iff₀ (by positivity : 0<12*m)).mpr
  nlinarith

theorem sparse_guard {D m σ U error gap : ℝ} (hm : 0<m) (hσ : 0<σ) (hU : 0≤U)
    (hsep : 96*σ*(1+U)≤D/m) (hgap : D/(12*m)≤gap)
    (he : error≤σ*(1+U)) : 2*error<gap := by
  have hi : D/m=12*(D/(12*m)) := by ring
  rw [hi] at hsep
  nlinarith [mul_pos hσ (show 0<1+U by linarith)]

theorem sparse_risk {ρ r tail risk : ℝ} (hρ : 0≤ρ) (hr : 0≤r)
    (hsmall : ρ≤r/64) (htail : tail≤r^2/64)
    (hrisk : risk≤4*ρ^2+16*tail) : risk≤257*r^2/1024 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0≤r/64+ρ by positivity)]
theorem tau_mem : Real.sqrt 2-1∈Set.Icc (0:ℝ) 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

/-- Balance concerns the actual restricted mass, not a count of dictionary points. -/
theorem balanced_matching_mass {m edges w C mass : ℝ} (hw : 0≤w) (hC : 0<C)
    (hedge : m^2≤2*edges) (hmass : mass≤C*w*m^2) : mass/(2*C)≤edges*w := by
  apply (div_le_iff₀ (by positivity : 0<2*C)).mpr
  have hh := mul_le_mul_of_nonneg_left hedge (show 0≤C*w by positivity)
  nlinarith

theorem dense_pair_loss {κ σ d pairRisk : ℝ} (hκ : 0≤κ) (hσ : 0≤σ)
    (hgap : σ/16≤|d|) (hloss : κ*d^2/2≤pairRisk) : κ*σ^2/512≤pairRisk := by
  have hs : σ^2/256≤d^2 := by nlinarith [sq_abs d]
  have hh := mul_le_mul_of_nonneg_left hs hκ
  linarith

/-- W uncertainty and within-box displacement are included in the sparse reader's noise budget. -/
theorem sparse_box_error {dz dW ds a c ρ σ : ℝ}
    (hc : 1≤c) (hσ : 0≤σ) (hρ : ρ≤σ/4) (ha : a∈Set.Icc (0:ℝ) 1)
    (hz : |dz|≤ρ) (hW : |dW|≤σ/2) (hs : |ds|≤ρ) :
    |(dz-dW)/c-a*ds|≤σ := by
  have hr : 0≤ρ := (abs_nonneg _).trans hz
  have ha' : |a*ds|≤ρ := by
    rw [abs_mul,abs_of_nonneg ha.1]
    nlinarith [mul_le_mul_of_nonneg_left hs ha.1,ha.2]
  have hd : |(dz-dW)/c|≤ρ+σ/2 := by
    rw [abs_div,abs_of_pos (by linarith : 0<c)]
    apply (div_le_iff₀ (by linarith : 0<c)).mpr
    have ht := abs_sub dz dW
    nlinarith [mul_nonneg (show 0≤c-1 by linarith) (show 0≤ρ+σ/2 by positivity)]
  exact (abs_sub _ _).trans (by linarith)
end ContinuumGrid

#print axioms ContinuumGrid.tau_irrational
#print axioms ContinuumGrid.action_approx
#print axioms ContinuumGrid.quadratic_gap
#print axioms ContinuumGrid.ceil_scale
#print axioms ContinuumGrid.lost_card
#print axioms ContinuumGrid.surviving_card
#print axioms ContinuumGrid.shift_injective
#print axioms ContinuumGrid.translated_grid_inside
#print axioms ContinuumGrid.grid_survivors
#print axioms ContinuumGrid.half_survivors_real
#print axioms ContinuumGrid.dense_grid_half
#print axioms ContinuumGrid.projection_error
#print axioms ContinuumGrid.dense_center_gap
#print axioms ContinuumGrid.perturbed_dense_gap
#print axioms ContinuumGrid.dense_sensor_close
#print axioms ContinuumGrid.dense_risk_budget
#print axioms ContinuumGrid.sparse_integer_gap
#print axioms ContinuumGrid.sparse_sensor_gap
#print axioms ContinuumGrid.sparse_guard
#print axioms ContinuumGrid.sparse_risk

#print axioms ContinuumGrid.tau_mem
#print axioms ContinuumGrid.balanced_matching_mass
#print axioms ContinuumGrid.dense_pair_loss
#print axioms ContinuumGrid.sparse_box_error
