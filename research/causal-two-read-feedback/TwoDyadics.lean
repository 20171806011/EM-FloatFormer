import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RankStep

def sg (z : Bool) : ℝ := if z then 1 else -1

def pix (n : ℕ) := 1/(2:ℝ)^n

def stripDigit (x : ℝ) (i : ℕ) := (2:ℝ)^i*x-⌊(2:ℝ)^i*x⌋

def step (x : ℝ) (i : Bool) := (x+(if i then 1 else 0))/2

def twice (x : ℝ) := if x<1/2 then 2*x else 2*x-1

def CutsIn (E : Finset ℝ) := ∀ c∈E, c∈Set.Ioo (0:ℝ) 1

def Forward (E : Finset ℝ) := ∀ c∈E, twice c=0 ∨ twice c∈E

def ClosedCuts (E : Finset ℝ) :=
  0 ∈ E ∧ 1 ∈ E ∧ (∀ a ∈ E, 0≤a ∧ a≤1) ∧
    ∀ a ∈ E, ∀ k : ℤ, 0<2*a-k → 2*a-k<1 → 2*a-k ∈ E

theorem pix_pos (j : ℕ) : 0<pix j := by unfold pix; positivity

theorem pix_mul (j : ℕ) : (2:ℝ)^j*pix j=1 := mul_one_div_cancel (by positivity)

theorem pix_shift (i j : ℕ) : (2:ℝ)^i*pix (i+j)=pix j := by
  unfold pix
  rw [pow_add,←one_div_mul_one_div,←mul_assoc,mul_one_div_cancel (by positivity),one_mul]

theorem pix_le {n m : ℕ} (h : n≤m) : pix m ≤ pix n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem pix_zero (j : ℕ) : pix j ≤ 1 :=
  (pix_le (n:=0) (Nat.zero_le j)).trans (by norm_num [pix])

theorem pick_depth {ε : ℝ} (h : 0<ε) : ∃ N : ℕ, pix N<ε := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<2)
  exact ⟨N,by rw [pix,div_lt_iff₀ (by positivity),mul_comm];exact (div_lt_iff₀ h).mp hN⟩

theorem digit_bounds (x : ℝ) (i : ℕ) :
    0 ≤ stripDigit x i ∧ stripDigit x i < 1 := by
  unfold stripDigit
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one ((2:ℝ)^i*x)]⟩

theorem digit_zero {x : ℝ} (hx : 0≤x) (hu : x<1) : stripDigit x 0=x := by
  simp [stripDigit,Int.floor_eq_zero_iff.mpr ⟨hx,hu⟩]

theorem digit_hop (x : ℝ) (i : ℕ) :
    ∃ a : ℤ, 2*stripDigit x i=stripDigit x (i+1)+(a:ℝ) := by
  refine ⟨⌊(2:ℝ)^(i+1)*x⌋-2*⌊(2:ℝ)^i*x⌋,?_⟩
  unfold stripDigit
  push_cast
  rw [pow_succ]
  ring

theorem twice_only {x : ℝ} (hx : 0≤x) (hu : x<1) (k : ℤ)
    (hl : 0≤2*x-k) (hh : 2*x-k<1) : twice x=2*x-k := by
  have hp : (0:ℤ)≤k := Int.lt_add_one_iff.mp (by
    exact_mod_cast (show (0:ℝ)<k+1 by linarith))
  have hj : k<(2:ℤ) := by exact_mod_cast (show (k:ℝ)<2 by linarith)
  interval_cases k <;> norm_num at hl hh ⊢ <;> unfold twice <;> split <;> linarith

theorem strip_twice (x : ℝ) (i : ℕ) : twice (stripDigit x i)=stripDigit x (i+1) := by
  obtain ⟨k,hk⟩ := digit_hop x i
  have hh := digit_bounds x i
  have ht := digit_bounds x (i+1)
  have he : 2*stripDigit x i-k=stripDigit x (i+1) := by linarith only [hk]
  exact (twice_only hh.1 hh.2 k (by rw [he];exact ht.1) (by rw [he];exact ht.2)).trans he

theorem cuts_in_union {E D : Finset ℝ} (he : CutsIn E) (hd : CutsIn D) : CutsIn (E∪D) :=
  fun c hc => (Finset.mem_union.mp hc).elim (he c) (hd c)

theorem forward_union {E D : Finset ℝ} (he : Forward E) (hd : Forward D) : Forward (E∪D) := by
  intro c hc
  rcases Finset.mem_union.mp hc with h|h
  · exact (he c h).imp_right (Finset.mem_union_left D)
  exact (hd c h).imp_right (Finset.mem_union_right E)

end RankStep

section FiniteGuard

def divisor (i k : ℕ) := (2:ℝ)^k-2^i

def SmallDivisor (x : ℝ) (k N : ℕ) :=
  ∃ i<k, ∃ m : ℤ, |divisor i k*x-m|≤pix N

theorem same_tail_rational {x : ℝ} {i k : ℕ} (h : i<k) (he : stripDigit x i=stripDigit x k) :
    ∃ q : ℚ, (q:ℝ)=x := by
  have hn : (2:ℝ)^k-2^i≠0 := (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) h)).ne'
  refine ⟨((⌊(2:ℝ)^k*x⌋:ℚ)-⌊(2:ℝ)^i*x⌋)/(2^k-2^i),?_⟩
  push_cast
  rw [div_eq_iff hn]
  unfold stripDigit at he
  linarith only [he]

theorem period_equal {x : ℝ} {i k : ℕ} (h : ∃ m : ℤ, divisor i k*x=m) :
    stripDigit x i=stripDigit x k := by
  obtain ⟨m,he⟩ := h
  have hh : (2:ℝ)^k*x=(2:ℝ)^i*x+m := by rw [divisor] at he;linarith only [he]
  rw [stripDigit,stripDigit,hh,Int.floor_add_intCast]
  push_cast
  ring

theorem integer_distance {x : ℝ} (h : ¬∃ a : ℤ, x=a) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a : ℤ, δ≤|x-a| := by
  have hl := (Int.floor_le x).lt_of_ne fun he => h ⟨_,he.symm⟩
  have hu := Int.lt_floor_add_one x
  refine ⟨min (x-⌊x⌋) ((⌊x⌋:ℝ)+1-x),
    lt_min (sub_pos.mpr hl) (sub_pos.mpr hu),?_⟩
  intro a
  rcases le_or_gt a ⌊x⌋ with ha|ha
  · refine le_trans (min_le_left _ _) ?_
    linarith only [show (a:ℝ)≤⌊x⌋ by exact_mod_cast ha,le_abs_self (x-a)]
  refine le_trans (min_le_right _ _) ?_
  have hh : (⌊x⌋:ℝ)+1≤a := by exact_mod_cast (show ⌊x⌋+1≤a by omega)
  linarith only [hh,neg_le_abs (x-a)]

theorem finite_guard {x : ℝ} (hx : ¬∃ a : ℚ, (a:ℝ)=x) (n : ℕ) :
    ∃ J : ℕ, ∀ k≤n, ¬SmallDivisor x k J := by
  have hh : ∀ᶠ j : ℕ in atTop, ∀ i k : Fin (n+1), i.val<k.val →
      ∀ a : ℤ, pix j< |divisor i.val k.val*x-a| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hi : i.val<k.val
    · have he : ¬∃ m : ℤ, divisor i.val k.val*x=m :=
        fun h => hx (same_tail_rational hi (period_equal h))
      obtain ⟨δ,hd,hg⟩ := integer_distance he
      obtain ⟨J,hJ⟩ := pick_depth hd
      exact eventually_atTop.mpr ⟨J,fun _ hj _ a =>
        ((pix_le hj).trans_lt hJ).trans_le (hg a)⟩
    exact Eventually.of_forall (fun _ h => (hi h).elim)
  obtain ⟨J,hJ⟩ := hh.exists
  refine ⟨J,?_⟩
  rintro k hk ⟨i,hi,a,ha⟩
  exact (hJ ⟨i,by omega⟩ ⟨k,by omega⟩ hi a).not_ge ha

end FiniteGuard

section BiasFloor

/-- Hermite's floor identity, using the two contiguous runs of the shifted
grid. The proof is local to avoid extending the dependency manifest. -/
theorem bias_floor_runs (x : ℝ) (n : ℕ) (hn : 0<n) :
    ∑ i ∈ Finset.range n, ⌊x+(i:ℝ)/n⌋=⌊(n:ℝ)*x⌋ := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  let k := ⌊(n:ℝ)*(x-⌊x⌋)⌋₊
  have hz := mul_nonneg hp.le (sub_nonneg.mpr (Int.floor_le x))
  have ha : (k:ℝ)≤n*(x-⌊x⌋) := Nat.floor_le hz
  have hb : (n:ℝ)*(x-⌊x⌋)<k+1 := Nat.lt_floor_add_one _
  have hl : (k:ℝ)<n := by
    linarith only [ha,mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) hp]
  have he : k<n := by exact_mod_cast hl
  let g (i : ℕ) := ⌊x+(i:ℝ)/n⌋
  have lo (i : ℕ) (hi : i ∈ Finset.range (n-k)) : g i=⌊x⌋ := by
    apply Int.floor_eq_iff.mpr
    refine ⟨(Int.floor_le _).trans (le_add_of_nonneg_right (by positivity)),?_⟩
    rw [←lt_sub_iff_add_lt',div_lt_iff₀ hp]
    have hr : (i:ℝ)+k+1≤n := by
      have hi' := Finset.mem_range.mp hi
      exact_mod_cast (show i+k+1≤n by omega)
    linarith
  have hi (i : ℕ) (hi : i ∈ Finset.range k) : g (n-k+i)=⌊x⌋+1 := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_sub he.le]
    have hr : (i:ℝ)<k := by exact_mod_cast Finset.mem_range.mp hi
    constructor
    · rw [←sub_le_iff_le_add',le_div_iff₀ hp]
      linarith
    rw [←lt_sub_iff_add_lt',div_lt_iff₀ hp]
    linarith only [hr,mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) hp]
  change (∑ i ∈ Finset.range n, g i)=_
  conv_lhs => rw [show n=n-k+k from (Nat.sub_add_cancel he.le).symm,Finset.sum_range_add]
  rw [Finset.sum_congr rfl lo,Finset.sum_congr rfl hi,Finset.sum_const,Finset.sum_const,
      Finset.card_range,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub he.le]
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

theorem bias_l1 (x y : ℝ) (n : ℕ) (hn : 0<n) :
    ∑ i ∈ Finset.range n, |(⌊x+(i:ℝ)/n⌋:ℝ)-⌊y+(i:ℝ)/n⌋|≤
      n*|x-y|+1 := by
  wlog h : y≤x generalizing x y
  · simp_rw [abs_sub_comm (⌊x+_⌋:ℝ) (⌊y+_⌋:ℝ),abs_sub_comm x y]
    exact this y x (le_of_not_ge h)
  have hh (i : ℕ) : (⌊y+(i:ℝ)/n⌋:ℝ)≤⌊x+(i:ℝ)/n⌋ := by
    exact_mod_cast Int.floor_mono (add_le_add_left h _)
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (hh _))]
  rw [Finset.sum_sub_distrib,←Int.cast_sum,←Int.cast_sum,bias_floor_runs _ _ hn,
    bias_floor_runs _ _ hn,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [Int.floor_le ((n:ℝ)*x),Int.lt_floor_add_one ((n:ℝ)*y)]

end BiasFloor

section BiasDigit

def mismatch {A : Type} (x y : A) : ℝ := by
  classical
  exact if x=y then 0 else 1

theorem mismatch_pos {A : Type} (x y : A) : 0≤mismatch x y := by
  unfold mismatch
  split <;> norm_num

theorem mismatch_one {A : Type} {x y : A} (h : x≠y) : mismatch x y=1 := by
  simp [mismatch,h]

theorem mismatch_coord {A B : Type} [Fintype A] (x y : A → B) :
    mismatch x y ≤ ∑ i : A, mismatch (x i) (y i) := by
  by_cases h : x=y
  · rw [show mismatch x y=0 by simp [mismatch,h]]
    exact Finset.sum_nonneg fun _ _ => mismatch_pos _ _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [mismatch_one h,←mismatch_one hi]
  exact Finset.single_le_sum (f:=fun a => mismatch (x a) (y a))
    (fun _ _ => mismatch_pos _ _) (Finset.mem_univ i)

def modDigit (H : ℕ) (x : ℝ) : Fin (2^H) :=
  ⟨(⌊x⌋%(2:ℤ)^H).toNat,by
    have ht := Int.emod_lt_of_pos ⌊x⌋ (show (0:ℤ)<2^H by positivity)
    have hp : ((2:ℕ)^H:ℤ)=(2:ℤ)^H := by push_cast;rfl
    omega⟩

theorem mod_digit {H : ℕ} {x y : ℝ} :
    modDigit H x=modDigit H y ↔ (2:ℤ)^H ∣ ⌊x⌋-⌊y⌋ := by
  rw [Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,Fin.ext_iff]
  have hx := Int.emod_nonneg ⌊x⌋ (show (2:ℤ)^H ≠ 0 by positivity)
  have hy := Int.emod_nonneg ⌊y⌋ (show (2:ℤ)^H ≠ 0 by positivity)
  simp only [modDigit]
  omega

theorem bias_digit (H n : ℕ) (hn : 0<n) (x y : ℝ) (m : ℤ) :
    ∑ i ∈ Finset.range n,
      mismatch (modDigit H (x+i/n)) (modDigit H (y+i/n)) ≤
      n*|x-y-2^H*m|+1 := by
  let v := y+2^H*m
  have he : x-y-2^H*m=x-v := by dsimp [v];ring
  rw [he]
  refine le_trans (Finset.sum_le_sum ?_) (bias_l1 x v n hn)
  intro i _
  have hh : ⌊v+(i:ℝ)/n⌋=⌊y+(i:ℝ)/n⌋+(2:ℤ)^H*m := by
    rw [show v+(i:ℝ)/n=y+i/n+(((2:ℤ)^H*m:ℤ):ℝ) by dsimp [v];push_cast;ring,
        Int.floor_add_intCast]
  by_cases h : modDigit H (x+(i:ℝ)/n)=modDigit H (y+i/n)
  · simp [mismatch,h]
  have hd : ⌊x+(i:ℝ)/n⌋ ≠ ⌊v+(i:ℝ)/n⌋ := by
    intro hu
    apply h
    rw [mod_digit,hu,hh,add_sub_cancel_left]
    exact dvd_mul_right _ _
  rw [mismatch_one h]
  have hu : 1≤|⌊x+(i:ℝ)/n⌋-⌊v+(i:ℝ)/n⌋| :=
    Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hd))
  exact_mod_cast hu

end BiasDigit

section BiasSymbol

/-- A finite family of common rounding offsets. One symbol records all
residues at one depth. -/
def biasSymbol {A : Type} (H : ℕ) (C : A → ℝ) (x b : ℝ) (j : ℕ) (a : A) : Fin (2^H) :=
  modDigit H ((2:ℝ)^H*(2:ℝ)^j*x+C a+b)

def biasTest {A : Type} (H n : ℕ) (C : A → ℝ) (x : ℝ) (i : ℕ) :=
  biasSymbol H C x (i/n)

variable {A : Type} [Fintype A]

theorem bias_pair (H n : ℕ) (hn : 0<n) (C : A → ℝ) (x : ℝ) (j k : ℕ) (m : ℤ) :
    ∑ i ∈ Finset.range n, mismatch (biasTest H n C x i j) (biasTest H n C x i k) ≤
    Fintype.card A * (n*2^H*|2^j*x-2^k*x-m|+1) := by
  refine (Finset.sum_le_sum (s:=Finset.range n)
    (fun i _ => mismatch_coord (biasTest H n C x i j) (biasTest H n C x i k))).trans ?_
  rw [Finset.sum_comm]
  have h (a : A) : ∑ i ∈ Finset.range n,
      mismatch (biasTest H n C x i j a) (biasTest H n C x i k a)≤
        n*2^H*|2^j*x-2^k*x-m|+1 := by
    refine (bias_digit H n hn ((2:ℝ)^H*2^j*x+C a) ((2:ℝ)^H*2^k*x+C a) m).trans ?_
    rw [show (2:ℝ)^H*2^j*x+C a-(2^H*2^k*x+C a)-2^H*m=
      2^H*(2^j*x-2^k*x-m) by ring,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^H),←mul_assoc]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun a _ => h a)

end BiasSymbol

section MatchingWord

variable {A : Type}

/-- A repeated word ending at j, with the two endpoints separated by p. -/
def Matches (S : ℕ → A) (i p j : ℕ) :=
  0<p ∧ p≤ i ∧ ∀ n, i≤n → n≤j → S n=S (n-p)

theorem match_exists (S : ℕ → A) (j : ℕ) : ∃ i p, Matches S i p j :=
  ⟨j+1,1,by omega,by omega,fun _ h k => False.elim (by omega)⟩

open Classical in
def matchDepth (S : ℕ → A) (j : ℕ) := Nat.find (match_exists S j)

theorem match_attained (S : ℕ → A) (j : ℕ) : ∃ p, Matches S (matchDepth S j) p j := by
  classical
  exact Nat.find_spec (match_exists S j)

theorem match_le {S : ℕ → A} {i p j : ℕ} (h : Matches S i p j) :
    matchDepth S j≤ i := by
  classical
  exact Nat.find_min' (match_exists S j) ⟨p,h⟩

theorem match_bound (S : ℕ → A) (j : ℕ) : matchDepth S j≤j+1 :=
  match_le (p:=1) ⟨by omega,by omega,fun _ h k => False.elim (by omega)⟩

theorem match_mono (S : ℕ → A) : Monotone (matchDepth S) := by
  intro i j hij
  obtain ⟨p,ha,hb,h⟩ := match_attained S j
  exact match_le (p:=p) ⟨ha,hb,fun n hn he => h n hn (he.trans hij)⟩

def dueMatch (S : ℕ → A) (i j : ℕ) : ℝ := if i<matchDepth S j then 1 else 0

theorem due_bounds (S : ℕ → A) (i j : ℕ) :
    0 ≤ dueMatch S i j ∧ dueMatch S i j≤1 := by
  unfold dueMatch
  split <;> norm_num

theorem due_zero (S : ℕ → A) {i j : ℕ} (h : j< i) : dueMatch S i j=0 := by
  have hs := match_bound S j
  simp [dueMatch,show ¬i<matchDepth S j by omega]

theorem due_sum (S : ℕ → A) {j N : ℕ} (h : j<N) :
    ∑ i ∈ Finset.range N, dueMatch S i j=(matchDepth S j:ℝ) := by
  unfold dueMatch
  have he : (Finset.range N).filter (fun i => i<matchDepth S j)=Finset.range (matchDepth S j) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    have hb := match_bound S j
    omega
  rw [Finset.sum_boole,he,Finset.card_range]

theorem due_overlap (S : ℕ → A) {k i : ℕ} (hk : k< i) (j : ℕ) :
    dueMatch S i (i+j)≤∑ m ∈ Finset.range (j+1), mismatch (S (i+m)) (S (k+m)) := by
  by_cases he : ∀ m≤j, S (i+m)=S (k+m)
  · have hh : Matches S i (i-k) (i+j) := by
      refine ⟨by omega,by omega,?_⟩
      intro n ha hb
      have hx := he (n-i) (by omega)
      rwa [show i+(n-i)=n by omega,show k+(n-i)=n-(i-k) by omega] at hx
    simp only [dueMatch,not_lt.mpr (match_le hh),ite_false]
    exact Finset.sum_nonneg fun _ _ => mismatch_pos _ _
  push Not at he
  obtain ⟨m,hm,h⟩ := he
  refine (due_bounds S i (i+j)).2.trans ?_
  rw [←mismatch_one h]
  exact Finset.single_le_sum (f:=fun m => mismatch (S (i+m)) (S (k+m)))
    (fun _ _ => mismatch_pos _ _) (Finset.mem_range.mpr (by omega))

end MatchingWord

section BiasWords

variable {A : Type} [Fintype A] {k i n : ℕ} {r : ℝ}

theorem double_sum_bound (a : ℝ) (ha : 0≤a) (j : ℕ) :
    (∑ m ∈ Finset.range j, a*2^m) ≤ a*2^j := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

theorem bias_shift_bound (H : ℕ) (hn : 0<n) (C : A → ℝ) (x : ℝ)
    (hk : k< i) (u : ℤ) (he : |2^i*x-2^k*x-u|≤r) (j : ℕ) :
    ∑ b ∈ Finset.range n, dueMatch (biasTest H n C x b) i (i+j) ≤
      Fintype.card A * ((n*2^H*r)*2^(j+1)+(j+1:ℝ)) := by
  refine (Finset.sum_le_sum (s:=Finset.range n)
    (fun b _ => due_overlap (biasTest H n C x b) hk j)).trans ?_
  rw [Finset.sum_comm]
  have h (m : ℕ) : ∑ b ∈ Finset.range n,
      mismatch (biasTest H n C x b (i+m)) (biasTest H n C x b (k+m)) ≤
      Fintype.card A * ((n*2^H*r)*2^m+1) := by
    refine (bias_pair H n hn C x (i+m) (k+m) ((2:ℤ)^m*u)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    rw [show (2:ℝ)^(i+m)*x-2^(k+m)*x-(((2:ℤ)^m*u:ℤ):ℝ)=
      (2^i*x-2^k*x-u)*2^m by push_cast;rw [pow_add,pow_add];ring,abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<2^m),mul_assoc ((n:ℝ)*2^H) r]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
  refine (Finset.sum_le_sum (s:=Finset.range (j+1)) (fun m _ => h m)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,Nat.cast_add,Nat.cast_one]
  have hp := (abs_nonneg _).trans he
  exact mul_le_mul_of_nonneg_left (add_le_add_left (double_sum_bound _ (by positivity) _) _)
      (by positivity)

end BiasWords

section BiasWindow

variable {A : Type} [Fintype A] {k i n N J : ℕ} {x : ℝ}

def biasCost (A : Type) [Fintype A] (H : ℕ) := Fintype.card A*(4*2^H+1)

theorem bias_window (H : ℕ) (hn : 0<n) (C : A → ℝ)
    (hk : k< i) (u : ℤ) (he : |2^i*x-2^k*x-u|≤2*pix J)
    (ht : N≤J) (hw : N*N≤n) :
    (∑ j ∈ Finset.range N, ∑ b ∈ Finset.range n, dueMatch (biasTest H n C x b) i (i+j))≤
      n*(biasCost A H:ℝ) := by
  refine (Finset.sum_le_sum (s:=Finset.range N)
    (fun j _ => bias_shift_bound H hn C x hk u he j)).trans ?_
  have hp := pix_pos J
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  have h₁ : (∑ j ∈ Finset.range N, n*2^H*(2*pix J)*2^(j+1)) ≤
      (n:ℝ)*2^H*4 := by
    have hz' (j : ℕ) : (n:ℝ)*2^H*(2*pix J)*2^(j+1)=((n:ℝ)*2^H*4*pix J)*2^j := by rw [pow_succ]; ring
    simp_rw [hz']
    refine (double_sum_bound _ (by positivity) N).trans ?_
    have hh := mul_le_mul_of_nonneg_left (pix_le ht)
      (show (0:ℝ)≤n*2^H*4*2^N by positivity)
    have hz := pix_mul N
    have he' := congrArg (fun a : ℝ => n*2^H*4*a) hz
    linarith only [hh,he']
  have h₂ : (∑ j ∈ Finset.range N, ((j:ℝ)+1)) ≤ n := by
    refine (Finset.sum_le_sum (s:=Finset.range N) (g:=fun _ => (N:ℝ))
      (fun j hj => show (j:ℝ)+1≤(N:ℝ) by exact_mod_cast (show j+1≤N from Finset.mem_range.mp hj))).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact_mod_cast hw
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : (0:ℝ)≤Fintype.card A)).trans (le_of_eq ?_)
  rw [biasCost]
  push_cast
  ring

end BiasWindow

section RecordLag

variable {x : ℝ} {i k : ℕ}

/- Conservative integer depth just below the distance to previous shifts. -/
open Classical in
def recordLag (x : ℝ) (i : ℕ) : ℕ :=
  if h : ∃ J, ¬SmallDivisor x i J then Nat.find h else 0

def recordSum (L : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, (N-i-L i)

theorem record_exists (hx : ¬∃ a : ℚ, (a:ℝ)=x) (i : ℕ) :
    ∃ J, ¬SmallDivisor x i J := by
  obtain ⟨J,hJ⟩ := finite_guard hx i
  exact ⟨J,hJ i le_rfl⟩

theorem record_zero (x : ℝ) : recordLag x 0=0 := by
  classical
  have h : ¬SmallDivisor x 0 0 := by rintro ⟨k,hk,_⟩;omega
  rw [recordLag,dite_eq_left (show ∃ J, ¬SmallDivisor x 0 J from ⟨0,h⟩)]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h)

theorem record_far (hx : ¬∃ a : ℚ, (a:ℝ)=x) (hk : k< i) (u : ℤ) :
    pix (recordLag x i)< |2^i*x-2^k*x-u| := by
  classical
  rw [recordLag,dite_eq_left (record_exists hx i)]
  by_contra! he
  exact Nat.find_spec (record_exists hx i) ⟨k,hk,u,by rwa [divisor,sub_mul]⟩

theorem record_hit (hx : ¬∃ a : ℚ, (a:ℝ)=x) (hi : 0< i) :
    ∃ k< i, ∃ u : ℤ, |2^i*x-2^k*x-u|≤2*pix (recordLag x i) := by
  classical
  have h₀ := record_exists hx i
  have hh : recordLag x i=Nat.find h₀ := by rw [recordLag,dite_eq_left h₀]
  cases h : recordLag x i with
  | zero =>
    let v : ℝ := 2^i*x-2^0*x
    refine ⟨0,hi,⌊v⌋,?_⟩
    change |v-⌊v⌋| ≤ 2*pix 0
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    rw [show 2*pix 0=2 by norm_num [pix]]
    linarith only [Int.lt_floor_add_one v]
  | succ j =>
    have hj : j<Nat.find h₀ := by omega
    have hd : SmallDivisor x i j := not_not.mp (Nat.find_min h₀ hj)
    obtain ⟨k,hk,u,he⟩ := hd
    refine ⟨k,hk,u,?_⟩
    rw [show 2*pix (j+1)=pix j by unfold pix;rw [pow_succ];ring]
    rwa [divisor,sub_mul] at he

end RecordLag

section RecordBounds

theorem record_prefix (L : ℕ → ℕ) {B N : ℕ} (h : B≤N) :
    B*N≤recordSum L N+∑ i ∈ Finset.range B, (i+L i) := by
  have hu := Finset.sum_le_sum_of_subset (f:=fun i => N-i-L i) (Finset.range_mono h)
  refine le_trans ?_ (add_le_add_left hu _)
  rw [←Finset.sum_add_distrib]
  have he : B*N=∑ _i ∈ Finset.range B,N := by simp
  rw [he]
  exact Finset.sum_le_sum fun i _ => by omega

theorem record_superlinear (L : ℕ → ℕ) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, B*(N+1)<recordSum L N := by
  refine eventually_atTop.mpr ⟨B+1+∑ i ∈ Finset.range (B+1), (i+L i),?_⟩
  intro N hN
  have he := record_prefix L (show B+1≤N by omega)
  rw [add_mul,one_mul] at he
  rw [mul_add,mul_one]
  omega

theorem record_expand (L : ℕ → ℕ) (N C : ℕ) :
    recordSum L (N+C) ≤ recordSum L N + N*C+C*C := by
  unfold recordSum
  rw [Finset.sum_range_add]
  refine add_le_add ?_ ?_
  · rw [show N*C=∑ _i ∈ Finset.range N, C by simp,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  rw [show C*C=∑ _i ∈ Finset.range C, C by simp]
  exact Finset.sum_le_sum fun i _ => by omega

theorem record_base (x : ℝ) (N : ℕ) : N≤recordSum (recordLag x) N := by
  cases N with
  | zero => exact Nat.zero_le _
  | succ N =>
    simpa only [recordSum,record_zero,Nat.sub_zero] using Finset.single_le_sum
      (f:=fun i => N+1-i-recordLag x i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show 0<N+1 by omega))

end RecordBounds

section BiasTotal

variable {A : Type} [Fintype A] {i n N : ℕ} {x : ℝ}

omit [Fintype A] in
theorem due_tail (S : ℕ → ℕ → A) (n i j R : ℕ) :
    (∑ k ∈ Finset.range R, ∑ b ∈ Finset.range n, dueMatch (S b) i (j+k)) ≤ (n:ℝ)*R := by
  refine (Finset.sum_le_sum (s:=Finset.range R) (fun k _ =>
    Finset.sum_le_sum (s:=Finset.range n) (fun b _ => (due_bounds (S b) i (j+k)).2))).trans ?_
  simp [mul_comm]

theorem bias_total (H : ℕ) (hn : 0<n) (C : A → ℝ)
    (hx : ¬∃ a : ℚ, (a:ℝ)=x) (hi : i<N) (hw : N*N≤n) :
    (∑ j ∈ Finset.range N, ∑ b ∈ Finset.range n, dueMatch (biasTest H n C x b) i j) ≤
      n*((N-i-recordLag x i+biasCost A H:ℕ):ℝ) := by
  rw [Nat.cast_add,mul_add]
  by_cases h₀ : i=0
  · subst i
    rw [record_zero,Nat.sub_zero,Nat.sub_zero]
    exact (show (∑ j ∈ Finset.range N, ∑ b ∈ Finset.range n,
      dueMatch (biasTest H n C x b) 0 j)≤(n:ℝ)*N by
        simpa only [Nat.zero_add] using due_tail (biasTest H n C x) n 0 0 N).trans
      (le_add_of_nonneg_right (by positivity))
  let D := min (recordLag x i) (N-i)
  let R := N-i-recordLag x i
  obtain ⟨k,hk,u,he⟩ := record_hit hx (show 0< i by omega)
  have ht := bias_window H hn C hk u he (show D≤recordLag x i from min_le_left _ _)
    ((Nat.mul_le_mul (show D≤N by unfold D;omega) (show D≤N by unfold D;omega)).trans hw)
  have hz : N=i+(D+R) := by unfold D R;omega
  nth_rw 1 [hz]
  rw [Finset.sum_range_add,Finset.sum_range_add]
  have hz' : (∑ j ∈ Finset.range i, ∑ b ∈ Finset.range n,
      dueMatch (biasTest H n C x b) i j)=0 :=
    Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun _ _ =>
      due_zero _ (Finset.mem_range.mp hj)
  rw [hz',zero_add,add_comm]
  refine add_le_add ?_ ht
  simpa only [add_assoc] using due_tail (biasTest H n C x) n i (i+D) R

end BiasTotal

section BiasAverage

variable {A : Type} [Fintype A] {n N : ℕ} {x : ℝ}

theorem bias_average (H : ℕ) (hn : 0<n) (C : A → ℝ)
    (hx : ¬∃ a : ℚ, (a:ℝ)=x) (hw : N*N≤n) :
    (∑ b ∈ Finset.range n, ∑ j ∈ Finset.range N,
      matchDepth (biasTest H n C x b) j) ≤
      n*(recordSum (recordLag x) N+N*biasCost A H) := by
  have hu := Finset.sum_le_sum (s:=Finset.range N)
    (fun i hi => bias_total H hn C hx (Finset.mem_range.mp hi) hw)
  rw [Finset.sum_comm] at hu
  simp_rw [Finset.sum_comm (s:=Finset.range N) (t:=Finset.range n)] at hu
  have he : (∑ j ∈ Finset.range N, ∑ b ∈ Finset.range n,
      ∑ i ∈ Finset.range N, dueMatch (biasTest H n C x b) i j)=
      (∑ j ∈ Finset.range N, ∑ b ∈ Finset.range n,
      (matchDepth (biasTest H n C x b) j:ℝ)) := by
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun b _ => ?_))
    exact due_sum _ (Finset.mem_range.mp hj)
  rw [Finset.sum_comm,he,Finset.sum_comm,←Finset.mul_sum,←Nat.cast_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,smul_eq_mul] at hu
  unfold recordSum
  exact_mod_cast hu

theorem bias_choose (H N : ℕ) (C : A → ℝ)
    (hx : ¬∃ a : ℚ, (a:ℝ)=x) :
    ∃ b : ℝ, 0≤b ∧ b<1 ∧
       ∑ j ∈ Finset.range N, matchDepth (biasSymbol H C x b) j ≤
       recordSum (recordLag x) N+N*biasCost A H := by
  let n := N*N+1
  have hn : 0<n := Nat.succ_pos _
  have hu := bias_average H hn C hx (show N*N≤n from Nat.le_succ _)
  rw [show n*(recordSum (recordLag x) N+N*biasCost A H)=
      ∑ _b ∈ Finset.range n, (recordSum (recordLag x) N+N*biasCost A H) by simp] at hu
  obtain ⟨b,hb,he⟩ := Finset.exists_le_of_sum_le (show (Finset.range n).Nonempty from ⟨0,Finset.mem_range.mpr hn⟩) hu
  refine ⟨b/n,by positivity,?_,he⟩
  rw [div_lt_one (by positivity : (0:ℝ)<n)]
  exact_mod_cast Finset.mem_range.mp hb

end BiasAverage

end Feedback

#print axioms Feedback.pix_pos
#print axioms Feedback.pix_mul
#print axioms Feedback.pix_shift
#print axioms Feedback.pix_le
#print axioms Feedback.pix_zero
#print axioms Feedback.pick_depth
#print axioms Feedback.digit_bounds
#print axioms Feedback.digit_zero
#print axioms Feedback.digit_hop
#print axioms Feedback.twice_only
#print axioms Feedback.strip_twice
#print axioms Feedback.cuts_in_union
#print axioms Feedback.forward_union
#print axioms Feedback.same_tail_rational
#print axioms Feedback.period_equal
#print axioms Feedback.integer_distance
#print axioms Feedback.finite_guard
#print axioms Feedback.bias_floor_runs
#print axioms Feedback.bias_l1
#print axioms Feedback.mismatch_pos
#print axioms Feedback.mismatch_one
#print axioms Feedback.mismatch_coord
#print axioms Feedback.mod_digit
#print axioms Feedback.bias_digit
#print axioms Feedback.bias_pair
#print axioms Feedback.match_exists
#print axioms Feedback.match_attained
#print axioms Feedback.match_le
#print axioms Feedback.match_bound
#print axioms Feedback.match_mono
#print axioms Feedback.due_bounds
#print axioms Feedback.due_zero
#print axioms Feedback.due_sum
#print axioms Feedback.due_overlap
#print axioms Feedback.double_sum_bound
#print axioms Feedback.bias_shift_bound
#print axioms Feedback.bias_window
#print axioms Feedback.record_exists
#print axioms Feedback.record_zero
#print axioms Feedback.record_far
#print axioms Feedback.record_hit
#print axioms Feedback.record_prefix
#print axioms Feedback.record_superlinear
#print axioms Feedback.record_expand
#print axioms Feedback.record_base
#print axioms Feedback.due_tail
#print axioms Feedback.bias_total
#print axioms Feedback.bias_average
#print axioms Feedback.bias_choose
