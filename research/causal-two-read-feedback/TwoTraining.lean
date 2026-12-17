import TwoOracle

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Tilt

def tiltPrice (k : ℕ) (e : ℝ) := 1+pix k*ceilDyadic k (e/100)

theorem log_shift {x : ℝ} (h : 0≤x) : x-x^2≤Real.log (1+x) := by
  have hp : 0<1+x := by linarith only [h]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [←mul_le_mul_iff_right₀ hp,mul_sub (1+x) 1 _,mul_inv_cancel₀ hp.ne']
  linarith only [pow_nonneg h 3]

theorem tilt_positive (k : ℕ) (x : ℝ) : 0<tiltPrice k x := by
  have he := pix_pos k
  unfold tiltPrice ceilDyadic
  positivity

theorem tilt_bounds (k : ℕ) {x : ℝ} (hx : 0≤x ∧ x≤100) :
    pix k/100*x-pix k^2≤Real.log (tiltPrice k x) ∧
    tiltPrice k x≤1+pix k/100*x+pix k^2 := by
  obtain ⟨ha,hb⟩ := up_bounds k (show 0≤x/100 from div_nonneg hx.1 (by norm_num))
  have hh := (pix_pos k).le
  have hu : ceilDyadic k (x/100)≤1 := by
    simpa only [Nat.cast_one] using up_cap k 1 (x:=x/100) (by push_cast;linarith only [hx.2])
  have hl : 0≤pix k*ceilDyadic k (x/100) :=
    mul_nonneg hh (le_trans (by linarith only [hx.1]) ha)
  constructor
  · refine le_trans ?_ (log_shift hl)
    have ht := (sq_le_sq₀ hl hh).mpr (mul_le_of_le_one_right hh hu)
    linarith only [ht,mul_le_mul_of_nonneg_left ha hh]
  unfold tiltPrice
  linarith only [mul_le_mul_of_nonneg_left hb hh]

variable {S : Type} [Fintype S] [Nonempty S]

def totalPot (u : S → ℝ) := ∑ i,u i

def potWeights (u : S → ℝ) (i : S) := u i/totalPot u

theorem pot_pos {u : S → ℝ} (hu : ∀ i,0<u i) : 0<totalPot u :=
  Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty

theorem pot_law {u : S → ℝ} (hu : ∀ i,0<u i) : distribution (potWeights u) := by
  refine ⟨fun i => div_nonneg (hu i).le (pot_pos hu).le,?_⟩
  simp only [potWeights,←Finset.sum_div]
  exact div_self (pot_pos hu).ne'

theorem pot_change {u : S → ℝ} (hu : ∀ i,0<u i) (v : S → ℝ) :
    totalPot (fun i => u i*v i)=totalPot u*∑ i,potWeights u i*v i := by
  unfold totalPot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [potWeights,←mul_assoc]
  exact congrArg (fun x => x*v i) (mul_div_cancel₀ _ (pot_pos hu).ne').symm

end Tilt

section Balances

variable {S X : Type} [Fintype S] [AddCommGroup X] [Module ℝ X]
variable (G : PriceSystem S X) (k : ℕ)

def balances : ℕ → S → ℝ
  | 0 => fun _ => 1
  | n+1 =>
    let w := balances n
    let x := G.response k (potWeights w)
    fun i => w i * tiltPrice k (G.cost i x)

def requests (n : ℕ) := potWeights (balances G k n)
def stateAt (n : ℕ) := G.response k (requests G k n)
def creditAt (n : ℕ) := G.quote k (requests G k n)

theorem balance_step (n : ℕ) (i : S) :
    balances G k (n+1) i=balances G k n i*tiltPrice k (G.cost i (stateAt G k n)) := rfl

theorem balance_pos (n : ℕ) (i : S) : 0<balances G k n i := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos ih (tilt_positive _ _)

variable [Nonempty S]

theorem request_law (n : ℕ) : distribution (requests G k n) :=
  pot_law (balance_pos G k n)

theorem state_legal (n : ℕ) : stateAt G k n∈G.legal :=
  G.usable k _ (request_law _ _ _)

theorem growth_lower (n : ℕ) (i : S) :
    pix k/100*(∑ t ∈ Finset.range n,G.cost i (stateAt G k t))-n*pix k^2≤
      Real.log (balances G k n i) := by
  induction n with
  | zero => simp [balances]
  | succ n ih =>
    rw [balance_step,Real.log_mul (balance_pos _ _ _ _).ne' (tilt_positive _ _).ne',
      Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,(tilt_bounds k (G.bounds _ (state_legal G k n) i)).1]

theorem cap_tilt (n : ℕ) :
    (∑ i,requests G k n i*tiltPrice k (G.cost i (stateAt G k n)))≤
      1+pix k/100*creditAt G k n+(6/5)*pix k^2 := by
  have hw := request_law G k n
  have ht (i : S) := mul_le_mul_of_nonneg_left
    (tilt_bounds k (G.bounds _ (state_legal G k n) i)).2 (hw.1 i)
  have hg := Finset.sum_le_sum (s:=Finset.univ) fun i _ => ht i
  simp only [mul_add,mul_one,mul_left_comm _ (pix k/100) (G.cost _ _),
    Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hw.2,one_mul] at hg
  have hh : (∑ i,requests G k n i*G.cost i (stateAt G k n))≤
      creditAt G k n+20*pix k := G.upper _ _ hw
  linarith only [hg,mul_le_mul_of_nonneg_left hh (show 0≤pix k/100 from
    div_nonneg (pix_pos k).le (by norm_num))]

end Balances

section Growth

variable {S X : Type} [Fintype S] [AddCommGroup X] [Module ℝ X]
variable (G : PriceSystem S X) (k : ℕ)

variable [Nonempty S]

theorem total_change (n : ℕ) :
    totalPot (balances G k (n+1))=
      totalPot (balances G k n)*(∑ i,requests G k n i*tiltPrice k (G.cost i (stateAt G k n))) :=
  pot_change (balance_pos G k n) (fun i => tiltPrice k (G.cost i (stateAt G k n)))

theorem growth_upper (n : ℕ) :
    Real.log (totalPot (balances G k n))≤
      Real.log (Fintype.card S)+pix k/100*(∑ t ∈ Finset.range n,creditAt G k t)+
        n*(6/5)*pix k^2 := by
  induction n with
  | zero => simp [balances,totalPot]
  | succ n ih =>
    have hp : 0<(∑ i,requests G k n i*tiltPrice k (G.cost i (stateAt G k n))) :=
      Finset.sum_pos (fun i _ => mul_pos
        (div_pos (balance_pos _ _ _ _) (pot_pos (balance_pos G k n))) (tilt_positive _ _))
        Finset.univ_nonempty
    rw [total_change,Real.log_mul (pot_pos (balance_pos G k n)).ne' hp.ne',Finset.sum_range_succ,
      Nat.cast_succ]
    linarith only [ih,Real.log_le_sub_one_of_pos hp,cap_tilt G k n]

theorem growth_compare (n : ℕ) (i : S)
    (hn : Real.log (Fintype.card S)≤n*pix k^2) :
    (∑ t ∈ Finset.range n,G.cost i (stateAt G k t))≤
      (∑ t ∈ Finset.range n,creditAt G k t)+n*320*pix k := by
  have he : balances G k n i≤totalPot (balances G k n) :=
    Finset.single_le_sum (f:=balances G k n) (fun j _ => (balance_pos G k n j).le)
      (Finset.mem_univ _)
  have hh := Real.log_le_log (balance_pos G k n i) he
  rw [←mul_le_mul_iff_right₀ (pix_pos k)]
  linarith only [growth_lower G k n i,growth_upper G k n,hh,hn]

end Growth

section Averaged

variable {S X : Type} [Fintype S] [AddCommGroup X] [Module ℝ X]
variable (G : PriceSystem S X) (k : ℕ)

def blended (n : ℕ) := ∑ t ∈ Finset.range n,(n:ℝ)⁻¹ • stateAt G k t
def averageCredit (n : ℕ) := (n:ℝ)⁻¹ * ∑ t ∈ Finset.range n,creditAt G k t

theorem unit_rounds {n : ℕ} (hn : 0<n) :
    (∑ _t ∈ Finset.range n,(n:ℝ)⁻¹)=1 := by
  simp [hn.ne']

variable [Nonempty S]

theorem blended_legal {n : ℕ} (hn : 0<n) : blended G k n∈G.legal :=
  G.safe.sum_mem (fun _ _ => by positivity) (unit_rounds hn) (fun t _ => state_legal G k t)

theorem realized_credit {x : X} (hx : x∈G.legal) {E : ℝ} (he : ∀ i,G.cost i x≤E)
    (t : ℕ) : creditAt G k t≤E := by
  have hw := request_law G k t
  have hh : (∑ i,requests G k t i*E)=E := by rw [←Finset.sum_mul,hw.2,one_mul]
  exact (G.lower k _ hw x hx).trans ((Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (hw.1 i)).trans_eq hh)

theorem credit_floor {n : ℕ} (hn : 0<n) {x : X} (hx : x∈G.legal) {E : ℝ}
    (he : ∀ i,G.cost i x≤E) : averageCredit G k n≤E := by
  have ht := Finset.sum_le_sum (s:=Finset.range n) (fun t _ => realized_credit G k hx he t)
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  rw [averageCredit,inv_mul_le_iff₀ hp]
  simpa using ht

theorem blended_upper {n : ℕ} (hn : 0<n) (hl : Real.log (Fintype.card S)≤n*pix k^2)
    (i : S) :
    G.cost i (blended G k n)≤averageCredit G k n+320*pix k := by
  have he := (G.convex i).map_sum_le (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
    (unit_rounds hn) (fun t _ => state_legal G k t)
  simp only [smul_eq_mul,←Finset.mul_sum] at he
  refine he.trans ?_
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  rw [averageCredit,inv_mul_le_iff₀ hp,mul_add,←mul_assoc,mul_inv_cancel₀ hp.ne']
  linarith only [growth_compare G k n i hl]

end Averaged

section Issued

def updateCount (n k : ℕ) := (Nat.log 2 n+1)*(2^k)^2

theorem count_pos (n k : ℕ) : 0<updateCount n k := by unfold updateCount;positivity

theorem count_log {n : ℕ} (hn : 0<n) (k : ℕ) :
    Real.log n≤updateCount n k*pix k^2 := by
  let b := Nat.log 2 n+1
  have hx : (n:ℝ)≤(2:ℝ)^b := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have hh := Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n) hx
  rw [Real.log_pow] at hh
  have ht : Real.log 2≤1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change Real.log n≤((b*(2^k)^2:ℕ):ℝ)*pix k^2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,←mul_pow,pix_mul,
    one_pow,mul_one]
  exact hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ht)

variable {S X : Type} [Fintype S] [AddCommGroup X] [Module ℝ X]
variable (G : PriceSystem S X) (k : ℕ)

def issued := blended G k (updateCount (Fintype.card S) k)
def bidBound := averageCredit G k (updateCount (Fintype.card S) k)

variable [Nonempty S]

theorem solve_surface :
    issued G k∈G.legal ∧
      (∀ i,G.cost i (issued G k)≤bidBound G k+320*pix k) ∧
      ∀ x∈G.legal,∀ E, (∀ i,G.cost i x≤E) → bidBound G k≤E :=
  ⟨blended_legal G k (count_pos _ _),
    blended_upper G k (count_pos _ _) (count_log Fintype.card_pos k),
    fun _ hx _ he => credit_floor G k (count_pos _ _) hx he⟩

theorem early_stop {n : ℕ} (hn : 0<n) (ε : ℝ)
    (h : ∀ i,G.cost i (blended G k n)≤averageCredit G k n+ε) :
    blended G k n∈G.legal ∧
    ∀ x∈G.legal,∀ E, (∀ i,G.cost i x≤E) → ∀ i,G.cost i (blended G k n)≤E+ε :=
  ⟨blended_legal G k hn,fun _ hx _ he i => (h i).trans (add_le_add
    (credit_floor G k hn hx he) le_rfl)⟩

end Issued

end Feedback

#print axioms Feedback.log_shift
#print axioms Feedback.tilt_positive
#print axioms Feedback.tilt_bounds
#print axioms Feedback.pot_pos
#print axioms Feedback.pot_law
#print axioms Feedback.pot_change
#print axioms Feedback.balance_step
#print axioms Feedback.balance_pos
#print axioms Feedback.request_law
#print axioms Feedback.state_legal
#print axioms Feedback.growth_lower
#print axioms Feedback.cap_tilt
#print axioms Feedback.total_change
#print axioms Feedback.growth_upper
#print axioms Feedback.growth_compare
#print axioms Feedback.unit_rounds
#print axioms Feedback.blended_legal
#print axioms Feedback.realized_credit
#print axioms Feedback.credit_floor
#print axioms Feedback.blended_upper
#print axioms Feedback.count_pos
#print axioms Feedback.count_log
#print axioms Feedback.solve_surface
#print axioms Feedback.early_stop
