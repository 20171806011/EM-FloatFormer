import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace RepeatAudit
open Set Real

/- The count kernel is for conditionally independent tests on the same x. -/
def prob (q t : ℝ) : ℝ := 1/2+q*t/4
def word (n j : ℕ) (p : ℝ) : ℝ := p^j * (1-p)^(n-j)
def B (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := word n j p * (n.choose j : ℝ)
def row (n : ℕ) := Finset.range (n+1)

theorem prob_range (q t : ℝ) (hq : q=1 ∨ q= -1) (ht : t∈Icc (0:ℝ) 1) :
    prob q t∈Icc (1/4:ℝ) (3/4) := by
  rcases hq with rfl|rfl <;> constructor <;> unfold prob <;> linarith [ht.1,ht.2]

theorem kernel_nonneg {p : ℝ} (hp : p∈Icc (0:ℝ) 1) (n j : ℕ) : 0≤B n p j := by
  have h₁ := hp.1
  have h₂ := sub_nonneg.mpr hp.2
  unfold B word
  positivity

theorem kernel_mass (p : ℝ) (n : ℕ) : ∑ j ∈ row n, B n p j = 1 := by
  unfold row B word
  rw [← add_pow,show p+(1-p)=1 by ring,one_pow]

theorem count_tv (n : ℕ) (a b : ℕ → ℝ) :
    (∑ j ∈ row n, |(n.choose j : ℝ)*a j-(n.choose j : ℝ)*b j|) =
    ∑ j ∈ row n, (n.choose j : ℝ)*|a j-b j| := by
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤n.choose j)]

theorem product_mean (q t : ℝ) (hq : q=1 ∨ q= -1) (n : ℕ) :
    (∑ j ∈ row n, B n (prob q t) j * ((2*q)^j * (-2*q)^(n-j))) = t^n := by
  have h : prob q t * (2*q) + (1-prob q t)*(-2*q) = t := by
    rcases hq with rfl | rfl <;> unfold prob <;> ring
  conv_rhs => rw [← h,add_pow]
  apply Finset.sum_congr rfl
  intro j _
  unfold B word
  simp only [mul_pow]
  ring

theorem bern_mgf (p u : ℝ) (n : ℕ) :
    (∑ j ∈ row n, B n p j * exp (u*((j:ℝ)-n*p))) =
    (p*exp (u*(1-p))+(1-p)*exp (-u*p))^n := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold B word
  rw [mul_pow,mul_pow,←exp_nat_mul,←exp_nat_mul,Nat.cast_sub hj']
  rw [show u*((j:ℝ)-n*p)=(j:ℝ)*(u*(1-p))+((n:ℝ)-j)*(-u*p) by ring,exp_add]
  ring

theorem exp_small {x : ℝ} (hx : |x|≤1) : exp x ≤ 1+x+x^2 := by
  linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2]

theorem bern_step {p u : ℝ} (hp : p∈Icc (0:ℝ) 1) (hu : |u| ≤ 1) :
    p*exp (u*(1-p))+(1-p)*exp (-u*p) ≤ exp (u^2/4) := by
  have hp₀ := hp.1
  have hp₁ := sub_nonneg.mpr hp.2
  have ht : |u*(1-p)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hp₁]
    exact (mul_le_mul_of_nonneg_right hu hp₁).trans (by linarith)
  have hl : |-u*p| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_nonneg hp₀]
    exact (mul_le_mul_of_nonneg_right hu hp₀).trans (by linarith [hp.2])
  calc
    _ ≤ p*(1+u*(1-p)+(u*(1-p))^2)+(1-p)*(1+ -u*p+(-u*p)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_small ht) hp₀)
        (mul_le_mul_of_nonneg_left (exp_small hl) hp₁)
    _ = u^2/4 + 1 - u^2*(p-1/2)^2 := by ring
    _ ≤ _ := (sub_le_self _ (by positivity)).trans (add_one_le_exp _)

theorem bern_exp {p u : ℝ} (hp : p∈Icc (0:ℝ) 1) (hu : |u| ≤ 1) (n : ℕ) :
    (∑ j ∈ row n, B n p j * exp (u*((j:ℝ)-n*p))) ≤ exp (n*(u^2/4)) := by
  rw [bern_mgf,exp_nat_mul]
  have hp₀ := hp.1
  have hp₁ := sub_nonneg.mpr hp.2
  exact pow_le_pow_left₀ (by positivity) (bern_step hp hu) _

theorem both_exp {p u : ℝ} (hp : p∈Icc (0:ℝ) 1) (hu : |u| ≤ 1) (n : ℕ) :
    (∑ j ∈ row n, B n p j * (exp (u*((j:ℝ)-n*p)) + exp (-u*((j:ℝ)-n*p)))) ≤
    2*exp (n*(u^2/4)) := by
  simp only [mul_add,Finset.sum_add_distrib]
  have h := bern_exp hp (show |-u|≤1 by rwa [abs_neg]) n
  rw [neg_sq] at h
  linarith only [bern_exp hp hu n,h]

theorem point_tail {u x h : ℝ} (hu : 0≤u) (hx : h≤|x|) :
    exp (u*h) ≤ exp (u*x)+exp (-u*x) := by
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp] at hx
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hu)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_nonpos hn] at hx
  have ht := mul_le_mul_of_nonneg_left hx hu
  rw [mul_neg,←neg_mul] at ht
  exact (exp_le_exp.mpr ht).trans (le_add_of_nonneg_left (exp_pos _).le)

/-- Auditing error for the clipped empirical residual is bounded by this count tail. -/
theorem count_tail (n : ℕ) {p w : ℝ} (hp : p∈Icc (0:ℝ) 1) (hw : w∈Icc (0:ℝ) 1) :
    (∑ j ∈ row n, if (n:ℝ)*w/4≤|(j:ℝ)-n*p| then B n p j else 0) ≤
      2*exp (- (n:ℝ)*w^2/16) := by
  have hu : 0≤ w/2 := by linarith [hw.1]
  have hv : |w/2|≤1 := by rw [abs_of_nonneg hu]; linarith [hw.2]
  apply le_of_mul_le_mul_right _ (exp_pos ((w/2)*((n:ℝ)*w/4)))
  calc
    _ ≤ ∑ j ∈ row n, B n p j *
            (exp (w/2*((j:ℝ)-n*p)) + exp (-(w/2)*((j:ℝ)-n*p))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have h := kernel_nonneg hp n j
      split
      · rename_i hx
        exact mul_le_mul_of_nonneg_left (point_tail hu hx) h
      · rw [zero_mul]
        positivity
    _ ≤ 2*exp (n*((w/2)^2/4)) := both_exp hp hv n
    _ = _ := by rw [mul_assoc,←exp_add]; congr 2; ring

theorem estimator (n : ℕ) (hn : 0<n) (q t : ℝ) (hq : q=1 ∨ q= -1) (j : ℕ) :
    (n:ℝ) * |4*q*((j:ℝ)/n-1/2)-t| /4=|(j:ℝ)-n*prob q t| := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [← abs_of_pos hn',← abs_mul,←abs_of_pos (show (0:ℝ)<4 by norm_num),←abs_div]
  simp only [abs_of_pos hn', abs_of_pos (show (0:ℝ)<4 by norm_num)]
  rcases hq with rfl|rfl
  · congr 1; unfold prob; field_simp; ring
  · conv_rhs => rw [←abs_neg]
    congr 1; unfold prob; field_simp; ring

/- Direct Hellinger estimate for the whole transcript. -/
def rootB (n : ℕ) (p : ℝ) (j : ℕ) := (√p)^j * (√(1-p))^(n-j) * √(n.choose j : ℝ)
def aff (p y : ℝ) := √p*√y + √(1-p)*√(1-y)

theorem root_sq {p : ℝ} (hp : p∈Icc (0:ℝ) 1) (n j : ℕ) :
    (rootB n p j)^2 = B n p j := by
  unfold rootB B word
  rw [mul_pow,mul_pow,pow_right_comm (√p),pow_right_comm (√(1-p)),
    sq_sqrt hp.1,sq_sqrt (sub_nonneg.mpr hp.2),sq_sqrt (by positivity)]

theorem root_mass {p : ℝ} (hp : p∈Icc (0:ℝ) 1) (n : ℕ) :
    (∑ j ∈ row n,(rootB n p j)^2) = 1 := by
  simp only [root_sq hp,kernel_mass]

theorem affinity (p y : ℝ) (n : ℕ) :
    (∑ j ∈ row n, rootB n p j * rootB n y j) = (aff p y)^n := by
  unfold aff row
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  unfold rootB
  rw [show (n.choose j:ℝ)=(√(n.choose j:ℝ))^2 from
      (sq_sqrt (by positivity)).symm]
  simp only [mul_pow, sqrt_sq (sqrt_nonneg _)]
  ring

theorem root_lipschitz {p y : ℝ} (hp : 1/4≤p) (hy : 1/4≤y) :
    (√p-√y)^2 ≤ (p-y)^2 := by
  have h₁ : 1/2≤√p := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₂ : 1/2≤√y := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₃ : 1 ≤ (√p+√y)^2 := by nlinarith
  have h : (√p-√y)*(√p+√y)=p-y := by
    linarith only [sq_sqrt (show 0≤p by linarith),sq_sqrt (show 0≤y by linarith)]
  rw [← h,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) h₃

theorem aff_defect {p y : ℝ} (hp : p∈Icc (1/4:ℝ) (3/4)) (hy : y∈Icc (1/4:ℝ) (3/4)) :
    1-aff p y ≤ (p-y)^2 ∧ aff p y ≤ 1 := by
  have h₁ := root_lipschitz hp.1 hy.1
  have h₂ := root_lipschitz (show 1/4≤1-p by linarith [hp.2])
    (show 1/4≤1-y by linarith [hy.2])
  have eq : 2*(1-aff p y)=(√p-√y)^2+(√(1-p)-√(1-y))^2 := by
    unfold aff
    linarith only [sq_sqrt (show 0≤p by linarith [hp.1]),sq_sqrt (show 0≤y by linarith [hy.1]),
      sq_sqrt (show 0≤1-p by linarith [hp.2]),sq_sqrt (show 0≤1-y by linarith [hy.2])]
  exact ⟨by linarith only [h₁,h₂,eq],
      by linarith only [eq,sq_nonneg (√p-√y),sq_nonneg (√(1-p)-√(1-y))]⟩

theorem power_defect {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 1-a≤b) (ha' : a≤1) (n : ℕ) :
    1-a^n ≤ n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih ha,h,
      mul_le_mul_of_nonneg_left ha' (show (0:ℝ)≤n*b by positivity)]

theorem hellinger {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : (∑ i ∈ s,(a i)^2)=1) (hb : (∑ i ∈ s,(b i)^2)=1) :
    (∑ i ∈ s, |(a i)^2-(b i)^2|)^2 ≤ 8*(1-∑ i ∈ s,a i*b i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |a i-b i|) (fun i => |a i+b i|)
  have e (x y : ℝ) : (x-y)*(x+y)=x^2-y^2 := by ring
  simp only [sq_abs,←abs_mul,e,sub_sq,add_sq,
      mul_assoc (2:ℝ),Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ha,hb] at h
  nlinarith only [h,sq_nonneg (1-∑ i ∈ s,a i*b i)]

theorem transcript_sq {p y : ℝ} (hp : p∈Icc (1/4:ℝ) (3/4)) (hy : y∈Icc (1/4:ℝ) (3/4))
    (n : ℕ) : (∑ j ∈ row n, |B n p j-B n y j|)^2 ≤ 8*n*(p-y)^2 := by
  have hp' : p∈Icc (0:ℝ) 1 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hy' : y∈Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h := hellinger (row n) (rootB n p) (rootB n y) (root_mass hp' n) (root_mass hy' n)
  simp only [root_sq hp',root_sq hy',affinity] at h
  have l := aff_defect hp hy
  linarith only [h,power_defect (by unfold aff; positivity : 0≤aff p y)
    (sq_nonneg _) l.1 l.2 n]

theorem transcript_tv {q t u : ℝ} (hq : q=1 ∨ q= -1)
    (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) (n : ℕ) :
    (∑ j ∈ row n, |B n (prob q t) j-B n (prob q u) j|)/2 ≤ √(n:ℝ)*|t-u|/2 := by
  have h := transcript_sq (prob_range q t hq ht) (prob_range q u hq hu) n
  have e : (prob q t-prob q u)^2=(t-u)^2/16 := by
    rcases hq with rfl|rfl <;> unfold prob <;> ring
  rw [e] at h
  have hh : (√(n:ℝ)*|t-u|)^2=n*(t-u)^2 := by rw [mul_pow,sq_sqrt (by positivity),sq_abs]
  have v := sq_lt_sq₀ (show 0≤√(n:ℝ)*|t-u| by positivity)
      (show 0≤∑ j ∈ row n, |B n (prob q t) j-B n (prob q u) j| by positivity)
  by_contra! bad
  have hbad := v.mpr (by linarith)
  linarith only [hbad,hh,h,show 0≤(n:ℝ)*(t-u)^2 by positivity]

/- For a fixed q, A_j is the joint mass of the positive true label and count j,
   B_j the corresponding negative-label mass. No conditioning by the q mass. -/
section Dual
variable {ι : Type} (s : Finset ι) (A C : ι → ℝ) (p : ℝ)
def yes (d : ι → Bool) := ∑ i ∈ s, if d i then A i else 0
def disc := ∑ i ∈ s, |(1-p)*A i-p*C i|

theorem half_l1 (a c : ℝ) :
    (|a-p*(a+c)|+|c-(1-p)*(a+c)|)/2=|(1-p)*a-p*c| := by
  rw [show a-p*(a+c)=(1-p)*a-p*c by ring,
      show c-(1-p)*(a+c)= -((1-p)*a-p*c) by ring,abs_neg]
  ring

theorem one_side (d : ι → Bool) :
    (1-p)*(2*yes s A d-∑ i ∈ s,A i)-p*(2*yes s C d-∑ i ∈ s,C i) ≤ disc s A C p := by
  unfold yes disc
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : d i=true
  · rw [ite_eq_left h,ite_eq_left h]; linarith only [le_abs_self ((1-p)*A i-p*C i)]
  · rw [ite_eq_right h,ite_eq_right h]; linarith only [neg_le_abs ((1-p)*A i-p*C i)]

theorem all_sums (d : ι → Bool) :
    (∑ i ∈ s,C i)+(1-p)*(2*(yes s A d+yes s C d)-∑ i ∈ s,(A i+C i))-2*yes s C d ≤
      disc s A C p := by
  rw [Finset.sum_add_distrib]
  linarith only [one_side s A C p d]

theorem sparse_sign (d : ι → Bool) {m e : ℝ}
    (hp : p∈Icc (0:ℝ) 1)
    (ha : m≤∑ i ∈ s,A i) (hc : m≤∑ i ∈ s,C i)
    (he₁ : (∑ i ∈ s,A i)-yes s A d≤e) (he₂ : yes s C d≤e) :
    m-2*e ≤ disc s A C p := by
  have a : m-2*e ≤ 2*yes s A d-∑ i ∈ s,A i := by linarith only [ha,he₁]
  have b : m-2*e ≤ (∑ i ∈ s,C i)-2*yes s C d := by linarith only [hc,he₂]
  linarith only [one_side s A C p d,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left b hp.1]

theorem thick_sign (d : ι → Bool) {a η : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (he : 0≤η)
    (ha : (∑ i ∈ s,A i)=a) (hc : (∑ i ∈ s,C i)=1-a)
    (hw : 9/16≤a) (hy : a-1/64-η ≤ yes s A d+yes s C d)
    (hf : yes s C d ≤ η) :
    1-a-4*η ≤ disc s A C p := by
  have h : -2*η ≤ 2*(yes s A d+yes s C d)-∑ i ∈ s,(A i+C i) := by
    rw [Finset.sum_add_distrib,ha,hc]
    linarith only [hw,hy]
  linarith only [all_sums s A C p d,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.2),
    mul_nonneg hp.1 he,hf,hc]

theorem tilt_mix (A' C' : ι → ℝ) :
    disc s (fun i => A i+A' i) (fun i => C i+C' i) p ≤
    disc s A C p + disc s A' C' p := by
  unfold disc
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show (1-p)*(A i+A' i)-p*(C i+C' i) =
      ((1-p)*A i-p*C i)+((1-p)*A' i-p*C' i) by ring]
  exact abs_add_le _ _

theorem witness (b : ι → ℝ) {k : ℝ} (hb : ∀ i ∈ s, |b i|≤k) :
    (∑ i ∈ s, b i*((1-p)*A i-p*C i)) ≤ k*disc s A C p := by
  unfold disc
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb i hi) (abs_nonneg _)

/-- With a dominating comparator positive probability, cancellation is exact at every count. -/
theorem domination (h : ∀ i ∈ s,A i ≤ p*(A i+C i)) :
    disc s A C p = p*(∑ i ∈ s,(A i+C i))-∑ i ∈ s,A i := by
  unfold disc
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [abs_of_nonpos (by linarith only [h i hi] : (1-p)*A i-p*C i≤0)]
  ring
end Dual

def F (x : ℝ) := (315*x^2-210*x^4+126*x^6-45*x^8+7*x^10)/193
def m₀ : ℝ := (3/7+(3/4)*F (3/7))/2

theorem mass_constant : m₀ = 19586345889/62305969208 ∧ 2/7+1/64<m₀ := by
  norm_num [m₀,F]

theorem either_sign {a b : ℝ} (ha : a≤1) (hb : b≤1) (h : a+b=10/7) :
    (3/7≤a ∧ 3/7≤1-a) ∨ (3/7≤b ∧ 3/7≤1-b) ∨ (9/16<a ∧ 9/16<b) := by
  by_cases hl : a≤9/16
  · exact Or.inl ⟨by linarith, by linarith⟩
  by_cases hr : b≤9/16
  · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
  exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)

theorem light_threshold {e η : ℝ} (he : 0≤η) (h : m₀-2*(1/128+η)≤e) :
    2/7-4*η ≤ e := by linarith only [he,h,mass_constant.2]

theorem heavy_threshold {a b x y e η : ℝ} (h : a+b=10/7)
    (hx : 1-a-4*η≤x) (hy : 1-b-4*η≤y) (he : x+y≤2*e) :
    2/7-4*η ≤ e := by linarith only [h,hx,hy,he]

theorem threshold_aggregate (a b c d δ : ℝ) (h : a+b=1) (hw : c+d=5/7) :
    ((1-δ)*a-c)+((1-δ)*b-d) = 2/7-δ := by
  linarith only [h,hw,congrArg (fun u => δ*u) h]

theorem tolerance_scale (R T : ℝ) (hr : 0<R) :
    -(T*(1/(256*R))^2)/16 = -T/(1048576*R^2) := by
  field_simp; ring

/- Record n previous signs in order. Independently conditioned draws are shared
   through the same residual, not obtained by refreshing the latent residual. -/
def testMean (k : ℕ) (x : ℝ) := x^k/2

theorem parity_loss (x : ℝ) (n : ℕ) :
    (testMean 1 x)^(n+1) = (1/2:ℝ)^n * testMean (n+1) x := by
  unfold testMean
  rw [pow_one,div_pow,pow_succ (2:ℝ),div_pow,one_pow]
  ring

theorem parity_word (p : ℝ) (n : ℕ) :
    (∑ j ∈ row n, B n p j * (-1:ℝ)^(n-j)) = (2*p-1)^n := by
  conv_rhs => rw [show 2*p-1=p+ (-(1-p)) by ring,add_pow]
  apply Finset.sum_congr rfl
  intro j _
  unfold B word
  conv_rhs => rw [neg_pow]
  ring

theorem normalize_count (n : ℕ) :
    (∑ j ∈ row n,(n.choose j:ℝ)) = 2^n := by
  simpa only [one_pow,mul_one,one_mul,row,show (1:ℝ)+1=2 by norm_num] using (add_pow (1:ℝ) 1 n).symm

theorem parity_split (n j : ℕ) (d : ℝ) :
    |(n.choose j : ℝ) * ((-1:ℝ)^(n-j) * d)| = (n.choose j:ℝ)*|d| := by
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg
    (by positivity : (0:ℝ) ≤ (n.choose j:ℝ))]

theorem prefix_defect (n : ℕ) (d : ℝ) :
    (∑ j ∈ row (n+1), |((n+1).choose j:ℝ) *
      ((-1:ℝ)^(n+1-j) * (d/4^(n+1)))|) =
    (1/2:ℝ)^n*(|d/4|+|-(d/4)|) := by
  simp only [parity_split,← Finset.sum_mul,normalize_count,abs_neg,abs_div,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  rw [show (4:ℝ)^(n+1)=((2:ℝ)^(n+1))^2 by rw [pow_right_comm]; norm_num,
    pow_succ,div_pow,one_pow]
  field_simp; ring

theorem fresh_vs_repeated (m₁ m₂ : ℝ) :
    (1/4+m₁/4+m₂/16)-(1/2+m₁/4)^2=(m₂-m₁^2)/16 := by ring

/- A coarse-to-fine regime when the reference table is free. -/

theorem tilt_floor {g u d : ℝ} (h : g≤u) (hd : d≤1) :
    (1+3/4*g)*d ≥ (1+3/4*g)+(1+3/4*u)*(d-1) := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd)]

theorem tilt_tail {g u d : ℝ} (h : u≤g) (hd : 0≤d) :
    (1+3/4*g)*d ≥ (1+3/4*u)*d := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) hd]

theorem hole_maps (x : ℝ) (h : x∈Icc (0:ℝ) 1) :
    x/7∈Icc (0:ℝ) (1/7) ∧ (6+x)/7∈Icc (6/7:ℝ) 1 ∧ x/7≤x ∧ x≤(6+x)/7 := by
  have hl := h.1
  have hu := h.2
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem log_quadratic {p y : ℝ} (hp : 1/4≤p) (hy : 1/4≤y) :
    (y-p)/p - 16*(y-p)^2 ≤ log y-log p := by
  have hp₀ : 0<p := by linarith
  have hy₀ : 0<y := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp₀ hy₀)
  rw [log_div hp₀.ne' hy₀.ne'] at h
  have hl : 1≤16*p*y := by
    linarith only [mul_le_mul hp hy (by norm_num) hp₀.le]
  have hh : (y-p)/p - 16*(y-p)^2 ≤ 1-p/y := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (y-p))]
  linarith only [h,hh]

def logLike (p : ℝ) (i j : ℕ) := i*log p + j*log (1-p)

theorem log_shift {p y : ℝ} (i j : ℕ) (hp : p∈Icc (1/4:ℝ) (3/4))
    (hy : y∈Icc (1/4:ℝ) (3/4))
    (h : 0≤(y-p)*((i:ℝ)/p-(j:ℝ)/(1-p))) :
    logLike p i j-((i:ℝ)+j)*(4*(y-p))^2 ≤ logLike y i j := by
  have h₁ := mul_le_mul_of_nonneg_left (log_quadratic hp.1 hy.1) (Nat.cast_nonneg (α:=ℝ) i)
  have h₂ := mul_le_mul_of_nonneg_left (log_quadratic
    (by linarith [hp.2] : 1/4≤1-p)
    (by linarith [hy.2] : 1/4≤1-y)) (Nat.cast_nonneg (α:=ℝ) j)
  rw [show 1-y-(1-p)= -(y-p) by ring,neg_div,neg_sq] at h₂
  rw [mul_sub,←mul_div_assoc,←mul_div_assoc,mul_comm _ (i:ℝ),mul_comm _ (j:ℝ),
      mul_div_assoc,mul_div_assoc] at h
  unfold logLike
  linarith only [h,h₁,h₂]

theorem like_as_exp {p : ℝ} (hp : p∈Icc (1/4:ℝ) (3/4)) (i j : ℕ) :
    exp (logLike p i j)=p^i*(1-p)^j := by
  unfold logLike
  rw [exp_add,exp_nat_mul,exp_nat_mul,exp_log (by linarith [hp.1] : 0<p),
    exp_log (by linarith [hp.2] : 0<1-p)]

theorem likelihood_shift {p y : ℝ} (i j : ℕ) (hp : p∈Icc (1/4:ℝ) (3/4))
    (hy : y∈Icc (1/4:ℝ) (3/4))
    (h : 0≤(y-p)*((i:ℝ)/p-(j:ℝ)/(1-p))) :
    p^i*(1-p)^j*exp (-((i:ℝ)+j)*(4*(y-p))^2) ≤ y^i*(1-y)^j := by
  have l := exp_le_exp.mpr (log_shift i j hp hy h)
  rw [sub_eq_add_neg,←neg_mul,exp_add,like_as_exp hp,like_as_exp hy] at l
  exact l

theorem density_ratio {a b : ℝ} (ha : a≤385/386) (hb : 1/386≤b) : a/385 ≤ b := by
  linarith only [ha,hb]

theorem hole_ratio {a b v w c : ℝ} (ha : a/385≤b) (hb : 0≤b)
    (hv : 0≤v) (hc : 0≤c) (hl : v*c≤w) :
    (c/2695)*(a*v) ≤ (1/7)*b*w := by
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hv hc),
    mul_le_mul_of_nonneg_left hl hb]

theorem hole_domination {a b δ : ℝ} (h : δ*(a+b)≤b) : a≤(1-δ)*(a+b) := by linarith only [h]
/- Bounds used in the two-parameter inversion argument. -/
theorem signed_interior {a b p ε : ℝ} (ha : a≤b) (hb : b≤1)
    (h : a+b=10/7) (he : ε≤1/56) (hm : |p-a|≤2*ε) :
    p∈Icc (1/4:ℝ) (3/4) := by
  rw [abs_le] at hm
  exact ⟨by linarith [hm.1],by linarith [hm.2]⟩

theorem signed_joukowski {s t u : ℝ} (h : 1+s^2+t^2≠0)
    (hu : u=2*t/(1+s^2+t^2)) :
    s^2+(t+1)^2=(1+s^2+t^2)*(1+u) ∧ s^2+(t-1)^2=(1+s^2+t^2)*(1-u) := by
  rw [hu]; constructor <;> field_simp <;> ring

theorem gauss_completion {n k u : ℝ} (hn : 0<n) (hk : k≤n/2) :
    -(n-k)*u^2/2+k*u ≤ -n*u^2/8+2*k^2/n := by
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [sq_nonneg (n*u-4*k),mul_le_mul_of_nonneg_left hk
    (show 0≤n*u^2 by positivity),show n*(2*k^2/n)=2*k^2 by field_simp]

theorem mode_mass {m v : ℝ} (hv : 1/2≤v) (hm : 0≤m) (h : 3/4≤(4*√v+1)*m) :
    1/8≤√v*m := by
  have h₁ : 1/2≤√v := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  linarith only [h,mul_le_mul_of_nonneg_right h₁ hm]

theorem cancel_width {a m v z : ℝ} (ha : 0≤a) (h₁ : 1/8≤√v*m)
    (h₂ : a*(√v*m)≤2*z) : a≤16*z := by
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,h₂]

theorem inverse_bound {L ε z : ℝ} (h : 1/8≤L) (hu : L≤16*exp z*(2*ε)) :
    exp (-z)/256≤ε := by
  rw [exp_neg,inv_eq_one_div]
  field_simp
  linarith only [h,hu]

theorem taylor_factor {a b : ℝ} (ha : 1/8 ≤ a) :
    √(a^2+b^2) ≤ a+4*b^2 := by
  rw [sqrt_le_iff]
  constructor
  · linarith [sq_nonneg b]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg b),sq_nonneg (b^2)]

theorem taylor_tail (n : ℕ) (hn : 1≤n) :
    (4/3)*exp (n*(1/8:ℝ))*(1/4:ℝ)^n ≤ (1/2:ℝ)^n := by
  rw [exp_nat_mul,mul_assoc,←mul_pow]
  have h : exp (1/8)*(1/4)≤(2/7:ℝ) := by
    linarith only [exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/8)
      (by norm_num)]
  have hl := pow_le_pow_left₀ (by positivity) h n
  have he : (2/7:ℝ)^n=(4/7:ℝ)^n * (1/2:ℝ)^n := by rw [←mul_pow]; norm_num
  have hx : (4/7:ℝ)^n ≤ 4/7 := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤4/7) (by norm_num) hn)
  rw [he] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ)≤(1/2:ℝ)^n),
    show 0<(1/2:ℝ)^n by positivity]
/- A separate sensitivity result when the comparator must also be risk-optimal. -/
def w (p y : ℝ) := p+(1-2*p)*y
def base (a p : ℝ) := a+p-2*a*p
def gap₁ (u v h : ℝ) := (3/7+2*h)*u+(3/7-2*h)*v-3/7
def gap₂ (u z h : ℝ) := (3/7+2*h)*u+(2*h-3/7)*z-2*h

theorem symmetric_base (d h : ℝ) :
    (base (5/7+d) (5/7+h)+base (5/7-d) (5/7-h))/2=20/49-2*d*h := by
  unfold base
  ring

theorem gap_affine_low (u v h : ℝ) :
    w (5/7-h) (1-v)-w (5/7+h) u = gap₁ u v h := by
  unfold w gap₁
  ring

theorem gap_affine_high (u z h : ℝ) :
    w (5/7-h) z-w (5/7+h) u = gap₂ u z h := by
  unfold w gap₂
  ring

theorem kink (u v : ℝ) (h : v<u) : gap₁ u v (3/14*(1-u-v)/(u-v))=0 := by
  have hp := sub_pos.mpr h
  unfold gap₁
  field_simp; ring

theorem knots :
    1/2<F (5/7) ∧ F (5/7)+F (2/7)<1 ∧ 1<F 1+F (4/7) ∧ F 1=1 := by
  norm_num [F]

theorem right_of_kink {u z h : ℝ} (hu : 1/2<u) (hs : 1<u+z) (hh : 3/14≤h) :
    0<gap₂ u z h := by
  unfold gap₂
  linarith only [hu,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs.le)]

theorem end_slopes {g b h : ℝ} (hg : g≤256/193) (hb : 0≤b) (hh : 3/14≤h) :
    -2*h+3/8*((3/7+2*h)*g-(2*h-3/7)*b)<0 := by
  linarith only [hh,mul_le_mul_of_nonneg_left hg (show 0≤3/7+2*h by linarith),
    mul_nonneg (show 0≤2*h-3/7 by linarith) hb]

theorem right_endpoints :
    20/49 < 20/49-2*(2/7)*(3/14)+3/8*gap₂ (F 1) (F (3/7)) (3/14) ∧
    20/49 < 20/49-2*(2/7)*(2/7)+3/8*gap₂ (F 1) (F (3/7)) (2/7) := by
  norm_num [F,gap₂]

theorem stationary_identity (A B a b d : ℝ) :
    (A-d*(a+b))*B-d*A*(a-b)=A*B-d*((a+b)*B+A*(a-b)) := by ring

theorem stationary_decay {A B a b g z d : ℝ} (hd : 0≤d) (hA : 0≤A) (hB : A<B)
    (ha : 0<a) (hb : 0≤b) (hg : 0≤g) (hz : 0≤z) :
    -2*(a+b)*B-d*((g+z)*B+A*(g-z)) < 0 := by
  have hl : 0<B := lt_of_le_of_lt hA hB
  have hh : 0≤(g+z)*B+A*(g-z) := by
    linarith only [mul_nonneg hg (add_nonneg hl.le hA),mul_nonneg hz (sub_nonneg.mpr hB.le)]
  linarith only [mul_pos (add_pos_of_pos_of_nonneg ha hb) hl,mul_nonneg hd hh]

/- A short interval of width λ/√T on either side of a switch.
   TV lost by coarsening an interior coin is twice its signed overlap. -/
theorem atom_overlap (a b p : ℝ) :
    (1-p)*a+p*b-|(1-p)*a-p*b|=2*min ((1-p)*a) (p*b) := by
  rcases le_total ((1-p)*a) (p*b) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem common_mass {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∑ i ∈ s,a i=1) (hb : ∑ i ∈ s,b i=1) :
    ∑ i ∈ s,min (a i) (b i) = 1-(∑ i ∈ s,|a i-b i|)/2 := by
  have h (x y : ℝ) : min x y=(x+y-|x-y|)/2 := by
    rcases le_total x y with hl|hr
    · rw [min_eq_left hl,abs_of_nonpos (sub_nonpos.mpr hl)]; ring
    rw [min_eq_right hr,abs_of_nonneg (sub_nonneg.mpr hr)]; ring
  simp only [h,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,ha,hb]
  ring

theorem overlap_binomial {q t u : ℝ} (hq : q=1 ∨ q= -1)
    (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) (n : ℕ) (hx : √(n:ℝ)*|t-u|≤1) :
    1/2≤∑ j ∈ row n,min (B n (prob q t) j) (B n (prob q u) j) := by
  rw [common_mass _ _ _ (kernel_mass _ _) (kernel_mass _ _)]
  linarith only [transcript_tv hq ht hu n,hx]

theorem symmetric_cost {p u v : ℝ} (hp : p∈Icc (1/5:ℝ) (4/5))
    (hu : 0≤u) (hv : 0≤v) :
    (1/5)*min u v ≤ min ((1-p)*u) (p*v) := by
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_right hp.2 hu,min_le_left u v]
  linarith only [mul_le_mul_of_nonneg_right hp.1 hv,min_le_right u v]

theorem patch_gain {w : ℝ} (hw : w∈Icc (0:ℝ) (1/16384)) :
    w/1930 - (3/8)*4*w^2 ≥ w/4096 := by
  linarith only [hw.1,mul_le_mul_of_nonneg_left hw.2 hw.1]

theorem patch_scale : (1/16384:ℝ)/4096 = 1/67108864 := by norm_num
end RepeatAudit
end
#print axioms RepeatAudit.prob_range
#print axioms RepeatAudit.kernel_nonneg
#print axioms RepeatAudit.kernel_mass
#print axioms RepeatAudit.count_tv
#print axioms RepeatAudit.product_mean
#print axioms RepeatAudit.bern_mgf
#print axioms RepeatAudit.exp_small
#print axioms RepeatAudit.bern_step
#print axioms RepeatAudit.bern_exp
#print axioms RepeatAudit.both_exp
#print axioms RepeatAudit.point_tail
#print axioms RepeatAudit.count_tail
#print axioms RepeatAudit.estimator
#print axioms RepeatAudit.root_sq
#print axioms RepeatAudit.root_mass
#print axioms RepeatAudit.affinity
#print axioms RepeatAudit.root_lipschitz
#print axioms RepeatAudit.aff_defect
#print axioms RepeatAudit.power_defect
#print axioms RepeatAudit.hellinger
#print axioms RepeatAudit.transcript_sq
#print axioms RepeatAudit.transcript_tv
#print axioms RepeatAudit.half_l1
#print axioms RepeatAudit.one_side
#print axioms RepeatAudit.all_sums
#print axioms RepeatAudit.sparse_sign
#print axioms RepeatAudit.thick_sign
#print axioms RepeatAudit.tilt_mix
#print axioms RepeatAudit.witness
#print axioms RepeatAudit.domination
#print axioms RepeatAudit.mass_constant
#print axioms RepeatAudit.either_sign
#print axioms RepeatAudit.light_threshold
#print axioms RepeatAudit.heavy_threshold
#print axioms RepeatAudit.threshold_aggregate
#print axioms RepeatAudit.tolerance_scale
#print axioms RepeatAudit.parity_loss
#print axioms RepeatAudit.parity_word
#print axioms RepeatAudit.normalize_count
#print axioms RepeatAudit.parity_split
#print axioms RepeatAudit.prefix_defect
#print axioms RepeatAudit.fresh_vs_repeated
#print axioms RepeatAudit.tilt_floor
#print axioms RepeatAudit.tilt_tail
#print axioms RepeatAudit.hole_maps
#print axioms RepeatAudit.log_quadratic
#print axioms RepeatAudit.log_shift
#print axioms RepeatAudit.like_as_exp
#print axioms RepeatAudit.likelihood_shift
#print axioms RepeatAudit.density_ratio
#print axioms RepeatAudit.hole_ratio
#print axioms RepeatAudit.hole_domination
#print axioms RepeatAudit.signed_interior
#print axioms RepeatAudit.signed_joukowski
#print axioms RepeatAudit.gauss_completion
#print axioms RepeatAudit.mode_mass
#print axioms RepeatAudit.cancel_width
#print axioms RepeatAudit.inverse_bound
#print axioms RepeatAudit.taylor_factor
#print axioms RepeatAudit.taylor_tail
#print axioms RepeatAudit.symmetric_base
#print axioms RepeatAudit.gap_affine_low
#print axioms RepeatAudit.gap_affine_high
#print axioms RepeatAudit.kink
#print axioms RepeatAudit.knots
#print axioms RepeatAudit.right_of_kink
#print axioms RepeatAudit.end_slopes
#print axioms RepeatAudit.right_endpoints
#print axioms RepeatAudit.stationary_identity
#print axioms RepeatAudit.stationary_decay
#print axioms RepeatAudit.atom_overlap
#print axioms RepeatAudit.common_mass
#print axioms RepeatAudit.overlap_binomial
#print axioms RepeatAudit.symmetric_cost
#print axioms RepeatAudit.patch_gain
#print axioms RepeatAudit.patch_scale
