import Scores

/-! Exact finite observation marginals. U,V are independent fair
targets; marginalizing either removes its receipt's beacon information. -/
namespace ChoiceBarrier
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {V E : Type} [Fintype V] [Nonempty V] [Fintype E] [Nonempty E]

def winU (p : Bool → ℚ) (a : Bool → Bool → Bool) : ℚ :=
  mean (fun d => mean (fun y => 2 * mean (fun u => bsc (p d) u y * one (a d y = u))))

def winV (p : ℚ) (a : Bool → Bool → Bool) : ℚ :=
  mean (fun d => mean (fun y : Bool => 2 * mean (fun v => bsc p v d * one (a d y = v))))

theorem reduce_U (p : Bool → ℚ) (q : ℚ) (a : Bool → Bool → Bool) :
    (∑ d : Bool, ∑ y : Bool, (mean fun v => bsc q v d) *
        (mean fun u => bsc (p d) u y * one (a d y = u))) = winU p a := by
  simp only [bsc_fair,Fintype.sum_bool]
  simp only [winU,mean_bool]
  ring

theorem reduce_V (p : Bool → ℚ) (q : ℚ) (a : Bool → Bool → Bool) :
    (∑ d : Bool, ∑ y : Bool, (mean fun u => bsc (p d) u y) *
        (mean fun v => bsc q v d * one (a d y = v))) = winV q a := by
  simp only [bsc_fair,Fintype.sum_bool]
  simp only [winV,mean_bool]
  ring

theorem winU_bound (p : Bool → ℚ) (h : ∀ d, 1/2 ≤ p d) (a : Bool → Bool → Bool) :
    winU p a ≤ mean p := by
  unfold winU
  apply mean_mono
  intro d
  calc
    _ ≤ mean (fun _ : Bool => p d) := by
      apply mean_mono
      intro y
      linarith only [best_cell (p d) (h d) y (a d y)]
    _ = _ := mean_const _

theorem winV_bound (p : ℚ) (h : 1/2 ≤ p) (a : Bool → Bool → Bool) : winV p a ≤ p := by
  unfold winV
  calc
    _ ≤ mean (fun _ : Bool => mean (fun _ : Bool => p)) := by
      apply mean_mono
      intro d
      apply mean_mono
      intro y
      linarith only [best_cell p h d (a d y)]
    _ = _ := by simp only [mean_const]

theorem winU_exact (p : Bool → ℚ) : winU p (fun _ y => y) = mean p := by
  unfold winU
  have hh (q : ℚ) : (mean fun y : Bool => 2 * (q/2)) = q := by rw [mean_const]; ring
  simp only [best_cell_exact,hh]

theorem winV_exact (p : ℚ) : winV p (fun d _ => d) = p := by
  simp only [winV,best_cell_exact,mean_const]
  ring

def post (z : Bool) (f : Bool → ℚ) : ℚ :=
  2 * mean (fun w => bsc (7/8) w z * f w)

theorem post_const (z : Bool) (x : ℚ) : post z (fun _ => x) = x := by
  unfold post
  have h : (mean fun w => bsc (7/8) w z * x) = x/2 := by
    simp only [mul_comm _ x,mean_mul,bsc_fair]
    ring
  rw [h]; ring

theorem post_add (z : Bool) (f h : Bool → ℚ) :
    post z (fun w => f w + h w) = post z f + post z h := by
  simp only [post,mul_add,mean_add]

theorem post_mul (z : Bool) (x : ℚ) (f : Bool → ℚ) :
    post z (fun w => x*f w) = x*post z f := by
  unfold post
  simp only [mul_left_comm _ x,mean_mul]

theorem post_mono (z : Bool) {f h : Bool → ℚ} (hh : ∀ w, f w ≤ h w) : post z f ≤ post z h := by
  unfold post
  apply mul_le_mul_of_nonneg_left (mean_mono fun w => ?_) (by norm_num)
  apply mul_le_mul_of_nonneg_left (hh w)
  unfold bsc
  split <;> norm_num

theorem post_hit (z r : Bool) : post z (fun w => one (r=w)) = routeProb r z := by
  unfold post routeProb
  rw [bias_from_noisy_beacon]
  ring

def vRate (w r : Bool) : ℚ := 5/8 + (1/4) * one (r=w)

def uRate (H w r b s : Bool) : ℚ := 1/2 + (1/8) * one (H = true ∧ r=w ∧ b=s)

theorem v_strict (w r : Bool) : 5/8 ≤ vRate w r ∧ vRate w r ≤ 7/8 := by
  unfold vRate
  constructor <;> linarith only [one_nonneg (r=w),one_le (r=w)]

theorem u_strict (H w r b s : Bool) : 1/2 ≤ uRate H w r b s ∧ uRate H w r b s ≤ 5/8 := by
  unfold uRate
  constructor <;> linarith only [one_nonneg (H = true ∧ r=w ∧ b=s),one_le (H = true ∧ r=w ∧ b=s)]

def lastPath (P : Plan V E) (x : V) (z : Bool) (j : E) (d y : Bool) :=
  P.last (P.second (P.first x z) j d) y

def rateAt (P : Plan V E) (H w s : Bool) (x : V) (z : Bool) (j : E) (d : Bool) :=
  uRate H w (P.first x z).1 (P.second (P.first x z) j d).1 s

def routeV (P : Plan V E) (w : Bool) (x : V) (z : Bool) :=
  vRate w (P.first x z).1

def scoreU (P : Plan V E) (e : E) (s z : Bool) (x : V) : ℚ :=
  post z (fun w =>
    (3/4)*winU (rateAt P true w s x z e) (fun d y => (lastPath P x z e d y).1) +
    (1/4)*mean (fun j => winU (rateAt P false w s x z j) (fun d y => (lastPath P x z j d y).1)))

def scoreV (P : Plan V E) (e : E) (_ z : Bool) (x : V) : ℚ :=
  post z (fun w =>
    (3/4)*winV (routeV P w x z) (fun d y => (lastPath P x z e d y).2) +
    (1/4)*mean (fun j => winV (routeV P w x z) (fun d y => (lastPath P x z j d y).2)))

def honestEnd (P : Plan V E) : Prop :=
  ∀ x z j d y, lastPath P x z j d y = (y,d)

theorem rate_mean (P : Plan V E) (H w s : Bool) (x : V) (z : Bool) (j : E) :
    mean (rateAt P H w s x z j) =
      1/2 + (1/8)*one (H = true)*one ((P.first x z).1=w)*hitSide P j s z x := by
  have hh (d : Bool) : rateAt P H w s x z j d =
      1/2 + ((1/8)*one (H = true)*one ((P.first x z).1=w))*
         one ((P.second (P.first x z) j d).1 = s) := by
    unfold rateAt uRate one
    split <;> split <;> split <;> split <;> simp_all
  change mean (fun d => rateAt P H w s x z j d) = _
  simp only [hh,mean_add,mean_const,mean_mul,hitSide]

theorem winU_mix (P : Plan V E) (e : E) (s z : Bool) (x : V) :
    post z (fun w => (3/4)*mean (rateAt P true w s x z e) +
      (1/4)*mean (fun j => mean (rateAt P false w s x z j))) =
    1/2+(3/32)*hitBoth P e s z x := by
  have a (w : Bool) : mean (rateAt P true w s x z e) =
      1/2 + ((1/8)*hitSide P e s z x) * one ((P.first x z).1=w) := by
    rw [rate_mean,show one (true = true) = 1 by norm_num [one]]
    ring
  have b (w : Bool) (j : E) : mean (rateAt P false w s x z j) = 1/2 := by
    rw [rate_mean,show one (false = true) = 0 by norm_num [one]]
    ring
  simp only [a,b,mul_add,mean_const,post_add,post_const,post_mul,post_hit,hitBoth]
  ring

theorem scoreU_law (P : Plan V E) (e : E) (s z : Bool) (x : V)
    (H : ∀ (h w : Bool) (j : E),
      winU (rateAt P h w s x z j) (fun d y => (lastPath P x z j d y).1) ≤
        mean (rateAt P h w s x z j)) :
    scoreU P e s z x ≤ 1/2+(3/32)*hitBoth P e s z x := by
  unfold scoreU
  rw [←winU_mix P e s z x]
  apply post_mono
  intro w
  exact add_le_add (mul_le_mul_of_nonneg_left (H true w e) (by norm_num))
    (mul_le_mul_of_nonneg_left (mean_mono (H false w)) (by norm_num))

theorem scoreU_bound (P : Plan V E) (e : E) (s z : Bool) (x : V) :
    scoreU P e s z x ≤ 1/2+(3/32)*hitBoth P e s z x :=
  scoreU_law P e s z x (fun h w j => winU_bound _ (fun d => (u_strict _ _ _ _ _).1) _)

theorem scoreU_attain (P : Plan V E) (h : honestEnd P) (e : E) (s z : Bool) (x : V) :
    scoreU P e s z x = 1/2+(3/32)*hitBoth P e s z x := by
  have he : ∀ x z j d y, lastPath P x z j d y = (y,d) := h
  simp only [scoreU,he,winU_exact,winU_mix]

theorem route_law (P : Plan V E) (e : E) (s z : Bool) (x : V) :
    post z (fun w => routeV P w x z) = 27/32-(3/16)*bad P e s z x := by
  simp only [routeV,vRate,post_add,post_const,post_mul,post_hit]
  unfold routeProb bsc bad
  by_cases hh : (P.first x z).1 = z <;> norm_num [hh,one]

theorem scoreV_bound (P : Plan V E) (e : E) (s z : Bool) (x : V) :
    scoreV P e s z x ≤ 27/32-(3/16)*bad P e s z x := by
  unfold scoreV
  rw [←route_law P e s z x]
  apply post_mono
  intro w
  have hh (j : E) : winV (routeV P w x z) (fun d y => (lastPath P x z j d y).2) ≤
      routeV P w x z := by
    apply winV_bound
    change 1/2 ≤ vRate w (P.first x z).1
    linarith only [(v_strict w (P.first x z).1).1]
  have hv := mean_mono (hh : ∀ j, _)
  rw [mean_const] at hv
  linarith only [hh e,hv]

theorem scoreV_attain (P : Plan V E) (h : honestEnd P) (e : E) (s z : Bool) (x : V) :
    scoreV P e s z x = 27/32-(3/16)*bad P e s z x := by
  have he : ∀ x z j d y, lastPath P x z j d y = (y,d) := h
  have eq (w : Bool) :
    (3/4:ℚ)*routeV P w x z + (1/4)*routeV P w x z = routeV P w x z := by ring
  simp only [scoreV,he,winV_exact,mean_const,eq]
  exact route_law P e s z x

def excessU (g : Endpoints V E) (P : Plan V E) := (1171/2048:ℚ) - Exposure g (scoreU P)
def excessV (g : Endpoints V E) (P : Plan V E) := (27/32:ℚ) - Exposure g (scoreV P)

theorem physical_exchange (g : Endpoints V E) (P : Plan V E) (k : ℚ)
    (cap : ∀ c : V → Bool, cut g c ≤ k) :
    tariff*(1-k) ≤ excessU g P + excessV g P/16 := by
  have hu := exposure_mono g (scoreU_bound P)
  have hv := exposure_mono g (scoreV_bound P)
  have hb := exchange g P k cap
  rw [exposure_add,exposure_const,exposure_mul] at hu
  rw [exposure_sub,exposure_const,exposure_mul] at hv
  unfold excessU excessV lossU lossV at *
  linarith only [hu,hv,hb]

theorem physical_attained (g : Endpoints V E) (c : V → Bool) :
    excessU g (compiler g c) = tariff*(1-cut g c) ∧ excessV g (compiler g c) = 0 := by
  have h : honestEnd (compiler g c) := fun _ _ _ _ _ => rfl
  have hu := funext fun e => funext fun s => funext fun z => funext fun x =>
    scoreU_attain (compiler g c) h e s z x
  have hv := funext fun e => funext fun s => funext fun z => funext fun x =>
    scoreV_attain (compiler g c) h e s z x
  constructor
  · rw [excessU,hu,exposure_add,exposure_const,exposure_mul]
    have ha := (attained g c).1
    unfold lossU at ha
    linarith only [ha]
  rw [excessV,hv,exposure_sub,exposure_const,exposure_mul]
  have ha := (attained g c).2
  unfold lossV at ha
  linarith only [ha]

end ChoiceBarrier
