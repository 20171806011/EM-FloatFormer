import Receipts

noncomputable section
namespace Hard

def mean (q : ℝ) := (2*h+q)/3
def sss := (2*ss h + ss w)/3
def ll (q : ℝ) := (2*follow h q + follow q q)/3
def ssl (q : ℝ) := (2*ss h + ss q)/3

/-- The first report has already been obtained here. -/
def start (x q : ℝ) := (2*min (ss h) (follow h q) + min (ss x) (follow x q))/3

/-- Both LL and SSS are available, SSL is not. -/
def pre (q : ℝ) := min sss (ll q)
def fb (q : ℝ) := min (start w q) (ll q)
def target (q : ℝ) := (2*(143/4608) + mean q)/3

theorem strong_short {q : ℝ} (a : h ≤ q) (b : q ≤ w) :
    min (ss h) (follow h q) = ss h :=
  min_eq_left (by linarith [after_long (le_refl h) a b])

theorem long_policy {q : ℝ} (a : h ≤ q) (b : q ≤ w) :
    start q q = ssl q ∧ ssl q < ll q := by
  unfold start ssl ll
  rw [strong_short a b,min_eq_left (show ss q ≤ follow q q by
    linarith [after_long a (le_refl q) b])]
  exact ⟨rfl,by linarith [after_long a (le_refl q) b,after_long (le_refl h) a b]⟩

theorem mean_row {q : ℝ} (a : h ≤ q) (b : q ≤ cut) : follow w q = mean q := by
  unfold follow mean
  rw [two_weak a b,two_weak (le_refl h) (by norm_num [h,cut])]

theorem ll_small {q : ℝ} (a : h ≤ q) (b : q ≤ cut) :
    ll q = mean q * (mean q + 2)/3 := by
  have c : h ≤ cut := by norm_num [h,cut]
  unfold ll follow mean
  rw [two_close (le_refl h) c (le_refl h) c,two_close (le_refl h) c a b,
    two_close a b (le_refl h) c,two_close a b a b]
  ring

theorem beats_ll {q : ℝ} (a : h ≤ q) (b : q ≤ cut) :
    target q + 5/3456 ≤ ll q := by
  rw [ll_small a b]
  have z : 1/16 ≤ mean q := by unfold mean; unfold h at *; linarith
  unfold target
  nlinarith [mul_nonneg (sub_nonneg.mpr z) (by linarith : 0 ≤ mean q+1/16)]

theorem small_start {q : ℝ} (a : h ≤ q) (b : q ≤ cut) :
    start w q = target q ∧ sss-target q = (cut-q)/9 := by
  have r : q ≤ w := b.trans (by norm_num [cut,w])
  unfold start sss target
  rw [strong_short a r,mean_row a b,short_rows.1,short_rows.2.1,
    min_eq_right (by unfold mean h; unfold cut at b; linarith : mean q ≤ 121/1536)]
  unfold mean h cut
  constructor <;> ring

theorem low_phase {q : ℝ} (a : h ≤ q) (b : q ≤ cut) :
    fb q = target q ∧
    pre q - fb q =
      min ((cut-q)/9) ((mean q*mean q + mean q - 143/2304)/3) := by
  obtain ⟨r,s⟩ := small_start a b
  have z : fb q = target q := by
    unfold fb
    rw [r,min_eq_left (show target q ≤ ll q by linarith [beats_ll a b])]
  refine ⟨z,?_⟩
  rw [z,pre,← min_sub_sub_right,s,ll_small a b]
  unfold target
  congr 1
  ring

theorem high_phase {q : ℝ} (a : cut ≤ q) (b : q ≤ w) :
    start w q = sss ∧ pre q = fb q := by
  have l : h ≤ q := (by norm_num [h,cut] : h ≤ cut).trans a
  have f : ss w ≤ follow w q := by
    rw [short_rows.2.1,follow,two_weak (le_refl h) (by norm_num [h,cut])]
    have g := two_weak_bound a b
    unfold cut at g
    unfold h
    linarith
  have eq : start w q = sss := by
    unfold start sss
    rw [strong_short l b,min_eq_left f]
  exact ⟨eq,by rw [pre,fb,eq]⟩

theorem gap_iff {q : ℝ} (a : h ≤ q) (b : q ≤ w) : fb q < pre q ↔ q < cut := by
  by_cases p : q < cut
  · have z := (low_phase a p.le).1
    have r := (small_start a p.le).2
    rw [z,pre]
    exact iff_of_true (lt_min (by linarith) (by linarith [beats_ll a p.le])) p
  rw [← (high_phase (le_of_not_gt p) b).2]
  exact iff_of_false (lt_irrefl _) p

theorem at_star :
    sss = 649/13824 ∧ ll star = 1393/27648 ∧ ssl star = 175/5184 ∧
    pre star = 649/13824 ∧ fb star = 311/6912 ∧ pre star - fb star = 1/512 := by
  have l : h ≤ star := by norm_num [h,star]
  have u : star ≤ cut := by norm_num [star,cut]
  rw [(low_phase l u).1,pre,ll_small l u,ssl,sss,target,short_rows.1,
    short_rows.2.1,short_rows.2.2]
  norm_num [mean,h,star]

end Hard
#print axioms Hard.strong_short
#print axioms Hard.long_policy
#print axioms Hard.mean_row
#print axioms Hard.ll_small
#print axioms Hard.beats_ll
#print axioms Hard.small_start
#print axioms Hard.low_phase
#print axioms Hard.high_phase
#print axioms Hard.gap_iff
#print axioms Hard.at_star
