import Coupled

/-! Uniform δ certificates for old-history contraction. Lists are newest first. -/
noncomputable section
namespace Margin

variable {A X Q : Type}

def run (F : A → X → X) (x : X) : List A → X
  | [] => x
  | a :: w => F a (run F x w)

theorem run_append (F : A → X → X) (x : X) (u v : List A) :
    run F x (u ++ v) = run F (run F x v) u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, run, ih]

theorem contract_power (F : A → X → X) (d : X → X → ℝ) {l : ℝ}
    (hl : 0 ≤ l) (hstep : ∀ a x y, d (F a x) (F a y) ≤ l * d x y)
    (u : List A) (x y : X) :
    d (run F x u) (run F y u) ≤ l^u.length * d x y := by
  induction u with
  | nil => simp [run]
  | cons a u ih =>
    refine (hstep _ _ _).trans ?_
    simpa only [List.length_cons,pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left ih hl

theorem same_suffix (F : A → X → X) (d : X → X → ℝ) {l D : ℝ}
    (hl : 0 ≤ l) (hstep : ∀ a x y, d (F a x) (F a y) ≤ l * d x y)
    (hd : ∀ x y, d x y ≤ D) (x : X) (u v v' : List A) :
    d (run F x (u ++ v)) (run F x (u ++ v')) ≤ D * l^u.length := by
  rw [run_append,run_append]
  rw [mul_comm D]
  exact (contract_power F d hl hstep u _ _).trans
    (mul_le_mul_of_nonneg_left (hd _ _) (pow_nonneg hl _))

theorem short_representative [Fintype Q] (step : A → Q → Q) (q : Q) (w : List A) :
    ∃ v : List A, v.length + 1 ≤ Fintype.card Q ∧ run step q v = run step q w := by
  let reachable (n : ℕ) : Prop :=
    ∃ v : List A, v.length = n ∧ run step q v = run step q w
  have hx : ∃ n, reachable n := ⟨w.length,w,rfl,rfl⟩
  classical
  obtain ⟨v,hv,he⟩ := Nat.find_spec hx
  use v
  refine ⟨?_,he⟩
  let f (i : Fin (v.length+1)) := run step q (v.drop i.val)
  suffices hinj : Function.Injective f by
    simpa using Fintype.card_le_of_injective f hinj
  intro i j h
  have horder : ∀ i j : Fin (v.length+1), i.val < j.val → f i = f j → False := by
    intro i j hij ht
    have hj : j.val ≤ v.length := by omega
    let u := v.take i.val ++ v.drop j.val
    have hu : run step q v = run step q u := by
      have heq := congrArg (fun t => run step t (v.take i.val)) ht
      simpa only [f,u,←run_append,List.take_append_drop] using heq
    have heu : reachable u.length := ⟨u,rfl,hu.symm.trans he⟩
    have hmin := Nat.find_min' hx heu
    simp only [u,List.length_append,List.length_take,List.length_drop,Nat.min_eq_left (show i.val ≤ v.length by omega)] at hmin
    omega
  by_contra hne
  have hneval : i.val ≠ j.val := fun hh => hne (Fin.ext hh)
  rcases lt_or_gt_of_ne hneval with hij | hji
  · exact horder i j hij h
  · exact horder j i hji h.symm

theorem suffix_replay [Fintype Q] (F : A → X → X) (d : X → X → ℝ)
    {l D : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D)
    (hstep : ∀ a x y, d (F a x) (F a y) ≤ l * d x y)
    (hd : ∀ x y, d x y ≤ D) (hr : ∀ x, d x x = 0) (x : X)
    (step : A → Q → Q) (q : Q) (n : ℕ) (w : List A) :
    ∃ v : List A, v.length + 1 ≤ n + Fintype.card Q ∧
      run step q v = run step q w ∧ d (run F x w) (run F x v) ≤ D*l^n := by
  have hq : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  by_cases hw : w.length ≤ n
  · exact ⟨w,by omega,rfl,by rw [hr]; positivity⟩
  let u := w.take n
  have hlen : u.length = n := by simp [u,Nat.min_eq_left (by omega : n ≤ w.length)]
  have hcut : u ++ w.drop n = w := List.take_append_drop _ _
  obtain ⟨t,ht,he⟩ := short_representative step q (w.drop n)
  refine ⟨u ++ t,?_,?_,?_⟩
  · rw [List.length_append,hlen]; omega
  · rw [run_append,he,←run_append,hcut]
  have h := same_suffix F d hl hstep hd x u (w.drop n) t
  rw [hcut,hlen] at h
  exact h

theorem finite_window [Fintype Q] (F : A → X → X) (d : X → X → ℝ)
    {l D H e : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hstep : ∀ a x y, d (F a x) (F a y) ≤ l * d x y)
    (hd : ∀ x y, d x y ≤ D) (hr : ∀ x, d x x = 0) (x : X)
    (step : A → Q → Q) (q : Q) (R : Q → X → ℝ)
    (hR : ∀ p x y, R p x ≤ R p y + H * d x y) (n : ℕ)
    (hfinite : ∀ v : List A, v.length+1 ≤ n + Fintype.card Q →
      R (run step q v) (run F x v) ≤ e) :
    ∀ w, R (run step q w) (run F x w) ≤ e + H*D*l^n := by
  intro w
  obtain ⟨v,hv,he,hh⟩ := suffix_replay F d hl hD hstep hd hr x step q n w
  calc
    R (run step q w) (run F x w) ≤ R (run step q w) (run F x v) + H*d (run F x w) (run F x v) :=
      hR _ _ _
    _ ≤ e + H*(D*l^n) := by rw [←he]; exact add_le_add (hfinite _ hv) (mul_le_mul_of_nonneg_left hh hH)
    _ = _ := by ring

theorem suffix_choice (F : A → X → X) (d : X → X → ℝ)
    {l D H e : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hstep : ∀ a x y, d (F a x) (F a y) ≤ l * d x y)
    (hd : ∀ x y, d x y ≤ D) (x : X)
    (R : Q → X → ℝ) (choose : List A → Q)
    (hR : ∀ p x y, R p x ≤ R p y + H * d x y) (n : ℕ)
    (hfinite : ∀ v : List A, v.length ≤ n → R (choose v) (run F x v) ≤ e) :
    ∀ w, R (choose (w.take n)) (run F x w) ≤ e + H*D*l^n := by
  intro w
  have hf := hfinite (w.take n) (by simp)
  by_cases h : w.length ≤ n
  · rw [List.take_of_length_le h] at hf ⊢
    have hz : 0 ≤ H*D*l^n := by positivity
    linarith only [hf,hz]
  have hlen : (w.take n).length = n := by simp [Nat.min_eq_left (show n ≤ w.length by omega)]
  have hdw := same_suffix F d hl hstep hd x (w.take n) (w.drop n) []
  rw [List.take_append_drop,List.append_nil,hlen] at hdw
  have hh := hR (choose (w.take n)) (run F x w) (run F x (w.take n))
  rw [mul_assoc]
  linarith only [hh,hf,mul_le_mul_of_nonneg_left hdw hH]

theorem quantum_error (F : A → X → X) (snap : X → X) (d : X → X → ℝ)
    {l h c : ℝ} (hl : 0 ≤ l) (hs : ∀ a x y, d (F a x) (F a y) ≤ l*d x y)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (hsnap : ∀ x, d x (snap x) ≤ h) (hc : h + l*c ≤ c)
    {x q : X} (hi : d x q ≤ c) :
    ∀ w, d (run F x w) (run (fun a x => snap (F a x)) q w) ≤ c := by
  intro w
  induction w with
  | nil => exact hi
  | cons a w ih =>
    simp only [run]
    exact (htriangle _ (F a (run (fun a x => snap (F a x)) q w)) _).trans
      (by linarith only [hs a (run F x w) (run (fun a x => snap (F a x)) q w),
        mul_le_mul_of_nonneg_left ih hl,hsnap (F a (run (fun a x => snap (F a x)) q w)),hc])

theorem stable_improvement {h l : ℝ} (hl : l < 1) :
    h + l*(h/(1-l)) = h/(1-l) := by
  field_simp [show 1-l ≠ 0 by linarith only [hl]]
  ring

theorem closed_sound {v low high t : ℝ} (hl : low ≤ v) (hh : v ≤ high) :
    (high ≤ t → v ≤ t) ∧ (t < low → t < v) :=
  ⟨fun h => hh.trans h,fun h => h.trans_le hl⟩

theorem strict_sound {v low high t : ℝ} (hl : low ≤ v) (hh : v ≤ high) :
    (high < t → v < t) ∧ (t ≤ low → t ≤ v) :=
  ⟨fun h => hh.trans_lt h,fun h => h.trans hl⟩

theorem promise_certificate {v low high t δ : ℝ} (hl : low ≤ v) (hh : v ≤ high)
    (hw : high-low < δ) :
    (v ≤ t-δ → high < t) ∧ (t+δ ≤ v → t < low) := by
  constructor <;> intro h <;> linarith only [hl,hh,hw,h]

theorem numeric_bracket {v v₀ report η tail : ℝ} (hl : v₀ ≤ v)
    (hh : v ≤ v₀+tail) (ha : |report-v₀| ≤ η) :
    report-η ≤ v ∧ v ≤ report+η+tail ∧ (report+η+tail)-(report-η) = tail+2*η := by
  rw [abs_le] at ha
  exact ⟨by linarith only [hl,ha.2],by linarith only [hh,ha.1],by ring⟩

end Margin
