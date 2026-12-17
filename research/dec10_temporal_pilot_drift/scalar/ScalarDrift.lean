import Std

namespace ScalarDrift

def dist (x y : Int) : Int := max (x-y) (y-x)
def gapOk (eta D : Int) (a : Int → Int) (times : List Int) : Prop :=
  ∀ x ∈ times, ∀ y ∈ times, a x-a y ≤ 2*eta+D*dist x y

def lip (D : Int) (f : Int → Int) : Prop :=
  ∀ x y, f x-f y ≤ D*dist x y

theorem dist_nonneg (x y : Int) : 0 ≤ dist x y := by
  dsimp [dist]; simp only [Int.max_def]; split <;> omega
theorem dist_symm (x y : Int) : dist x y = dist y x := by
  simp only [dist]; exact Int.max_comm _ _
theorem dist_diag (x : Int) : dist x x = 0 := by simp [dist]
theorem dist_triangle (x y z : Int) : dist x z ≤ dist x y+dist y z := by
  simp only [dist, Int.max_def]; repeat split <;> omega
theorem dist_le_total (x y : Int) : x-y ≤ dist x 0+dist y 0 := by
  simp only [dist, Int.max_def]; repeat split <;> omega

def cone (eta D : Int) (a : Int → Int) (u : Int) : Int → Int :=
  fun t => a u-eta-D*dist u t

theorem cone_lip (eta D : Int) (a : Int → Int) (u : Int) (hD : 0 ≤ D) :
    lip D (cone eta D a u) := by
  intro x y
  have h := dist_triangle u x y
  have hh := Int.mul_le_mul_of_nonneg_left h hD
  simp only [Int.mul_add] at hh
  dsimp [cone]
  omega

theorem max_lip (D : Int) (f g : Int → Int) (hf : lip D f) (hg : lip D g) :
    lip D (fun t => max (f t) (g t)) := by
  intro x y
  have ff := hf x y
  have gg := hg x y
  simp only [Int.max_def]
  repeat split <;> omega

def envelope (eta D : Int) (a : Int → Int) (u0 : Int) : List Int → Int → Int
  | [] => cone eta D a u0
  | u :: us => fun t => max (cone eta D a u t) (envelope eta D a u0 us t)

theorem envelope_lip (eta D : Int) (a : Int → Int) (u0 : Int) (times : List Int)
    (hD : 0 ≤ D) : lip D (envelope eta D a u0 times) := by
  induction times with
  | nil => exact cone_lip _ _ _ _ hD
  | cons u us ih => exact max_lip _ _ _ (cone_lip _ _ _ _ hD) ih

theorem envelope_majorizes (eta D : Int) (a : Int → Int) (u0 : Int) (times : List Int)
    (t : Int) (ht : t ∈ times) : a t-eta ≤ envelope eta D a u0 times t := by
  induction times with
  | nil => simp at ht
  | cons u us ih =>
    rcases List.mem_cons.mp ht with rfl | hm
    · simp only [envelope, cone, dist_diag, Int.mul_zero, Int.sub_zero]
      exact Int.le_max_left _ _
    · exact Int.le_trans (ih hm) (Int.le_max_right _ _)

theorem envelope_minorizes (eta D : Int) (a : Int → Int) (u0 t : Int)
    (times : List Int) (h0 : cone eta D a u0 t ≤ a t+eta)
    (h : ∀ u ∈ times, cone eta D a u t ≤ a t+eta) :
    envelope eta D a u0 times t ≤ a t+eta := by
  induction times with
  | nil => exact h0
  | cons u us ih =>
    exact Int.max_le.mpr ⟨h u (by simp), ih (fun v hv => h v (by simp [hv]))⟩

theorem exists_lipschitz_center (eta D : Int) (a : Int → Int) (times : List Int)
    (hD : 0 ≤ D) (h : gapOk eta D a times) :
    ∃ d, lip D d ∧ ∀ t ∈ times, a t-eta ≤ d t ∧ d t ≤ a t+eta := by
  cases times with
  | nil =>
    refine ⟨fun _ => 0,?_,by simp⟩
    intro x y
    have hh := Int.mul_nonneg hD (dist_nonneg x y)
    change (0 : Int)-0 ≤ D*dist x y
    omega
  | cons u us =>
    refine ⟨envelope eta D a u (u::us),envelope_lip _ _ _ _ _ hD,?_⟩
    intro t ht
    refine ⟨envelope_majorizes _ _ _ _ _ _ ht, ?_⟩
    apply envelope_minorizes
    · have h0 := h u (by simp) t ht
      dsimp [cone]
      omega
    · intro v hv
      have h1 := h v hv t ht
      dsimp [cone]
      omega

theorem gap_necessary (eta D : Int) (a d : Int → Int) (times : List Int)
    (hl : lip D d) (h : ∀ t ∈ times, a t-eta ≤ d t ∧ d t ≤ a t+eta) :
    gapOk eta D a times := by
  intro x hx y hy
  have a1 := h x hx
  have a2 := h y hy
  have ll := hl x y
  omega

def cap (eta : Int) (x : Int) : Prop := -eta ≤ x ∧ x ≤ eta

/- Equivalence for general integer inputs in doubled observation units:
   physical observation intervals need not contain an integer midpoint at the
   original sampling unit. The signed one-bit theorem below needs no doubling. -/
theorem shared_reports_iff_scaled (eta D : Int) (g h : Int → Int) (times : List Int)
    (hD : 0 ≤ D) :
    (∃ bp bm ep em : Int → Int, lip (2*D) bp ∧ lip (2*D) bm ∧
      ∀ t ∈ times, cap (2*eta) (ep t) ∧ cap (2*eta) (em t) ∧
        2*g t+bp t+ep t=2*h t+bm t+em t) ↔
    gapOk (2*eta) (2*D) (fun t => g t-h t) times := by
  constructor
  · rintro ⟨bp,bm,ep,em,lp,lm,hh⟩
    intro x hx y hy
    obtain ⟨hex,hmx,hxmatch⟩ := hh x hx
    obtain ⟨hey,hmy,hymatch⟩ := hh y hy
    have h1 := lm x y
    have h2 := lp y x
    rw [dist_symm y x] at h2
    simp only [Int.mul_assoc] at h1 h2 ⊢
    simp only [cap] at hex hmx hey hmy
    omega
  · intro hh
    obtain ⟨w,hw,he⟩ := exists_lipschitz_center (2*eta) (2*D)
                            (fun t => g t-h t) times (by omega) hh
    refine ⟨fun t => -w t, w, fun t => w t-(g t-h t),
              fun t => (g t-h t)-w t,?_,hw,?_⟩
    · intro x y
      have h1 := hw y x
      change -w x -(-w y) ≤ 2*D*dist x y
      rw [dist_symm y x] at h1
      omega
    · intro t ht
      have h1 := he t ht
      simp only [cap]
      exact ⟨⟨by omega,by omega⟩, ⟨by omega,by omega⟩, by omega⟩

theorem one_sign_zero (eta D : Int) (a : Int → Int) (times : List Int)
    (hD : 0 ≤ D) (h : gapOk eta D a times) :
    ∃ bp bm ep em : Int → Int, lip D bp ∧ lip D bm ∧
      ∀ t ∈ times, cap eta (ep t) ∧ cap eta (em t) ∧
        a t+bp t+ep t=0 ∧ -a t+bm t+em t=0 := by
  obtain ⟨d,hd,hlo⟩ := exists_lipschitz_center eta D a times hD h
  refine ⟨fun t => -d t, d, fun t => d t-a t, fun t => a t-d t,?_,hd,?_⟩
  · intro x y
    have hh := hd y x
    change -d x -(-d y) ≤ D*dist x y
    rw [dist_symm y x] at hh
    omega
  · intro t ht
    have h := hlo t ht
    simp only [cap]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,by omega⟩

theorem energy_cap_sufficient (eta D : Int) (a : Int → Int) (times : List Int)
    (he : 0 ≤ eta) (hD : 0 ≤ D)
    (h : ∀ x ∈ times, ∀ y ∈ times, x ≠ y →
        dist (a x) 0+dist (a y) 0 ≤ 2*eta+D) :
    gapOk eta D a times := by
  intro x hx y hy
  by_cases ht : x=y
  · subst y
    rw [dist_diag, Int.mul_zero]
    omega
  · have h1 := h x hx y hy ht
    have h2 := dist_le_total (a x) (a y)
    have h3 : 1 ≤ dist x y := by
      simp only [dist, Int.max_def]; split <;> omega
    have h4 := Int.mul_le_mul_of_nonneg_left h3 hD
    rw [Int.mul_one] at h4
    omega

theorem reverse_wins (eta drift a v bp bm ep em : Int)
    (hdr0 : -drift ≤ bm-bp) (hdr1 : bm-bp ≤ drift)
    (he0 : cap eta ep) (he1 : cap eta em) (h : 2*eta+drift < a+v) :
    -v+bm+em < a+bp+ep ∧ -a+bp+ep < v+bm+em := by
  simp only [cap] at he0 he1
  omega

theorem transfer_dark (eta drift a b0 b1 e0 e1 ideal : Int)
    (hdr0 : -drift ≤ b1-b0) (hdr1 : b1-b0 ≤ drift)
    (he0 : cap eta e0) (he1 : cap eta e1) (h : 2*eta+drift < a) :
    ideal+b0+e0-ideal < a+b1+e1 ∧ -a+b1+e1 < ideal+b0+e0-ideal := by
  simp only [cap] at he0 he1
  omega

theorem same_sign_band (eta D i a y : Int)
    (hp : a-2*eta-i*D ≤ y) (hn : y ≤ -a+2*eta+i*D) :
    a-2*eta-i*D ≤ y ∧ y ≤ 2*eta+i*D-a := by omega

theorem equal_worlds_span (eta D A C p q : Int)
    (h0 : A-2*eta-D ≤ p ∧ p ≤ -A+2*eta+D)
    (h1 : C-2*eta-2*D ≤ q ∧ q ≤ -C+2*eta+2*D) :
    p-q ≤ 4*eta+3*D-A-C ∧ q-p ≤ 4*eta+3*D-A-C := by omega

theorem no_two_mixed (eta D A C p q : Int) (hac : 2*eta+D < A+C)
    (hpm : A+C-2*eta-D ≤ p-q) (hmp : A+C-2*eta-D ≤ q-p) : False := by omega

theorem no_equal_pair_and_mixed (eta D A C p q : Int) (hac : 3*eta+2*D < A+C)
    (h0 : A-2*eta-D ≤ p ∧ p ≤ -A+2*eta+D)
    (h1 : C-2*eta-2*D ≤ q ∧ q ≤ -C+2*eta+2*D)
    (h12 : A+C-2*eta-D ≤ p-q ∨ A+C-2*eta-D ≤ q-p) : False := by
  rcases h12 with h|h <;> omega

theorem two_sign_margin_example :
    (3*100+2*20 : Int) < 181+161 ∧
    2*100+2*20 < 181+60 ∧ 2*100+20 < 161+60 ∧
    (181+161+60 : Int) = 402 ∧ 402 < 2*(2*100+20) := by decide

#print axioms dist_nonneg
#print axioms dist_symm
#print axioms dist_diag
#print axioms dist_triangle
#print axioms dist_le_total
#print axioms cone_lip
#print axioms max_lip
#print axioms envelope_lip
#print axioms envelope_majorizes
#print axioms envelope_minorizes
#print axioms exists_lipschitz_center
#print axioms gap_necessary
#print axioms shared_reports_iff_scaled
#print axioms one_sign_zero
#print axioms energy_cap_sufficient
#print axioms reverse_wins
#print axioms transfer_dark
#print axioms same_sign_band
#print axioms equal_worlds_span
#print axioms no_two_mixed
#print axioms no_equal_pair_and_mixed
#print axioms two_sign_margin_example

end ScalarDrift
