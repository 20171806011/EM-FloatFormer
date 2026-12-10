import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace WrapMatch

def Clock (m M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, x ≤ y → m*(y-x) ≤ f y-f x ∧ f y-f x ≤ M*(y-x)

noncomputable def hinge (m M z l x : ℝ) : ℝ :=
  if x ≤ z then l + M*(x-z) else l + m*(x-z)

theorem hinge_at (m M z l : ℝ) : hinge m M z l z = l := by simp [hinge]

theorem hinge_clock {m M : ℝ} (hr : m ≤ M) (z l : ℝ) :
    Clock m M (hinge m M z l) := by
  intro x y hxy
  by_cases hy : y ≤ z
  · have hx := le_trans hxy hy
    simp only [hinge, ite_eq_left hy, ite_eq_left hx]
    have h := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)
    constructor <;> linarith
  · by_cases hx : x ≤ z
    · simp only [hinge, ite_eq_right hy, ite_eq_left hx]
      have a := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx)
      have b := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (le_of_not_ge hy))
      constructor <;> nlinarith only [a,b]
    · simp only [hinge, ite_eq_right hy, ite_eq_right hx]
      have h := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)
      constructor <;> linarith

theorem hinge_implied {m M z l x : ℝ} {f : ℝ → ℝ} (hc : Clock m M f)
    (h : l ≤ f z) : hinge m M z l x ≤ f x := by
  by_cases hx : x ≤ z
  · simpa only [hinge, ite_eq_left hx] using
      (show l+M*(x-z) ≤ f x by have b := (hc x z hx).2; linarith)
  · simpa only [hinge, ite_eq_right hx] using
      (show l+m*(x-z) ≤ f x by have b := (hc z x (le_of_not_ge hx)).1; linarith)

noncomputable def env {ι : Type} [Fintype ι] [Nonempty ι]
    (m M : ℝ) (z l : ι → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => hinge m M (z i) (l i) x)

theorem hinge_le_env {ι : Type} [Fintype ι] [Nonempty ι]
    (m M : ℝ) (z l : ι → ℝ) (x : ℝ) (i : ι) :
    hinge m M (z i) (l i) x ≤ env m M z l x := by
  unfold env
  exact Finset.le_sup' (fun j => hinge m M (z j) (l j) x) (Finset.mem_univ i)

theorem env_achieved {ι : Type} [Fintype ι] [Nonempty ι]
    (m M : ℝ) (z l : ι → ℝ) (x : ℝ) :
    ∃ i, env m M z l x = hinge m M (z i) (l i) x := by
  obtain ⟨i, _, hi⟩ := (Finset.univ : Finset ι).exists_mem_eq_sup'
    Finset.univ_nonempty (fun j => hinge m M (z j) (l j) x)
  exact ⟨i,hi⟩

theorem env_clock {ι : Type} [Fintype ι] [Nonempty ι] {m M : ℝ} (hr : m ≤ M)
    (z l : ι → ℝ) : Clock m M (env m M z l) := by
  intro x y hxy
  obtain ⟨i, hi⟩ := env_achieved m M z l x
  obtain ⟨j, hj⟩ := env_achieved m M z l y
  constructor
  · rw [hi]
    have a := (hinge_clock hr (z i) (l i) x y hxy).1
    have b := hinge_le_env m M z l y i
    linarith
  · rw [hj]
    have a := (hinge_clock hr (z j) (l j) x y hxy).2
    have b := hinge_le_env m M z l x j
    linarith

theorem clock_iff_all_strips {ι : Type} [Fintype ι] [Nonempty ι] {m M : ℝ}
    (hr : m ≤ M) (z l u : ι → ℝ) :
    (∃ f, Clock m M f ∧ ∀ i, l i ≤ f (z i) ∧ f (z i) ≤ u i) ↔
      ∀ i j, hinge m M (z i) (l i) (z j) ≤ u j := by
  constructor
  · rintro ⟨f,hc,hf⟩ i j
    exact (hinge_implied hc (hf i).1).trans (hf j).2
  · intro h
    refine ⟨env m M z l, env_clock hr z l, fun i => ⟨?_,?_⟩⟩
    · simpa only [hinge_at] using hinge_le_env m M z l (z i) i
    · unfold env
      apply Finset.sup'_le
      intro j _
      exact h j i

theorem forward_backward_strips {m M zi zj Li Lj Ui Uj : ℝ} (h : zi ≤ zj) :
    (hinge m M zi Li zj ≤ Uj ∧ hinge m M zj Lj zi ≤ Ui) ↔
      (Li+m*(zj-zi) ≤ Uj ∧ Lj-M*(zj-zi) ≤ Ui) := by
  have hn : hinge m M zi Li zj = Li+m*(zj-zi) := by
    rcases h.eq_or_lt with eq | lt
    · subst zj
      simp [hinge_at]
    · simp [hinge, not_le.mpr lt]
  rw [hn]
  have hr : hinge m M zj Lj zi = Lj - M*(zj-zi) := by
    rw [hinge, ite_eq_left h]
    ring
  rw [hr]

theorem pair_band_algebra (m M zi zj ni nj ei ej : ℝ) :
    (ni-ei + m*(zj-zi) ≤ nj+ej ∧ nj-ej-M*(zj-zi) ≤ ni+ei) ↔
      (m*(zj-zi)-(ei+ej) ≤ nj-ni ∧ nj-ni ≤ M*(zj-zi)+(ei+ej)) := by
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem round_band {T : ℝ} (hp : 0 < T) (lo hi B : ℝ) (q : ℤ) :
    (lo ≤ B+T*(q:ℝ) ∧ B+T*(q:ℝ) ≤ hi) ↔
      (⌈(lo-B)/T⌉ ≤ q ∧ q ≤ ⌊(hi-B)/T⌋) := by
  rw [Int.ceil_le,Int.le_floor,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith [mul_comm T (q:ℝ)]

def Feasible {V : Type} (d : V → V → ℤ) (x : V → ℤ) : Prop :=
  ∀ i j, x j-x i ≤ d i j

def epot {V : Type} (d : V → V → ℤ) (a b : V) (t : ℤ) (v : V) : ℤ :=
  min (d a v) (t+d b v)

theorem epot_feasible {V : Type} {d : V → V → ℤ}
    (tri : ∀ i j k, d i k ≤ d i j+d j k) (a b : V) (t : ℤ) :
    Feasible d (epot d a b t) := by
  intro i j
  unfold epot
  by_cases h : d a i ≤ t+d b i
  · rw [min_eq_left h]
    have h1 := min_le_left (d a j) (t+d b j)
    have h2 := tri a i j
    omega
  · rw [min_eq_right (le_of_not_ge h)]
    have h1 := min_le_right (d a j) (t+d b j)
    have h2 := tri b i j
    omega

theorem epot_two {V : Type} {d : V → V → ℤ}
    (diag : ∀ i, d i i = 0) (a b : V) (t : ℤ)
    (hlo : -d b a ≤ t) (hhi : t ≤ d a b) :
    epot d a b t a = 0 ∧ epot d a b t b = t := by
  unfold epot
  rw [diag a,diag b,add_zero,min_eq_left (by omega : 0 ≤ t+d b a),min_eq_right hhi]
  exact ⟨rfl,rfl⟩

theorem pin_shift {V : Type} {d : V → V → ℤ} {x : V → ℤ}
    (h : Feasible d x) (root : V) : Feasible d (fun v => x v - x root) := by
  intro i j
  have a := h i j
  change (x j-x root)-(x i-x root) ≤ d i j
  omega

theorem projection_iff_integer_interval {V : Type} {d : V → V → ℤ}
    (diag : ∀ i, d i i = 0) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (root a b : V) (t : ℤ) :
    (∃ x, Feasible d x ∧ x root=0 ∧ x b-x a=t) ↔ -d b a ≤ t ∧ t ≤ d a b := by
  constructor
  · rintro ⟨x,hx,_,ht⟩
    have h1 := hx a b
    have h2 := hx b a
    omega
  · rintro ⟨hlo,hhi⟩
    let e := epot d a b t
    have he : e a=0 ∧ e b=t := epot_two diag a b t hlo hhi
    refine ⟨fun v => e v-e root, pin_shift (epot_feasible tri a b t) root, by simp, ?_⟩
    change (e b-e root)-(e a-e root)=t
    omega

theorem zero_possible {V : Type} {d : V → V → ℤ}
    (diag : ∀ i, d i i = 0) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (root a b : V) :
    (∃ x, Feasible d x ∧ x root=0 ∧ x b=x a) ↔ 0 ≤ d b a ∧ 0 ≤ d a b := by
  have h := projection_iff_integer_interval diag tri root a b 0
  simpa [sub_eq_zero,neg_nonpos] using h

theorem zero_forced {V : Type} {d : V → V → ℤ}
    (diag : ∀ i, d i i = 0) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (root a b : V) :
    (∀ x, Feasible d x → x root=0 → x b=x a) ↔ d b a=0 ∧ d a b=0 := by
  constructor
  · intro h
    have z : 0 ≤ d a b+d b a := by simpa [diag a] using tri a b a
    obtain ⟨x,hx,hx0,hxv⟩ := (projection_iff_integer_interval diag tri root a b (d a b)).2
      ⟨by omega, le_rfl⟩
    obtain ⟨y,hy,hy0,hyv⟩ := (projection_iff_integer_interval diag tri root a b (-d b a)).2
      ⟨le_rfl, by omega⟩
    have hx' := h x hx hx0
    have hy' := h y hy hy0
    omega
  · rintro ⟨h1,h2⟩ x hx _
    have ha := hx a b
    have hb := hx b a
    omega

theorem equal_mod_iff_dvd_sub (k a b : ℤ) :
    a % k = b % k ↔ k ∣ b-a :=
  Int.modEq_iff_dvd

theorem all_multiples_zero_iff {K lo hi : ℤ} (hK : 0 < K)
    (hl : lo ≤ 0) (hh : 0 ≤ hi) :
    (∀ t, lo ≤ t → t ≤ hi → K ∣ t → t=0) ↔ -K < lo ∧ hi < K := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have hh' : -K ≤ hi := by omega
      have ht := h (-K) (by omega) hh' (dvd_neg.mpr (dvd_refl K))
      omega
    · by_contra hn
      have hl' : lo ≤ K := by omega
      have ht := h K hl' (by omega) (dvd_refl K)
      omega
  · rintro ⟨a,b⟩ t ht1 ht2 ⟨u,rfl⟩
    rcases lt_trichotomy u 0 with c | rfl | c
    · have z : u ≤ -1 := by omega
      have h := mul_le_mul_of_nonneg_left z (le_of_lt hK)
      simp only [mul_neg,mul_one] at h
      omega
    · simp
    · have z : 1 ≤ u := by omega
      have h := mul_le_mul_of_nonneg_left z (le_of_lt hK)
      simp only [mul_one] at h
      omega

theorem certified_equal_tags_zero_forced {V : Type} {d : V → V → ℤ}
    (diag : ∀ i, d i i = 0) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (root a b : V) {K : ℤ} (hK : 0 < K) (h1 : 0≤d b a) (h2 : 0≤d a b) :
    (∀ x, Feasible d x → x root=0 → x a % K = x b % K → x a=x b) ↔
      -K < -d b a ∧ d a b < K := by
  rw [← all_multiples_zero_iff hK (by omega : -d b a ≤ 0) h2]
  constructor
  · intro h t hlo hhi hdvd
    obtain ⟨x,hx,h0,he⟩ := (projection_iff_integer_interval diag tri root a b t).2 ⟨hlo,hhi⟩
    have hw : x a=x b := h x hx h0 ((equal_mod_iff_dvd_sub _ _ _).2 (by rw [he]; exact hdvd))
    omega
  · intro h x hx h0 htag
    have hti := (projection_iff_integer_interval diag tri root a b (x b - x a)).1
      ⟨x,hx,h0,rfl⟩
    have hz := h _ hti.1 hti.2 ((equal_mod_iff_dvd_sub _ _ _).1 htag)
    omega

theorem too_few_tag_values {n k : ℕ} (h : k < n) (tag : Fin n → Fin k) :
    ∃ i j, i ≠ j ∧ tag i=tag j := by
  by_contra hs
  have inj : Function.Injective tag := by
    intro i j hj
    by_contra hn
    exact hs ⟨i,j,hn,hj⟩
  have hh := Fintype.card_le_of_injective tag inj
  simp only [Fintype.card_fin] at hh
  omega

theorem witnessed_anchor_aligns {a0 a1 b0 b1 k : ℤ}
    (hx : a0=b0) (ha : a1-a0=k) (hb : b1-b0=k) : a1=b1 := by omega


theorem feasible_min {V : Type} {d : V → V → ℤ} {x y : V → ℤ}
    (hx : Feasible d x) (hy : Feasible d y) :
    Feasible d (fun v => min (x v) (y v)) := by
  intro i j
  change min (x j) (y j) - min (x i) (y i) ≤ d i j
  by_cases h : x i ≤ y i
  · rw [min_eq_left h]
    have a := hx i j
    have b := min_le_left (x j) (y j)
    omega
  · rw [min_eq_right (le_of_not_ge h)]
    have a := hy i j
    have b := min_le_right (x j) (y j)
    omega

theorem projection_iff_three_boxes {V : Type} {d : V → V → ℤ}
    (diag : ∀ i, d i i=0) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (root a b : V) (s t : ℤ) :
    (∃ x, Feasible d x ∧ x root=0 ∧ x a=s ∧ x b=t) ↔
      ((-d a root ≤ s ∧ s ≤ d root a) ∧ (-d b root ≤ t ∧ t ≤ d root b) ∧
        (-d b a ≤ t-s ∧ t-s ≤ d a b)) := by
  constructor
  · rintro ⟨x,hx,h0,ha,hb⟩
    have a1 := hx a root
    have a2 := hx root a
    have b1 := hx b root
    have b2 := hx root b
    have c1 := hx b a
    have c2 := hx a b
    omega
  · rintro ⟨⟨as0,as1⟩,⟨bt0,bt1⟩,⟨dt0,dt1⟩⟩
    let x : V → ℤ := fun v => d root v
    let y : V → ℤ := fun v => s+epot d a b (t-s) v
    have hx : Feasible d x := by
      intro i j
      dsimp [x]
      have h := tri root i j
      omega
    have hy : Feasible d y := by
      intro i j
      dsimp [y]
      have h := epot_feasible (d:=d) tri a b (t-s) i j
      omega
    have ha := (epot_two diag a b (t-s) dt0 dt1).1
    have hb := (epot_two diag a b (t-s) dt0 dt1).2
    refine ⟨fun v => min (x v) (y v), feasible_min hx hy, ?_, ?_, ?_⟩
    · dsimp [x,y]
      rw [diag root]
      apply min_eq_left
      unfold epot
      by_cases h : d a root ≤ t-s+d b root
      · rw [min_eq_left h]
        omega
      · rw [min_eq_right (le_of_not_ge h)]
        omega
    · dsimp [x,y]
      rw [ha,add_zero,min_eq_right as1]
    · dsimp [x,y]
      rw [hb]
      have he : s+(t-s)=t := by omega
      rw [he,min_eq_right bt1]

theorem boxes_difference_full (a0 a1 b0 b1 w : ℤ) :
    (∃ u v : ℤ, a0≤u ∧ u≤a1 ∧ b0≤v ∧ v≤b1 ∧ v-u=w) ↔
      a0≤a1 ∧ b0≤b1 ∧ b0-a1≤w ∧ w≤b1-a0 := by
  constructor
  · rintro ⟨u,v,h1,h2,h3,h4,h5⟩
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    let u := max a0 (b0-w)
    refine ⟨u,u+w,?_,?_,?_,?_,by omega⟩ <;> dsimp [u] <;> omega

theorem fixed_tag_difference_full (a0 a1 b0 b1 d0 d1 w : ℤ) :
    (∃ u v : ℤ, a0≤u ∧ u≤a1 ∧ b0≤v ∧ v≤b1 ∧ d0≤v-u ∧ v-u≤d1 ∧ v-u=w) ↔
      a0≤a1 ∧ b0≤b1 ∧ max (b0-a1) d0 ≤ w ∧ w ≤ min (b1-a0) d1 := by
  constructor
  · rintro ⟨u,v,h1,h2,h3,h4,h5,h6,hw⟩
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    obtain ⟨u,v,ha,hb,hc,hd,he⟩ := (boxes_difference_full a0 a1 b0 b1 w).2
      ⟨h1,h2,by omega,by omega⟩
    refine ⟨u,v,ha,hb,hc,hd,?_,?_,he⟩ <;> omega

theorem same_send_iff_same_q {K ra rb qa qb : ℤ} (hK : 0<K)
    (ha : 0≤ra ∧ ra<K) (hb : 0≤rb ∧ rb<K) :
    ra+K*qa=rb+K*qb ↔ ra=rb ∧ qa=qb := by
  constructor
  · intro he
    have hm := congrArg (fun n : ℤ => n % K) he
    have hr : ra=rb := by
      simpa [Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt ha.1 ha.2,
        Int.emod_eq_of_lt hb.1 hb.2] using hm
    subst rb
    have hk : K*qa=K*qb := by omega
    exact ⟨rfl, mul_left_cancel₀ (ne_of_gt hK) hk⟩
  · rintro ⟨rfl,rfl⟩
    rfl


noncomputable def qlo (l c K : ℤ) : ℤ :=
  ⌈((l:ℝ)-(c:ℝ))/(K:ℝ)⌉

noncomputable def qhi (u c K : ℤ) : ℤ :=
  ⌊((u:ℝ)-(c:ℝ))/(K:ℝ)⌋

theorem lattice_band {K : ℤ} (hk : 0<K) (l u c w : ℤ) :
    (l ≤ c+K*w ∧ c+K*w ≤ u) ↔ qlo l c K ≤ w ∧ w ≤ qhi u c K := by
  have hk' : (0:ℝ)<K := by exact_mod_cast hk
  change _ ↔ ⌈((l:ℝ)-(c:ℝ))/(K:ℝ)⌉ ≤ w ∧ w ≤ ⌊((u:ℝ)-(c:ℝ))/(K:ℝ)⌋
  rw [← round_band hk']
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

theorem residue_as_lattice {K c x : ℤ} (hc : 0≤c ∧ c<K) :
    x % K = c ↔ ∃ m, x=c+K*m := by
  have hmod := Int.emod_eq_of_lt hc.1 hc.2
  constructor
  · intro h
    obtain ⟨m,hm⟩ := (equal_mod_iff_dvd_sub K c x).1 (hmod.trans h.symm)
    exact ⟨m,by omega⟩
  · rintro ⟨m,rfl⟩
    simp [hmod]

theorem observed_tag_difference_exact {V : Type} {d : V → V → ℤ}
    (diag : ∀ i, d i i=0) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (root a b : V) {K ca cb : ℤ} (hk : 0<K)
    (ha : 0≤ca ∧ ca<K) (hb : 0≤cb ∧ cb<K) (w : ℤ) :
    (∃ x, Feasible d x ∧ x root=0 ∧ x a % K=ca ∧ x b % K=cb ∧
      x b-x a=(cb-ca)+K*w) ↔
      let a0:=qlo (-d a root) ca K
      let a1:=qhi (d root a) ca K
      let b0:=qlo (-d b root) cb K
      let b1:=qhi (d root b) cb K
      let d0:=qlo (-d b a) (cb-ca) K
      let d1:=qhi (d a b) (cb-ca) K
      a0≤a1 ∧ b0≤b1 ∧ max (b0-a1) d0 ≤ w ∧ w ≤ min (b1-a0) d1 := by
  dsimp only
  rw [← fixed_tag_difference_full]
  constructor
  · rintro ⟨x,hx,h0,hax,hbx,hd⟩
    obtain ⟨u,hu⟩ := (residue_as_lattice ha).1 hax
    obtain ⟨v,hv⟩ := (residue_as_lattice hb).1 hbx
    have hboxes := (projection_iff_three_boxes diag tri root a b (x a) (x b)).1 ⟨x,hx,h0,rfl,rfl⟩
    rw [hu,hv] at hboxes hd
    have hmul : K*(v-u)=K*w := by rw [mul_sub]; omega
    have heq := mul_left_cancel₀ (ne_of_gt hk) hmul
    have hr : (cb+K*v)-(ca+K*u)=(cb-ca)+K*(v-u) := by ring
    rw [hr] at hboxes
    have hα := (lattice_band hk _ _ _ _).1 hboxes.1
    have hβ := (lattice_band hk _ _ _ _).1 hboxes.2.1
    have hγ := (lattice_band hk _ _ _ _).1 hboxes.2.2
    exact ⟨u,v,hα.1,hα.2,hβ.1,hβ.2,hγ.1,hγ.2,heq⟩
  · rintro ⟨u,v,h1,h2,h3,h4,h5,h6,hw⟩
    have hα := (lattice_band hk (-d a root) (d root a) ca u).2 ⟨h1,h2⟩
    have hβ := (lattice_band hk (-d b root) (d root b) cb v).2 ⟨h3,h4⟩
    have hγ := (lattice_band hk (-d b a) (d a b) (cb-ca) (v-u)).2 ⟨h5,h6⟩
    have hr : (cb+K*v)-(ca+K*u)=(cb-ca)+K*(v-u) := by ring
    obtain ⟨x,hx,h0,ha',hb'⟩ := (projection_iff_three_boxes diag tri root a b _ _).2
      ⟨hα,hβ,by rw [hr]; exact hγ⟩
    exact ⟨x,hx,h0,(residue_as_lattice ha).2 ⟨u,ha'⟩,
      (residue_as_lattice hb).2 ⟨v,hb'⟩,by rw [ha',hb',hr,hw]⟩

theorem interval_shorter_than_epoch_step {T B lo hi : ℝ} (hT : 0 < T)
    (hw : hi-lo<T) (a b : ℤ) (ha : lo≤B+T*(a:ℝ) ∧ B+T*(a:ℝ)≤hi)
    (hb : lo≤B+T*(b:ℝ) ∧ B+T*(b:ℝ)≤hi) : a=b := by
  rcases lt_trichotomy a b with h | h | h
  · have h' : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show a+1≤b by omega)
    have h'' := mul_le_mul_of_nonneg_left h' (le_of_lt hT)
    nlinarith only [h'',ha.1,hb.2,hw]
  · exact h
  · have h' : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast (show b+1≤a by omega)
    have h'' := mul_le_mul_of_nonneg_left h' (le_of_lt hT)
    nlinarith only [h'',hb.1,ha.2,hw]

theorem affine_clock {m M k : ℝ} (a : m ≤ k) (b : k ≤ M) (offset : ℝ) :
    Clock m M (fun x => k*x+offset) := by
  intro x y h
  have hc := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr h)
  have hd := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h)
  constructor <;> nlinarith only [hc,hd]

theorem late_nontie_compatible_clocks :
    ∃ f g : ℝ → ℝ,
      Clock (8000/8005) (8008/8005) f ∧ Clock (8000/8005) (8008/8005) g ∧
        f 0=0 ∧ g 0=0 ∧ f 8005=8000 ∧ g 8005=8008 ∧
        |(8005:ℝ)-8008| < |(8005:ℝ)-8000| := by
  refine ⟨fun x => (8000/8005)*x,fun x => (8008/8005)*x,?_,?_,?_⟩
  · simpa only [add_zero] using affine_clock (m:=8000/8005) (M:=8008/8005) (k:=8000/8005)
      (by norm_num) (by norm_num) 0
  · simpa only [add_zero] using affine_clock (m:=8000/8005) (M:=8008/8005) (k:=8008/8005)
      (by norm_num) (by norm_num) 0
  · norm_num

#print axioms hinge_at
#print axioms hinge_clock
#print axioms hinge_implied
#print axioms hinge_le_env
#print axioms env_achieved
#print axioms env_clock
#print axioms clock_iff_all_strips
#print axioms forward_backward_strips
#print axioms pair_band_algebra
#print axioms round_band
#print axioms epot_feasible
#print axioms epot_two
#print axioms pin_shift
#print axioms projection_iff_integer_interval
#print axioms zero_possible
#print axioms zero_forced
#print axioms equal_mod_iff_dvd_sub
#print axioms all_multiples_zero_iff
#print axioms certified_equal_tags_zero_forced
#print axioms too_few_tag_values
#print axioms witnessed_anchor_aligns
#print axioms feasible_min
#print axioms projection_iff_three_boxes
#print axioms boxes_difference_full
#print axioms fixed_tag_difference_full
#print axioms same_send_iff_same_q
#print axioms lattice_band
#print axioms residue_as_lattice
#print axioms observed_tag_difference_exact
#print axioms interval_shorter_than_epoch_step
#print axioms affine_clock
#print axioms late_nontie_compatible_clocks
end WrapMatch
