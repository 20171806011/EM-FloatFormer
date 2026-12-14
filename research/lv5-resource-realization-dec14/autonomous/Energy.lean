import Compact
/-! Walsh algebra on the uniform Boolean cube. The finite sum and
    Parseval helper proofs reuse the already public-safe local algebra;
    the orbit and controller bound below are different. -/
namespace AutonomousHorizon
set_option maxHeartbeats 2000000

inductive Word : Nat → Type where
  | nil : Word 0
  | cons {n : Nat} (b : Bool) (x : Word n) : Word (n+1)
  deriving DecidableEq

def sign (b : Bool) : Rat := if b then -1 else 1

def wal : {n : Nat} → Word n → Word n → Rat
  | _, .nil, .nil => 1
  | _, .cons b x, .cons a y => sign (b && a) * wal x y

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

theorem wal_unit {n : Nat} (x y : Word n) : wal x y = 1 ∨ wal x y = -1 := by
  induction x with
  | nil => cases y; simp [wal]
  | cons b x ih =>
    cases y with
    | cons a y =>
      rw [wal]
      rcases ih y with h|h <;> rw [h] <;> cases b <;> cases a <;> simp [sign] <;> grind

def E : {n : Nat} → (Word n → Rat) → Rat
  | 0, f => f .nil
  | _+1, f => (E (fun y => f (.cons false y)) + E (fun y => f (.cons true y))) / 2

theorem E_lin {n : Nat} (a b : Rat) (f g : Word n → Rat) :
    E (fun y => a*f y + b*g y) = a*E f + b*E g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [E, ih]
    grind

theorem E_const {n : Nat} (c : Rat) : E (fun _ : Word n => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [E,ih]
    grind

theorem E_scale {n : Nat} (c : Rat) (f : Word n → Rat) :
    E (fun y => c*f y) = c*E f := by
  simpa [Rat.add_zero] using E_lin c 0 f f

theorem E_mono {n : Nat} (f g : Word n → Rat) (h : ∀ y, f y ≤ g y) :
    E f ≤ E g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    rw [E,E]
    have h₀ := ih (fun y => f (.cons false y)) (fun y => g (.cons false y)) (fun _ => h _)
    have h₁ := ih (fun y => f (.cons true y)) (fun y => g (.cons true y)) (fun _ => h _)
    grind

theorem E_upper {n : Nat} (f : Word n → Rat) (c : Rat) (h : ∀ y, f y ≤ c) :
    E f ≤ c := by
  have ht := E_mono f (fun _ => c) h
  rwa [E_const] at ht

theorem E_add {n : Nat} (f g : Word n → Rat) :
    E (fun y => f y + g y) = E f + E g := by
  simpa using E_lin 1 1 f g

theorem E_congr {n : Nat} (f g : Word n → Rat) (h : ∀ y, f y = g y) :
    E f = E g := congrArg E (funext h)

def words : (n : Nat) → List (Word n)
  | 0 => [.nil]
  | n+1 => (words n).map (.cons false) ++ (words n).map (.cons true)

theorem unique_map {A B : Type} (l : List A) (f : A → B) (hl : l.Nodup)
    (hi : ∀ x ∈ l, ∀ z ∈ l, f x = f z → x = z) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      have hxa := hi x (by simp [hx]) a (by simp) he
      exact hl.1 (hxa ▸ hx)
    · apply ih hl.2
      exact fun x hx z hz => hi x (by simp [hx]) z (by simp [hz])

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨unique_map _ _ ih (by simp), unique_map _ _ ih (by simp), ?_⟩
    intro x hx y hy he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    cases he

theorem words_all {n : Nat} (x : Word n) : x ∈ words n := by
  induction x with
  | nil => simp [words]
  | cons b x ih =>
    rw [words, List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨x,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨x,ih,rfl⟩)

def total {X : Type} : List X → (X → Rat) → Rat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

theorem total_lin {X : Type} (l : List X) (a b : Rat) (f g : X → Rat) :
    total l (fun x => a*f x + b*g x) = a*total l f + b*total l g := by
  induction l with
  | nil => simp [total, Rat.add_zero]
  | cons x l ih =>
    simp only [total, ih]
    grind

theorem total_scale {X : Type} (l : List X) (a : Rat) (f : X → Rat) :
    total l (fun x => a*f x) = a*total l f := by
  simpa [Rat.add_zero] using total_lin l a 0 f f

theorem total_mono {X : Type} (l : List X) (f g : X → Rat) (h : ∀ x, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih => rw [total,total]; have := h x; grind

def flag (b : Bool) : Rat := if b then 1 else 0

theorem total_append {X : Type} (l r : List X) (f : X → Rat) :
    total (l++r) f = total l f + total r f := by
  induction l with
  | nil => simp [total, Rat.zero_add]
  | cons x l ih => simp only [List.cons_append,total,ih,Rat.add_assoc]

theorem total_map {X Y : Type} (l : List X) (u : X → Y) (f : Y → Rat) :
    total (l.map u) f = total l (fun x => f (u x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,total,ih]

theorem total_add {X : Type} (l : List X) (f g : X → Rat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  simpa using total_lin l 1 1 f g

theorem total_const {X : Type} (l : List X) (c : Rat) :
    total l (fun _ => c) = (l.length:Rat)*c := by
  induction l with
  | nil => simp [total]
  | cons x l ih => rw [total, ih, List.length_cons, Rat.natCast_add]; grind

theorem total_nonneg {X : Type} (l : List X) (f : X → Rat) (h : ∀ x, 0 ≤ f x) :
    0 ≤ total l f := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih => exact Rat.add_nonneg (h x) ih

theorem total_at {X : Type} (l : List X) (f : X → Rat) (h : ∀ x, 0 ≤ f x)
    (z : X) (hz : z ∈ l) : f z ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [total]
    rcases List.mem_cons.mp hz with h'|h'
    · have := total_nonneg l f h; grind
    · have := ih h'; have := h x; grind

theorem totals_swap {X Y : Type} (l : List X) (k : List Y) (f : X → Y → Rat) :
    total l (fun x => total k (f x)) = total k (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp only [total,total_const,Rat.mul_zero]
  | cons x l ih =>
    simp only [total, ih, total_add]

theorem total_mean {X : Type} {n : Nat} (l : List X) (f : X → Word n → Rat) :
    total l (fun x => E (f x)) = E (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp only [total,E_const]
  | cons x l ih => simp only [total,ih,E_add]

def coef {n : Nat} (x : Word n) (f : Word n → Rat) :=
  E (fun y => wal x y * f y)

def sq (x : Rat) := x*x

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hh hh
    unfold sq
    grind

theorem coef_step {n : Nat} (x : Word n) (b : Bool) (f : Word (n+1) → Rat) :
    coef (.cons b x) f =
      (coef x (fun y => f (.cons false y)) + sign b * coef x (fun y => f (.cons true y)))/2 := by
  unfold coef
  rw [E]
  have h (j : Bool) :
      E (fun y => wal (.cons b x) (.cons j y) * f (.cons j y)) =
      sign (b && j) * E (fun y => wal x y * f (.cons j y)) := by
    rw [← E_scale]
    apply E_congr; intro y; rw [wal]; grind
  rw [h,h]
  simp [sign]

theorem coef_pair {n : Nat} (x : Word n) (f : Word (n+1) → Rat) :
    sq (coef (.cons false x) f) + sq (coef (.cons true x) f) =
      (1/2)*sq (coef x (fun y => f (.cons false y))) +
      (1/2)*sq (coef x (fun y => f (.cons true y))) := by
  rw [coef_step, coef_step]
  unfold sq; simp only [sign, Bool.false_eq_true, ite_false, ite_true]
  grind

theorem parseval_core {n : Nat} (f : Word n → Rat) :
    total (words n) (fun x => sq (coef x f)) = E (fun y => sq (f y)) := by
  induction n with
  | zero => simp [words, total, coef, wal, E, Rat.add_zero]
  | succ n ih =>
    rw [words,total_append,total_map,total_map, ← total_add]
    simp only [coef_pair]
    rw [total_lin, ih, ih]
    conv => rhs; rw [E]
    grind

def origin : (n : Nat) → Word n
  | 0 => .nil
  | n+1 => .cons false (origin n)

theorem origin_char {n : Nat} (y : Word n) : wal (origin n) y = 1 := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [origin,wal,sign,ih]

theorem coef_origin {n : Nat} (f : Word n → Rat) : coef (origin n) f = E f := by
  unfold coef; apply E_congr; intro y; simp [origin_char]

def freqs (n : Nat) := (words n).filter (· != origin n)

theorem word_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem not_point_sum {X : Type} [DecidableEq X] (xs : List X) (u : X)
    (f : X → Rat) (h : xs.Nodup) (hu : u ∈ xs) :
    total xs f = f u + total (xs.filter (· != u)) f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hu with rfl|hub
    · have hf : xs.filter (· != u) = xs := List.filter_eq_self.mpr (by
        intro x hx
        have : x ≠ u := fun he => ha (he ▸ hx)
        simp [this])
      simp [total,hf]
    · have hne : a ≠ u := fun he => ha (he ▸ hub)
      have hr := ih hxs hub
      simp [total, hne,hr,Rat.add_left_comm]

theorem frequencies_card (n : Nat) : (freqs n).length + 1 = 2^n := by
  have h := not_point_sum (words n) (origin n) (fun _ => 1) (words_nodup n) (words_all _)
  rw [total_const,word_count,Rat.mul_one,
      total_const,Rat.mul_one] at h
  change ((2^n:Nat):Rat) = 1 + ((freqs n).length:Rat) at h
  have hh : ((2^n:Nat):Rat) = (((freqs n).length+1:Nat):Rat) := by rw [Rat.natCast_add]; grind
  exact (Rat.natCast_inj.mp hh).symm

theorem spectral_partition {n : Nat} (f : Word n → Rat) :
    total (freqs n) (fun u => sq (coef u f)) + sq (E f) = E (fun y => sq (f y)) := by
  have h := not_point_sum (words n) (origin n) (fun u => sq (coef u f)) (words_nodup n) (words_all _)
  rw [parseval_core,coef_origin] at h
  grind [freqs]

theorem sum_young {X : Type} (xs : List X) (f g : X → Rat) (k : Rat) :
    2*k*total xs (fun x => f x*g x) ≤ sq k * total xs (fun x => sq (f x)) +
      total xs (fun x => sq (g x)) := by
  have h := total_mono xs (fun x => 2*k*(f x*g x))
    (fun x => sq k*sq (f x)+1*sq (g x)) (by
      intro x; have hk := sq_nonneg (k*f x-g x); unfold sq at *; grind)
  rw [total_scale,total_lin,Rat.one_mul] at h
  exact h

theorem mass_sq_le_one {n M : Nat} (f : Fin M → Word n → Rat)
    (h : ∀ s x, 0 ≤ f s x ∧ f s x ≤ 1)
    (hh : ∀ x, total (List.finRange M) (fun s => f s x) = 1) :
    total (List.finRange M) (fun s => E (fun x => sq (f s x))) ≤ 1 := by
  rw [total_mean]
  apply E_upper
  intro x
  have ht := total_mono (List.finRange M) (fun s => sq (f s x)) (fun s => f s x) (by
    intro s
    obtain ⟨h0,h1⟩ := h s x
    have hm := Rat.mul_nonneg h0 (by grind : 0 ≤ 1-f s x)
    unfold sq; grind)
  rwa [hh] at ht

theorem confidence_sq_floor {n M : Nat} (f : Fin M → Word n → Rat)
    (hn : ∀ x, total (List.finRange M) (fun s => f s x) = 1)
    (c : Rat) (hc : c*(M:Rat) = 1) :
    c ≤ total (List.finRange M) (fun s => sq (E (f s))) := by
  have hs := sum_young (List.finRange M) (fun _ => 1) (fun s => E (f s)) c
  have hm : total (List.finRange M) (fun s => E (f s)) = 1 := by
    rw [total_mean]; calc
      _ = E (fun _ : Word n => 1) := E_congr _ _ hn
      _ = 1 := E_const 1
  rw [show (fun s : Fin M => 1*E (f s)) = (fun s => E (f s)) by simp,
      hm, total_const,List.length_finRange] at hs
  have hc' : c*c*(M:Rat)=c := by
    rw [Rat.mul_assoc,hc,Rat.mul_one]
  change 2*c*1 ≤ c*c*((M:Rat)*(1*1)) + total (List.finRange M) (fun s => sq (E (f s))) at hs
  simp only [Rat.mul_one,hc'] at hs
  grind

theorem energy_cost {n M : Nat} (f : Fin M → Word n → Rat)
    (h : ∀ s x, 0 ≤ f s x ∧ f s x ≤ 1)
    (hn : ∀ x, total (List.finRange M) (fun s => f s x) = 1)
    (c : Rat) (hc : c*(M:Rat) = 1) :
    total (List.finRange M) (fun s => total (freqs n) (fun u => sq (coef u (f s)))) ≤ 1-c := by
  have h0 := mass_sq_le_one f h hn
  have h1 := confidence_sq_floor f hn c hc
  have hb : total (List.finRange M) (fun s => E (fun x => sq (f s x))) =
      total (List.finRange M) (fun s => total (freqs n) (fun u => sq (coef u (f s)))) +
      total (List.finRange M) (fun s => sq (E (f s))) := by
    rw [←total_add]
    apply congrArg (total (List.finRange M)); funext s
    exact (spectral_partition (f s)).symm
  grind

def score {n M : Nat} (f : Fin M → Word n → Rat) (g : Fin M → Word n → Rat) :=
  total (List.finRange M) (fun s => total (freqs n) (fun u => coef u (f s)*g s u))

theorem decoder_energy {n M : Nat} (g : Fin M → Word n → Rat) (r : Rat)
    (_hr : 0 ≤ r) (h : ∀ s u, -r ≤ g s u ∧ g s u ≤ r) :
    total (List.finRange M) (fun s => total (freqs n) (fun u => sq (g s u))) ≤
    (M:Rat)*((freqs n).length:Rat)*sq r := by
  have hb (s : Fin M) : total (freqs n) (fun u => sq (g s u)) ≤
      ((freqs n).length:Rat)*sq r := by
    have ht := total_mono (freqs n) (fun u => sq (g s u)) (fun _ => sq r) (by
      intro u
      obtain ⟨h0,h1⟩ := h s u
      have := Rat.mul_nonneg (by grind : 0 ≤ r+g s u) (by grind : 0 ≤ r-g s u)
      unfold sq; grind)
    rwa [total_const] at ht
  have ht := total_mono (List.finRange M) _ _ hb
  rw [total_const,List.length_finRange] at ht
  unfold sq at *
  grind

theorem total_flat {X Y : Type} (l : List X) (v : X → List Y) (f : Y → Rat) :
    total (l.flatMap v) f = total l (fun x => total (v x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,total_append,total,ih]

theorem sum_cauchy {X : Type} (l : List X) (f g : X → Rat) :
    sq (total l (fun j => f j*g j)) ≤
      total l (fun j => sq (f j)) * total l (fun j => sq (g j)) := by
  let A := total l (fun j => sq (f j))
  let B := total l (fun j => sq (g j))
  let C := total l (fun j => f j*g j)
  let V := fun i j => sq (f i*g j-g i*f j)
  have hv (i : X) : total l (V i) = sq (f i)*B + sq (g i)*A + (-2*f i*g i)*C := by
    have ht : V i = fun j => (sq (f i)*sq (g j) + sq (g i)*sq (f j)) +
        (-2*f i*g i)*(f j*g j) := by
      funext j; unfold V sq; grind
    rw [ht,total_add,total_lin,total_scale]
  have h1 := total_nonneg l (fun i => total l (V i)) (fun i => total_nonneg l _ (fun j => sq_nonneg _))
  have h2 : total l (fun i => total l (V i)) = A*B+B*A+(-2*C)*C := by
    simp only [hv]
    rw [total_add]
    have he : (fun i => sq (f i)*B+sq (g i)*A) =
        fun i => B*sq (f i)+A*sq (g i) := by funext i; grind
    have he' : (fun i => (-2*f i*g i)*C) = fun i => (-2*C)*(f i*g i) := by funext i; grind
    rw [he,he',total_lin,total_scale]
    change B*A+A*B+(-2*C)*C = _
    grind
  change sq C ≤ A*B
  rw [h2] at h1
  unfold sq
  grind

def spectrumGrid (n M : Nat) := (List.finRange M).flatMap (fun s => (freqs n).map (fun u => (s,u)))

theorem grid_sum {n M : Nat} (f : Fin M × Word n → Rat) :
    total (spectrumGrid n M) f =
      total (List.finRange M) (fun s => total (freqs n) (fun u => f (s,u))) := by
  unfold spectrumGrid
  simp only [total_flat,total_map]

/-- Advance knowledge of the stop time at output may select the decoder row.
    It cannot change the shared initialization kernel. -/
theorem width_bound {n M : Nat} (f g : Fin M → Word n → Rat)
    (h : ∀ s x, 0 ≤ f s x ∧ f s x ≤ 1)
    (hn : ∀ x, total (List.finRange M) (fun s => f s x) = 1)
    (r : Rat) (hr : 0 ≤ r) (hg : ∀ s u, -r ≤ g s u ∧ g s u ≤ r)
    (c : Rat) (hc : c*(M:Rat) = 1) :
    sq (score f g) ≤ ((M:Rat)-1)*((freqs n).length:Rat)*sq r := by
  let F := fun (su : Fin M × Word n) => coef su.2 (f su.1)
  let G := fun (su : Fin M × Word n) => g su.1 su.2
  let a := total (spectrumGrid n M) (fun su => sq (F su))
  let b := total (spectrumGrid n M) (fun su => sq (G su))
  let L := ((freqs n).length:Rat)
  have hu : a ≤ 1-c := by
    unfold a F
    rw [grid_sum]
    exact energy_cost f h hn c hc
  have hb : b ≤ (M:Rat)*L*sq r := by
    unfold b G L
    rw [grid_sum]
    exact decoder_energy g r hr hg
  have haa : 0 ≤ a := total_nonneg _ _ (fun _ => sq_nonneg _)
  have hbb : 0 ≤ b := total_nonneg _ _ (fun _ => sq_nonneg _)
  have hcs := sum_cauchy (spectrumGrid n M) F G
  change sq (total (spectrumGrid n M) (fun su => F su*G su)) ≤ a*b at hcs
  rw [grid_sum] at hcs
  change sq (score f g) ≤ a*b at hcs
  have hlow := Rat.mul_le_mul_of_nonneg_right hu hbb
  have hup := Rat.mul_le_mul_of_nonneg_left hb (by grind : 0 ≤ 1-c)
  have hh : (1-c)*((M:Rat)*L*sq r) = ((M:Rat)-1)*L*sq r := by grind
  change sq (score f g) ≤ ((M:Rat)-1)*L*sq r
  grind

end AutonomousHorizon
