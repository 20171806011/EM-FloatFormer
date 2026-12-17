import Fifo
/-! Rational Parseval and a joint persistent / moving support budget. -/
namespace LateMask
set_option maxHeartbeats 3000000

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

theorem corr_sign {n : Nat} (p : Word n → Bool) (x : Word n) (f : Word n → Rat) :
    corr p x f = sign (p x) * coef x f := by
  unfold corr coef test
  rw [← E_scale]
  apply E_congr; intro y; grind

def sq (x : Rat) := x*x

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hh hh
    unfold sq
    grind

theorem remove_sign {n : Nat} (p : Word n → Bool) (x : Word n) (f : Word n → Rat) :
    sq (corr p x f) = sq (coef x f) := by
  rw [corr_sign]; unfold sq
  rcases sign_cases (p x) with h|h <;> rw [h] <;> grind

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

theorem parseval {n : Nat} (phase : Word n → Bool) (f : Word n → Rat) :
    total (words n) (fun x => sq (corr phase x f)) = E (fun y => sq (f y)) := by
  simp only [remove_sign,parseval_core]

def project {a : Nat} {S : Type} (φ : Word a → Bool) (f : S → Word a → Rat)
    (p : Word a) (s : S) := corr φ p (f s)

def joint {a b M : Nat} {S : Type} (φ : Word a → Bool) (f : S → Word a → Rat)
    (B : Block b M S) (m : Fin M) (p : Word a) (x : Word b) :=
  corr B.phase x (fun y => project φ f p (B.feed m y))

theorem joint_parseval {a b M : Nat} {S : Type} (φ : Word a → Bool) (f : S → Word a → Rat)
    (B : Block b M S) (m : Fin M) :
    total (words a) (fun p => total (words b) (fun x => sq (joint φ f B m p x))) =
      E (fun y => E (fun z => sq (f (B.feed m y) z))) := by
  unfold joint project
  simp only [parseval]
  rw [total_mean (words a) (fun p y => sq (corr φ p (f (B.feed m y))))]
  simp only [parseval]

theorem sq_unit (x : Rat) (h : -1 ≤ x ∧ x ≤ 1) : sq x ≤ 1 := by
  have h1 : 0 ≤ 1-x := by grind
  have h2 : 0 ≤ 1+x := by grind
  have := Rat.mul_nonneg h1 h2
  unfold sq
  grind

theorem joint_energy {a b M : Nat} {S : Type} (φ : Word a → Bool) (f : S → Word a → Rat)
    (hf : ∀ s, Bounded (f s) 1) (B : Block b M S) (m : Fin M) :
    total (words a) (fun p => total (words b) (fun x => sq (joint φ f B m p x))) ≤ 1 := by
  rw [joint_parseval]
  exact E_upper _ 1 (fun y => E_upper _ 1 (fun z => sq_unit _ (hf _ z)))

abbrev Marks (a b : Nat) := Word a → Word b → Bool

def mark {a b M : Nat} {S : Type} (κ : Rat) (φ : Word a → Bool) (f : S → Word a → Rat)
    (B : Block b M S) : Marks a b :=
  fun p x => (List.finRange M).any (fun m => decide (sq κ < sq (joint φ f B m p x)))

def used {a b : Nat} (r : Marks a b) (p : Word a) := ((words b).filter (r p)).length
def charged {a b : Nat} (r : Marks a b) := totNat (words a) (used r)

theorem marked_cost {a b M : Nat} {S : Type} (κ : Rat) (φ : Word a → Bool)
    (f : S → Word a → Rat) (B : Block b M S) (p : Word a) (x : Word b) :
    sq κ * flag (mark κ φ f B p x) ≤
      total (List.finRange M) (fun m => sq (joint φ f B m p x)) := by
  cases he : mark κ φ f B p x with
  | false =>
    simp only [flag,Bool.false_eq_true,ite_false,Rat.mul_zero]
    exact total_nonneg _ _ (fun _ => sq_nonneg _)
  | true =>
    obtain ⟨m,hm,h⟩ := List.any_eq_true.mp he
    simp only [flag,ite_true,Rat.mul_one]
    exact Rat.le_trans (Rat.le_of_lt (of_decide_eq_true h))
      (total_at _ _ (fun _ => sq_nonneg _) m hm)

theorem cast_total {X : Type} (l : List X) (g : X → Nat) :
    total l (fun x => (g x : Rat)) = (totNat l g : Rat) := by
  simpa only [Rat.mul_one] using totNat_scaled l g 1

theorem joint_budget {a b M : Nat} {S : Type} (κ : Rat) (φ : Word a → Bool)
    (f : S → Word a → Rat) (hf : ∀ s, Bounded (f s) 1) (B : Block b M S) :
    sq κ * (charged (mark κ φ f B) : Rat) ≤ M := by
  let r := mark κ φ f B
  let H := fun p x (m : Fin M) => sq (joint φ f B m p x)
  calc
    _ = total (words a) (fun p => total (words b) (fun x => sq κ * flag (r p x))) := by
      simp only [total_scale,total_flags,cast_total]; rfl
    _ ≤ total (words a) (fun p => total (words b) (fun x => total (List.finRange M) (H p x))) :=
      total_mono _ _ _ (fun p => total_mono _ _ _ (marked_cost _ _ _ _ p))
    _ = total (List.finRange M) (fun m =>
      total (words a) (fun p => total (words b) (fun x => H p x m))) := by
      simp only [totals_swap (words b) (List.finRange M)]
      rw [totals_swap (words a) (List.finRange M)
          (fun p m => total (words b) (fun x => H p x m))]
    _ ≤ total (List.finRange M) (fun _ => 1) :=
      total_mono _ _ _ (joint_energy φ f hf B)
    _ = M := by rw [total_const, List.length_finRange, Rat.mul_one]

end LateMask
