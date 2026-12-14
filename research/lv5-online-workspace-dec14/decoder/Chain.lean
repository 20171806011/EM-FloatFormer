import Walsh
/-! Correlation attenuation survives arbitrary state across disjoint blocks. -/
namespace LateMask
set_option maxHeartbeats 3000000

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

theorem total_flags {X : Type} (l : List X) (keep : X → Bool) :
    total l (fun x => flag (keep x)) = ((l.filter keep).length : Rat) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    rw [total, ih]
    cases h : keep x <;> simp [List.filter, h, flag, Rat.natCast_add, Rat.zero_add] <;> grind

theorem count_high {X : Type} {M : Nat} (l : List X) (hl : l.Nodup) (keep : X → Bool)
    (code : X → Fin M)
    (h : ∀ x z, keep x = true → keep z = true → code x = code z → x = z) :
    (l.filter keep).length ≤ M := by
  have hm : ((l.filter keep).map code).Nodup := by
    apply unique_map _ _ (List.Nodup.sublist List.filter_sublist hl)
    intro x hx z hz
    exact h x z (List.mem_filter.mp hx).2 (List.mem_filter.mp hz).2
  have hs : (l.filter keep).map code ⊆ List.finRange M := fun x _ => List.mem_finRange x
  simpa using hm.length_le_of_subset hs

structure Source (n : Nat) where
  mass : Word n → Rat
  pos : ∀ x, 0 ≤ mass x
  norm : total (words n) mass = 1

def Cap {n : Nat} (d : Source n) (M : Nat) (a : Rat) : Prop :=
  ∀ keep : Word n → Bool, ((words n).filter keep).length ≤ M →
    total (words n) (fun x => flag (keep x)*d.mass x) ≤ a

structure Block (n M : Nat) (S : Type) where
  phase : Word n → Bool
  load : S → Word n → Fin M
  feed : Fin M → Word n → S

def row {n M : Nat} {S : Type} (B : Block n M S) (v : S → Rat) (s : S) (x : Word n) :=
  corr B.phase x (fun y => v (B.feed (B.load s x) y))

def step {n M : Nat} {S : Type} (d : Source n) (B : Block n M S) (v : S → Rat) (s : S) :=
  total (words n) (fun x => d.mass x * row B v s x)

def good {n M : Nat} {S : Type} (B : Block n M S) (v : S → Rat) (s : S) (c : Rat) (x : Word n) :=
  decide (c < 2 * row B v s x)

theorem good_unique {n M : Nat} {S : Type} (B : Block n M S) (v : S → Rat)
    (s : S) (c : Rat) (hv : Bounded v c) (x z : Word n)
    (hx : good B v s c x = true) (hz : good B v s c z = true)
    (he : B.load s x = B.load s z) : x = z := by
  apply Classical.byContradiction; intro hne
  have h := corr_pair B.phase x z hne (fun y => v (B.feed (B.load s z) y)) c (by
    intro y; exact hv _)
  unfold good at hx hz
  have hx' := of_decide_eq_true hx
  have hz' := of_decide_eq_true hz
  unfold row at hx' hz'
  rw [he] at hx'
  grind

theorem step_upper {n M : Nat} {S : Type} (d : Source n) (a : Rat) (ha : Cap d M a)
    (B : Block n M S) (v : S → Rat) (s : S) (c : Rat) (hc : 0 ≤ c)
    (hv : Bounded v c) : step d B v s ≤ ((1+a)/2)*c := by
  have hk := count_high (words n) (words_nodup n) (good B v s c)
    (B.load s) (good_unique B v s c hv)
  have hm := Rat.mul_le_mul_of_nonneg_right (ha _ hk) hc
  have hpt (x : Word n) :
      d.mass x * row B v s x ≤ (c/2)*d.mass x + (c/2)*(flag (good B v s c x)*d.mass x) := by
    have hu : row B v s x ≤ c := corr_bound _ _ _ c (by intro y; exact hv _)
    by_cases h : c < 2 * row B v s x
    · have hg : good B v s c x = true := decide_eq_true h
      rw [hg]; simp only [flag, ite_true]
      have := Rat.mul_le_mul_of_nonneg_left hu (d.pos x)
      grind
    · have hg : good B v s c x = false := decide_eq_false h
      rw [hg]; simp only [flag, Bool.false_eq_true, ite_false]
      have h' : 2 * row B v s x ≤ c := by grind
      have := Rat.mul_le_mul_of_nonneg_left h' (d.pos x)
      grind
  have h := total_mono (words n) _ _ hpt
  rw [total_lin, d.norm] at h
  unfold step
  grind

theorem step_neg {n M : Nat} {S : Type} (d : Source n) (B : Block n M S) (v : S → Rat)
    (s : S) : step d B (fun t => -v t) s = -step d B v s := by
  unfold step
  have h : ∀ x, d.mass x * row B (fun t => -v t) s x =
      (-1)* (d.mass x * row B v s x) := by
    intro x
    unfold row corr
    have he : E (fun y => test B.phase x y * -v (B.feed (B.load s x) y)) =
        (-1) * E (fun y => test B.phase x y * v (B.feed (B.load s x) y)) := by
      rw [← E_scale]; apply E_congr; intro y; grind
    rw [he]; grind
  rw [funext h, total_scale]
  grind

theorem step_bound {n M : Nat} {S : Type} (d : Source n) (a : Rat) (ha : Cap d M a)
    (B : Block n M S) (v : S → Rat) (c : Rat) (hc : 0 ≤ c) (hv : Bounded v c) :
    Bounded (step d B v) (((1+a)/2)*c) := by
  intro s
  refine ⟨?_, step_upper d a ha B v s c hc hv⟩
  have hn : Bounded (fun t => -v t) c := by intro t; have := hv t; grind
  have ht := step_upper d a ha B _ s c hc hn
  rw [step_neg] at ht
  grind

def run {n M : Nat} {S : Type} (d : Source n) (v : S → Rat) : List (Block n M S) → S → Rat
  | [] => v
  | B :: Bs => step d B (run d v Bs)

theorem run_bound {n M : Nat} {S : Type} (d : Source n) (a : Rat) (ha : Cap d M a)
    (ha0 : 0 ≤ a) (v : S → Rat) (hv : Bounded v 1) (bs : List (Block n M S)) :
    Bounded (run d v bs) (((1+a)/2)^bs.length) := by
  induction bs with
  | nil =>
    rw [run, List.length_nil, Rat.pow_zero]
    exact hv
  | cons B bs ih =>
    rw [run, List.length_cons, Rat.pow_succ, Rat.mul_comm]
    exact step_bound d a ha B _ _ (Rat.pow_nonneg (by grind)) ih

end LateMask
