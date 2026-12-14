import Cards
/- Exact reliability envelope and the counted success mass of an
   erasure-limited, finite-label portfolio. -/
namespace RobustRevision
set_option maxHeartbeats 2000000

def neutral : Rat := 1/2

def score (a : Rat) (n h : Nat) := a^(min n h) * neutral^(n-min n h)

theorem score_nonneg (a : Rat) (n h : Nat) (ha : 0≤a) : 0≤score a n h := by
  apply Rat.mul_nonneg (Rat.pow_nonneg ha) (Rat.pow_nonneg _)
  unfold neutral
  grind

theorem score_width_slow (a : Rat) (n h : Nat) (ha : 0≤a) (ha' : a≤1) :
    score a (n+1) h≤score a n h := by
  unfold score
  by_cases h₁ : n<h
  · rw [Nat.min_eq_left (by omega : n+1≤h),Nat.min_eq_left (by omega : n≤h)]
    simp only [Nat.sub_self,Rat.pow_zero,Rat.mul_one,Rat.pow_succ]
    have he := Rat.mul_le_mul_of_nonneg_left ha' (Rat.pow_nonneg ha (n:=n))
    simpa using he
  · rw [Nat.min_eq_right (by omega : h≤n+1),Nat.min_eq_right (by omega : h≤n)]
    rw [show n+1-h=(n-h)+1 by omega,Rat.pow_succ,←Rat.mul_assoc]
    have h1 : 0≤a^h*neutral^(n-h) := Rat.mul_nonneg (Rat.pow_nonneg ha)
      (Rat.pow_nonneg (by unfold neutral; grind))
    have he := Rat.mul_le_mul_of_nonneg_left (show neutral≤1 by unfold neutral; grind) h1
    simpa using he

theorem score_budget_fast (a : Rat) (n h : Nat) (ha : neutral≤a) :
    score a n h≤score a n (h+1) := by
  unfold score
  by_cases h₁ : h<n
  · rw [Nat.min_eq_right (by omega : h≤n),Nat.min_eq_right (by omega : h+1≤n)]
    rw [show n-h=(n-(h+1))+1 by omega]
    rw [Rat.pow_succ neutral,Rat.pow_succ a,←Rat.mul_assoc]
    have hn : 0≤neutral^(n-(h+1)) := Rat.pow_nonneg (by unfold neutral; grind)
    have ha0 : 0≤a := Rat.le_trans (by unfold neutral; grind) ha
    have hh := Rat.mul_le_mul_of_nonneg_left ha
      (Rat.mul_nonneg (Rat.pow_nonneg ha0 (n:=h)) hn)
    grind
  · rw [Nat.min_eq_left (by omega : n≤h),Nat.min_eq_left (by omega : n≤h+1)]; exact Rat.le_refl

theorem width_mono (a : Rat) (h d n : Nat) (ha : 0≤a) (ha' : a≤1) (hn : d≤n) :
    score a n h≤score a d h := by
  induction n with
  | zero =>
    have e : d=0 := by omega
    rw [e]
    exact Rat.le_refl
  | succ n ih =>
    by_cases he : d=n+1
    · rw [he];exact Rat.le_refl
    · exact Rat.le_trans (score_width_slow a n h ha ha') (ih (by omega))

theorem budget_mono (a : Rat) (n g h : Nat) (ha : neutral≤a) (hg : g≤h) :
    score a n g≤score a n h := by
  induction h with
  | zero =>
    have e : g=0 := by omega
    rw [e]
    exact Rat.le_refl
  | succ h ih =>
    by_cases e : g=h+1
    · rw [e];exact Rat.le_refl
    · exact Rat.le_trans (ih (by omega)) (score_budget_fast a n h ha)

theorem best_read_cut (a : Rat) (n g d h : Nat) (ha : neutral≤a) (ha' : a≤1)
    (hd : d≤n) (hg : g≤h) : score a n g≤score a d h := by
  have h0 : 0≤neutral := by unfold neutral; grind
  have h1 : 0≤a := Rat.le_trans h0 ha
  exact Rat.le_trans (width_mono a g d n h1 ha' hd) (budget_mono a d g h ha hg)

def binTail (p : Rat) : Nat → Nat → Rat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,d+1 => p*binTail p n d + (1-p)*binTail p n (d+1)

theorem bin_bounds (p : Rat) (hp : 0≤p ∧ p≤1) (n d : Nat) :
    0≤binTail p n d ∧ binTail p n d≤1 := by
  induction n generalizing d with
  | zero => cases d <;> simp [binTail] <;> grind
  | succ n ih =>
    cases d with
    | zero => simp [binTail];grind
    | succ d =>
      have hq : 0≤1-p := by grind
      have h1 := Rat.mul_nonneg hp.1 (ih d).1
      have h2 := Rat.mul_nonneg hq (ih (d+1)).1
      have h3 := Rat.mul_le_mul_of_nonneg_left (ih d).2 hp.1
      have h4 := Rat.mul_le_mul_of_nonneg_left (ih (d+1)).2 hq
      simp only [binTail]
      grind

def avg {X : Type} (worlds : List X) (f : X → Rat) : Rat := (worlds.map f).sum

theorem avg_mono {X : Type} (xs : List X) (f g : X → Rat)
    (h : ∀ x ∈ xs, f x≤g x) : avg xs f≤avg xs g := by
  induction xs with
  | nil => simp [avg]
  | cons x xs ih =>
    have hl := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [avg,List.map_cons,List.sum_cons] at *
    grind

theorem scaled_count {X : Type} (xs : List X) (p : X → Bool) (a : Rat) :
    avg xs (fun x => if p x then a else 0) = a*(xs.countP p : Rat) := by
  induction xs with
  | nil => simp [avg]
  | cons x xs ih =>
    by_cases h : p x=true
    · simp [avg,h] at *;grind
    · have hh : p x=false := by cases he : p x <;> simp_all
      simp [avg,hh] at *
      grind

theorem mass_bound {X : Type} (xs : List X) (covered : X → Bool)
    (f : X → Rat) (B : Rat) (cap : Nat) (hB : 0≤B)
    (hc : xs.countP covered≤cap)
    (hf : ∀ j ∈ xs, covered j=true → f j≤B)
    (hn : ∀ j ∈ xs, covered j=false → f j=0) :
    avg xs f≤B*(cap:Rat) := by
  have h := avg_mono xs f (fun j => if covered j then B else 0) (by
    intro j hj
    cases hs : covered j
    · rw [hn j hj hs];simp
    · simpa [hs] using hf j hj hs)
  rw [scaled_count] at h
  have hc' : (xs.countP covered:Rat)≤(cap:Rat) := by exact_mod_cast hc
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left hc' hB)

end RobustRevision
