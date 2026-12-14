import Init

/- Rational finite spine: binary testing, compression, and finite nets. -/
namespace CausalGate
set_option maxHeartbeats 3000000

def tot {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  match xs with
  | [] => 0
  | x::ys => f x + tot ys f

theorem tot_add {α : Type} (xs : List α) (f g : α → Rat) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_sub {α : Type} (xs : List α) (f g : α → Rat) :
    tot xs (fun x => f x - g x) = tot xs f - tot xs g := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_scale {α : Type} (xs : List α) (r : Rat) (f : α → Rat) :
    tot xs (fun x => r * f x) = r * tot xs f := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_mono {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ x ∈ xs, f x ≤ g x) : tot xs f ≤ tot xs g := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs ih =>
    have hu := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [tot]; grind

theorem tot_congr {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g := by
  have h1 := tot_mono xs f g (fun a ha => by rw [h a ha]; exact Rat.le_refl)
  have h2 := tot_mono xs g f (fun a ha => by rw [h a ha]; exact Rat.le_refl)
  exact Rat.le_antisymm h1 h2

theorem tot_zero {α : Type} (xs : List α) : tot xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all only [tot] <;> grind

theorem tot_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [tot,tot_zero]
  | cons x xs ih => simp only [tot,ih,tot_add]

theorem sq_nn (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a:=x) (b:=0) with h|h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind
  · exact Rat.mul_nonneg h h

def best (f g : Rat) : Rat := min f g / 2

theorem test_lower (f g t : Rat) (h : 0 ≤ t) (h' : t ≤ 1) :
    best f g ≤ (t * f + (1-t) * g)/2 := by
  unfold best
  rw [Rat.min_def]; split
  · have := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ g - f by grind); grind
  · have := Rat.mul_nonneg h (show 0 ≤ f - g by grind); grind

theorem test_achieve (f g : Rat) :
    ∃ t : Rat, (t = 0 ∨ t = 1) ∧ best f g = (t*f+(1-t)*g)/2 := by
  unfold best
  rw [Rat.min_def]; split
  · exact ⟨1, Or.inr rfl, by grind⟩
  · exact ⟨0, Or.inl rfl, by grind⟩

theorem best_id (f g : Rat) :
    4 * best f g = f + g - (f - g).abs := by
  unfold best
  rw [Rat.min_def]; split
  · rw [Rat.abs_of_nonpos (show f - g ≤ 0 by grind)]; grind
  · rw [Rat.abs_of_nonneg (show 0 ≤ f - g by grind)]; grind

theorem grouped_id {α : Type} (xs : List α) (f g : α → Rat) :
    4 * tot xs (fun x => best (f x) (g x)) =
    tot xs f + tot xs g - tot xs (fun x => (f x - g x).abs) := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs ih => have h := best_id (f x) (g x); simp only [tot]; grind

theorem lost_distance {α β : Type} (xs : List α) (ys : List β)
    (f g : α → Rat) (F G : β → Rat) (hf : tot xs f = tot ys F) (hg : tot xs g = tot ys G) :
    4 * (tot ys (fun y => best (F y) (G y)) - tot xs (fun x => best (f x) (g x))) =
      tot xs (fun x => (f x - g x).abs) - tot ys (fun y => (F y - G y).abs) := by
  have h := grouped_id xs f g
  have h' := grouped_id ys F G
  grind

theorem lift_net {X : Type} (d e : X → X → Rat) (centers : List X) (r gap : Rat)
    (hc : ∀ x, ∃ y ∈ centers, e x y ≤ r)
    (h : ∀ x y, d x y - e x y ≤ 4 * gap) :
    ∀ x, ∃ y ∈ centers, d x y ≤ r + 4 * gap := by
  intro x
  obtain ⟨y,hy,he⟩ := hc x
  exact ⟨y,hy, by have := h x y; grind⟩

theorem contract_net {X : Type} (d : X → X → Rat) (e : X → Rat) (centers : List X)
    (r gap : Rat) (hc : ∀ x, ∃ y ∈ centers, d x y ≤ r)
    (hg : ∀ y ∈ centers, e y ≤ gap)
    (h : ∀ x y, e x ≤ e y + 2 * d x y) :
    ∀ x, e x ≤ gap + 2 * r := by
  intro x
  obtain ⟨y,hy,he⟩ := hc x
  have := hg y hy
  have := h x y
  grind

end CausalGate
