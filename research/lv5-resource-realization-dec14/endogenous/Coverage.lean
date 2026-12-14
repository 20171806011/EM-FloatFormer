import Std
/- Algebraic core of a retained label selecting a navigation route.
   Its finite captured profile is shared across all late losses. -/
namespace Steering
set_option maxHeartbeats 1700000

def weight {I : Type} (xs : List I) (w : I → Rat) := (xs.map w).sum

theorem weight_zero {I : Type} (xs : List I) :
    weight xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [weight] <;> grind

theorem weight_cons {I : Type} (x : I) (xs : List I) (w : I → Rat) :
    weight (x::xs) w = w x + weight xs w := by simp [weight]

theorem weight_scale {I : Type} (xs : List I) (w : I → Rat) (a : Rat) :
    weight xs (fun i => a*w i) = a*weight xs w := by
  induction xs with
  | nil => simp [weight] <;> grind
  | cons x xs ih => rw [weight_cons,weight_cons,ih]; grind

theorem weight_add {I : Type} (xs : List I) (f g : I → Rat) :
    weight xs (fun i => f i+g i) = weight xs f+weight xs g := by
  induction xs with
  | nil => simp [weight] <;> grind
  | cons x xs ih => rw [weight_cons,weight_cons,weight_cons,ih];grind

theorem weight_sub {I : Type} (xs : List I) (f g : I → Rat) :
    weight xs (fun i => f i-g i) = weight xs f-weight xs g := by
  induction xs with
  | nil => simp [weight] <;> grind
  | cons x xs ih => rw [weight_cons,weight_cons,weight_cons,ih];grind

theorem weight_swap {I J : Type} (xs : List I) (ys : List J)
    (f : I → J → Rat) :
    weight xs (fun i => weight ys (f i)) = weight ys (fun j => weight xs (fun i => f i j)) := by
  induction xs with
  | nil => simp [weight]; exact (weight_zero ys).symm
  | cons x xs ih => simp only [weight_cons]; rw [ih,weight_add]

theorem weight_mono {I : Type} (xs : List I) (f g : I → Rat)
    (h : ∀ i ∈ xs, f i ≤ g i) : weight xs f ≤ weight xs g := by
  induction xs with
  | nil => simp [weight] <;> grind
  | cons x xs ih =>
    rw [weight_cons,weight_cons]
    have a := h x (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    grind

theorem route_cap {A : Type} (routes : List (List A)) (K h : Nat)
    (hn : routes.length ≤ K) (hm : ∀ r ∈ routes, r.length ≤ h) :
    routes.flatten.length ≤ K*h := by
  have hc : routes.flatten.length ≤ routes.length*h := by
    clear hn
    induction routes with
    | nil => simp
    | cons r rs ih =>
      have hr := hm r (by simp)
      have htail := ih (fun l hl => hm l (by simp [hl]))
      simp only [List.flatten_cons,List.length_cons,List.length_append,Nat.add_mul,Nat.one_mul]
      omega
  exact Nat.le_trans hc (Nat.mul_le_mul_right h hn)

variable {I J T : Type}

def average (cases : List J) (w : J → Rat) (f : J → I → Rat) (i : I) : Rat :=
  weight cases (fun j => w j * f j i)

def bill (ids : List I) (c f : I → Rat) : Rat :=
  weight ids (fun i => c i*(1-f i))

theorem average_bill (ids : List I) (cases : List J) (w : J → Rat)
    (f : J → I → Rat) (c : I → Rat)
    (h : weight cases w = 1) :
    weight cases (fun j => w j*bill ids c (f j)) =
    bill ids c (average cases w f) := by
  unfold bill average
  have hh : (fun j => w j * weight ids (fun i => c i*(1-f j i))) =
      fun j => weight ids (fun i => w j*(c i*(1-f j i))) := by
    funext j
    rw [weight_scale]
  rw [hh,weight_swap]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i _
  change weight cases (fun j => w j*(c i*(1-f j i))) =
    c i*(1-weight cases (fun j => w j*f j i))
  have hh' : (fun j => w j*(c i*(1-f j i))) =
      fun j => c i*(w j - w j*f j i) := by
    funext j
    grind
  rw [hh',weight_scale,weight_sub,h]

theorem average_valid (ids : List I) (cases : List J) (w : J → Rat)
    (f : J → I → Rat) (K : Rat) (hw : ∀ j ∈ cases, 0 ≤ w j)
    (hn : weight cases w = 1)
    (hb : ∀ j ∈ cases, weight ids (f j) ≤ K)
    (hu : ∀ j ∈ cases, ∀ i, 0 ≤ f j i ∧ f j i ≤ 1) :
    (∀ i, 0 ≤ average cases w f i ∧ average cases w f i ≤ 1) ∧
    weight ids (average cases w f) ≤ K := by
  constructor
  · intro i
    unfold average
    have h1 := weight_mono cases (fun _ => 0) (fun j => w j*f j i)
      (by intro j hj; exact Rat.mul_nonneg (hw j hj) (hu j hj i).1)
    rw [weight_zero] at h1
    have h2 := weight_mono cases (fun j => w j*f j i) w (by
      intro j hj
      have g := Rat.mul_le_mul_of_nonneg_left (hu j hj i).2 (hw j hj)
      simpa using g)
    rw [hn] at h2
    exact ⟨h1,h2⟩
  · unfold average
    rw [weight_swap]
    have hh : (fun j => weight ids (fun i => w j*f j i)) =
        (fun j => w j*weight ids (f j)) := by
      funext j
      rw [weight_scale]
    rw [hh]
    have g := weight_mono cases (fun j => w j*weight ids (f j)) (fun j => K*w j) (by
      intro j hj
      have g := Rat.mul_le_mul_of_nonneg_left (hb j hj) (hw j hj)
      grind)
    rw [weight_scale,hn] at g
    simpa using g

theorem shared_profile (ids : List I) (cases : List J) (w : J → Rat)
    (f : J → I → Rat) (K floor missing : Rat)
    (price : T → I → Rat) (limit : T → Rat)
    (hw : ∀ j ∈ cases, 0 ≤ w j) (hn : weight cases w = 1)
    (hb : ∀ j ∈ cases, weight ids (f j) ≤ K)
    (hu : ∀ j ∈ cases, ∀ i, 0 ≤ f j i ∧ f j i ≤ 1)
    (hc : ∀ t i, 0 ≤ price t i) (hm : floor ≤ missing)
    (hr : ∀ t, missing * weight cases (fun j => w j*bill ids (price t) (f j)) ≤ limit t) :
    ∃ g : I → Rat, (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ weight ids g ≤ K ∧
      ∀ t, floor*bill ids (price t) g ≤ limit t := by
  have g := average_valid ids cases w f K hw hn hb hu
  refine ⟨average cases w f,g.1,g.2,?_⟩
  intro t
  have he := hr t
  rw [average_bill ids cases w f _ hn] at he
  have hp := weight_mono ids (fun _ => 0)
      (fun i => price t i*(1-average cases w f i)) (by
    intro i _
    have hd := (g.1 i).2
    exact Rat.mul_nonneg (hc t i) (by grind))
  rw [weight_zero] at hp
  unfold bill at *
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hm hp) he

end Steering
