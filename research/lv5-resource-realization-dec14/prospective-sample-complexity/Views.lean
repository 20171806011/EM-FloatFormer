import Prospective
/-! Affine pushed-forward probability weights and exact Walsh cancellations. -/
namespace ProspectiveGap
set_option maxHeartbeats 3000000

def intSum {A : Type} (xs : List A) (f : A → Int) : Int :=
  match xs with
  | [] => 0
  | x::xs => f x+intSum xs f

theorem sum_zero {A : Type} (xs : List A) : intSum xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [intSum,ih]

theorem affine_push {A : Type} (xs : List A) (w f g : A → Int)
    (ρ ell : Int) :
    intSum xs (fun x => w x+ρ*f x+ell*g x) =
      intSum xs w + ρ*intSum xs f + ell*intSum xs g := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih =>
    simp only [intSum,ih,Int.mul_add]
    ac_rfl

theorem erased_view_independent {A : Type} (xs : List A) (w f g : A → Int)
    (ρ₁ ρ₂ ell₁ ell₂ : Int) (hf : intSum xs f=0) (hg : intSum xs g=0) :
    intSum xs (fun x => w x+ρ₁*f x+ell₁*g x) =
      intSum xs (fun x => w x+ρ₂*f x+ell₂*g x) := by
  rw [affine_push,affine_push,hf,hg]
  simp

theorem view_erases_shortcut {A : Type} (xs : List A) (w f g : A → Int)
    (ρ ell₁ ell₂ : Int) (hg : intSum xs g=0) :
    intSum xs (fun x => w x+ρ*f x+ell₁*g x) =
      intSum xs (fun x => w x+ρ*f x+ell₂*g x) := by
  rw [affine_push,affine_push,hg]
  simp

theorem view_erases_parity {A : Type} (xs : List A) (w f g : A → Int)
    (ρ₁ ρ₂ ell : Int) (hf : intSum xs f=0) :
    intSum xs (fun x => w x+ρ₁*f x+ell*g x) =
      intSum xs (fun x => w x+ρ₂*f x+ell*g x) := by
  rw [affine_push,affine_push,hf]
  simp

def walsh (used : List Bool) : Int :=
  match used with
  | [] => 1
  | u::us => (if u then 0 else 2)*walsh us

theorem nonempty_walsh_zero (m : List Bool) (h : true∈m) : walsh m=0 := by
  induction m with
  | nil => simp at h
  | cons b bs ih =>
    cases b
    · have h' : true∈bs := by simpa using h
      simp [walsh,ih h']
    · simp [walsh]

theorem empty_walsh (m : List Bool) (h : true∉m) :
    walsh m=(2:Int)^m.length := by
  induction m with
  | nil => simp [walsh]
  | cons b bs ih =>
    cases b
    · have h' : true∉bs := by simpa using h
      simp [walsh,ih h',Int.pow_succ,Int.mul_comm]
    · simp at h

theorem multiply_two_polarities (D R : Int) :
    (D+R)*(D-R)=D*D-R*R := by
  rw [Int.add_mul,Int.mul_sub,Int.mul_sub]
  have h := Int.mul_comm D R
  omega

theorem sum_two_polarities (D R : Int) :
    (D+R)+(D-R)=2*D := by omega

end ProspectiveGap
