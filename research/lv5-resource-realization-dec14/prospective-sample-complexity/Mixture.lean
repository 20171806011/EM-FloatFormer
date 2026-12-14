import Sensing
/-! Exact diagonal-plus-baseline arithmetic for a finite alternative mixture.
    Off-diagonal score products stay at baseline through n independent groups. -/
namespace ProspectiveGap
set_option maxHeartbeats 3000000

def natSum {A : Type} (l : List A) (f : A → Nat) : Nat :=
  match l with
  | [] => 0
  | x::xs => f x+natSum xs f

def countAt (l : List Nat) (j : Nat) : Nat :=
  match l with
  | [] => 0
  | i::is => (if i=j then 1 else 0)+countAt is j

theorem countAt_absent (l : List Nat) (j : Nat) (h : j∉l) : countAt l j=0 := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    have hi : i≠j := fun e => h (by simp [e])
    have hn : j∉is := fun e => h (by simp [e])
    simp [countAt,hi,ih hn]

theorem countAt_present (l : List Nat) (j : Nat) (nd : l.Nodup) (h : j∈l) :
    countAt l j=1 := by
  induction l with
  | nil => simp at h
  | cons i is ih =>
    rw [List.nodup_cons] at nd
    by_cases hi : i=j
    · subst i
      simp [countAt,countAt_absent is j nd.1]
    · have hj : j∈is := by
        rcases List.mem_cons.mp h with he | he
        · exact False.elim (hi he.symm)
        · exact he
      simp [countAt,hi,ih nd.2 hj]

theorem const_natSum {A : Type} (l : List A) (a : Nat) :
    natSum l (fun _ => a)=l.length*a := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih => simp [natSum,ih,Nat.succ_mul,Nat.add_comm]

theorem same_natSum {A : Type} (l : List A) (f g : A → Nat)
    (h : ∀ a ∈ l, f a=g a) : natSum l f=natSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [natSum,h x (by simp),ih (fun a ha => h a (by simp [ha]))]

theorem row_diag (l : List Nat) (diagExtra base j : Nat) :
    natSum l (fun i => base+(if i=j then diagExtra else 0)) =
       l.length*base+countAt l j*diagExtra := by
  induction l with
  | nil => simp [natSum,countAt]
  | cons i is ih =>
    by_cases h : i=j
    · simp only [natSum,ih,h,↓reduceIte,countAt,List.length_cons,Nat.succ_mul,
        Nat.add_mul]
      ac_rfl
    · simp only [natSum,ih,h,↓reduceIte,countAt,List.length_cons,Nat.succ_mul,
        Nat.zero_add,Nat.add_zero]
      ac_rfl

theorem mixture_gram (l : List Nat) (nd : l.Nodup) (base diagExtra : Nat) :
    natSum l (fun j => natSum l (fun i => base+(if i=j then diagExtra else 0))) =
      l.length*l.length*base+l.length*diagExtra := by
  rw [same_natSum l _ (fun _ => l.length*base+diagExtra) (fun j hj => by
    rw [row_diag,countAt_present l j nd hj,Nat.one_mul]),
    const_natSum,Nat.mul_add,← Nat.mul_assoc]

theorem diag_product (d a n : Nat) :
    d^n+( (d+a)^n-d^n )=(d+a)^n := by
  have h : d^n≤(d+a)^n := Nat.pow_le_pow_left (show d≤d+a by omega) n
  omega

theorem power_mask_mixture (l : List Nat) (h : l.Nodup) (d a n : Nat) :
    natSum l (fun j => natSum l (fun i => (d+(if i=j then a else 0))^n)) =
      l.length*l.length*d^n + l.length*((d+a)^n-d^n) := by
  let ex := (d+a)^n-d^n
  have equalRows : ∀ j ∈ l,
      natSum l (fun i => (d+(if i=j then a else 0))^n) =
      natSum l (fun i => d^n+(if i=j then ex else 0)) := by
    intro j _
    apply same_natSum
    intro i _
    by_cases hij : i=j
    · simp [hij,ex,diag_product d a n]
    · simp [hij]
  rw [same_natSum l _ _ equalRows,mixture_gram l h]

end ProspectiveGap
