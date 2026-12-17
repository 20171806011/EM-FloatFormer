import Std
/-! Bounded rational certificates for the independent causal-tree audit.
    Probability construction, concentration and normal limits remain written. -/
namespace ConeAudit
set_option maxHeartbeats 3000000

def pos (x : Rat) := if 0 ≤ x then x else 0

theorem pos_nonneg (x : Rat) : 0 ≤ pos x := by unfold pos; split <;> grind

theorem pos_eq (x : Rat) (h : 0 ≤ x) : pos x = x := ite_eq_left h
theorem pos_zero (x : Rat) (h : x ≤ 0) : pos x = 0 := by
  unfold pos
  by_cases hh : 0 ≤ x
  · rw [ite_eq_left hh]; grind
  · exact ite_eq_right hh

def sq (x : Rat) := x*x

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn := Rat.mul_nonneg (by grind : 0 ≤ -x) (by grind : 0 ≤ -x)
    unfold sq; grind

theorem positive_part_step (a d : Rat) :
    sq (pos (a+d)) ≤ sq (pos a)+2*(pos a)*d+sq d := by
  by_cases ha : 0 ≤ a
  · rw [pos_eq _ ha]
    by_cases hp : 0 ≤ a+d
    · rw [pos_eq _ hp]; unfold sq; grind
    · rw [pos_zero _ (by grind)]
      have h := sq_nonneg (a+d)
      unfold sq at *
      grind
  · rw [pos_zero a (by grind)]
    by_cases hp : 0 ≤ a+d
    · rw [pos_eq _ hp]
      have hm := Rat.mul_nonneg (by grind : 0 ≤ -a) (by grind : 0 ≤ a+2*d)
      unfold sq; grind
    · rw [pos_zero _ (by grind)]
      have := sq_nonneg d
      unfold sq at *
      grind

theorem approach_increment (a b x y : Rat) (h : pos a*x + pos b*y ≤ 0) :
    sq (pos (a+x))+sq (pos (b+y)) ≤ sq (pos a)+sq (pos b)+sq x+sq y := by
  have hx := positive_part_step a x
  have hy := positive_part_step b y
  grind

theorem heavy_mean_tail_arithmetic (m e : Rat) (hm : 1 ≤ m) (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    sq (m-1+e) ≥ sq e*m := by
  have hm1 := Rat.mul_nonneg (by grind : 0 ≤ m-1) (by grind : 0 ≤ 2-e)
  have h := Rat.mul_nonneg hm1 h0
  have ht := sq_nonneg (m-1)
  unfold sq at *
  grind

def clip (x : Rat) := if x ≤ 1 then x else 1

theorem clip_nonloss (z0 d t z : Rat) (h0 : z0 ≤ 1) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hz : z0-t*d ≤ z) : z0-t*d ≤ clip z := by
  have := Rat.mul_nonneg ht hd
  by_cases h : z ≤ 1
  · rw [clip,ite_eq_left h]; exact hz
  · rw [clip,ite_eq_right h]; grind

theorem clipped_path (z : Nat → Rat) (d : Rat) (hz : z 0 ≤ 1) (hd : 0 ≤ d)
    (ht : ∀ n, clip (z n)-d ≤ z (n+1)) (n : Nat) :
    z 0-(n:Rat)*d ≤ z n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have h := clip_nonloss (z 0) d (n:Rat) (z n) hz hd (Rat.natCast_nonneg (a:=n)) ih
    have hu := ht n
    rw [Rat.natCast_add]
    grind

def tot {A : Type} (l : List A) (f : A → Rat) : Rat :=
  match l with
  | [] => 0
  | x::xs => f x+tot xs f

theorem tot_sum {A : Type} (l : List A) (f g : A → Rat) :
    tot l (fun x => f x+g x) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]; grind
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_scale {A : Type} (l : List A) (a : Rat) (f : A → Rat) :
    tot l (fun x => a*f x) = a*tot l f := by
  induction l with
  | nil => simp [tot]
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_mono {A : Type} (l : List A) (f g : A → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) : tot l f ≤ tot l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [tot]
    have hh := h x (by simp)
    have htail := ih (fun z hz => h z (by simp [hz]))
    grind

theorem deficit_bound (L R e : Rat) (hR : R ≤ 1) (he : 0 ≤ e) (hL : R-e ≤ L) :
    pos (1-L) ≤ 1-R+e := by
  by_cases h : 0 ≤ 1-L
  · rw [pos_eq _ h]; grind
  · rw [pos_zero _ (by grind)]; grind

theorem uniform_to_test {A : Type} (l : List A) (P L R : A → Rat) (e : Rat)
    (hp : ∀ x ∈ l, 0 ≤ P x) (hr : ∀ x ∈ l, R x ≤ 1)
    (hn : tot l P = 1) (he : 0 ≤ e)
    (hL : ∀ x ∈ l, R x-e ≤ L x) :
    tot l (fun x => P x*pos (1-L x)) ≤ e+tot l (fun x => P x*(1-R x)) := by
  have hh := tot_mono l (fun x => P x*pos (1-L x)) (fun x => P x*(1-R x)+e*P x)
    (by
      intro x hx
      have hv := Rat.mul_le_mul_of_nonneg_left (deficit_bound (L x) (R x) e (hr x hx) he (hL x hx))
        (hp x hx)
      grind)
  rw [tot_sum,tot_scale,hn,Rat.mul_one] at hh
  grind

theorem fresh_seed_visibility_counterexample :
    (1:Rat)/2*(3/4-1/2)+(1/2)*(3/4-1/2) = 1/4 := by decide +kernel

theorem posterior_book_covariance :
    (3:Rat)/8-(5/8)*(5/8) = -(1:Rat)/64 := by decide +kernel

end ConeAudit
