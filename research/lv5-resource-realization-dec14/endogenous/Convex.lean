import Coverage
/- Integer surrogate for the separable count-allocation dual. Scaling
   rational costs clears denominators; logarithmic application written. -/
namespace Steering
set_option maxHeartbeats 2000000

def totalI {I : Type} (xs : List I) (f : I → Int) : Int := (xs.map f).sum

theorem totalI_cons {I : Type} (i : I) (xs : List I) (f : I → Int) :
    totalI (i::xs) f = f i + totalI xs f := by simp [totalI]

theorem totalI_add {I : Type} (xs : List I) (f g : I → Int) :
    totalI xs (fun i => f i+g i)=totalI xs f+totalI xs g := by
  induction xs with
  | nil => simp [totalI]
  | cons i xs ih => rw [totalI_cons,totalI_cons,totalI_cons,ih]; omega

theorem totalI_sub {I : Type} (xs : List I) (f g : I → Int) :
    totalI xs (fun i => f i-g i)=totalI xs f-totalI xs g := by
  induction xs with
  | nil => simp [totalI]
  | cons i xs ih => rw [totalI_cons,totalI_cons,totalI_cons,ih]; omega

theorem totalI_scale {I : Type} (xs : List I) (f : I → Int) (k : Int) :
    totalI xs (fun i => k*f i)=k*totalI xs f := by
  induction xs with
  | nil => simp [totalI]
  | cons i xs ih => rw [totalI_cons,totalI_cons,ih,Int.mul_add]

theorem totalI_const {I : Type} (xs : List I) (k : Int) :
    totalI xs (fun _ => k)=(xs.length:Int)*k := by
  induction xs with
  | nil => simp [totalI]
  | cons i xs ih => rw [totalI_cons,ih,List.length_cons];grind

theorem totalI_mono {I : Type} (xs : List I) (f g : I → Int)
    (h : ∀ i, i ∈ xs → f i ≤ g i) : totalI xs f ≤ totalI xs g := by
  induction xs with
  | nil => simp [totalI]
  | cons i xs ih =>
    rw [totalI_cons,totalI_cons]
    exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

def primitive (d : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => primitive d n + d n

theorem sub_threshold (d : Nat → Int) (level : Int) (x u : Nat)
    (h : x ≤ u) (hl : ∀ j, j < u → d j ≤ level) :
    primitive d u - level*u ≤ primitive d x - level*x := by
  induction u with
  | zero =>
    have e : x=0 := by omega
    simp [e,primitive]
  | succ u ih =>
    by_cases he : x=u+1
    · simp [he]
    · have h1 := ih (by omega) (fun j hj => hl j (by omega))
      have h2 := hl u (by omega)
      simp only [primitive]
      grind

theorem above_threshold (d : Nat → Int) (level : Int) (x u : Nat)
    (h : u ≤ x) (N : Nat) (hn : x ≤ N)
    (hr : ∀ j, u ≤ j → j < N → level ≤ d j) :
    primitive d u - level*u ≤ primitive d x - level*x := by
  induction x with
  | zero =>
    have e : u=0 := by omega
    simp [e,primitive]
  | succ x ih =>
    by_cases he : u=x+1
    · simp [he]
    · have h1 := ih (by omega) (by omega)
      have h2 := hr x (by omega) (by omega)
      simp only [primitive]
      grind

theorem pin (d : Nat → Int) (level : Int) (N u : Nat)
    (_hu : u ≤ N) (hl : ∀ j, j < u → d j ≤ level)
    (hr : ∀ j, u ≤ j → j < N → level ≤ d j)
    (x : Nat) (hx : x ≤ N) :
    primitive d u - level*u ≤ primitive d x - level*x := by
  by_cases h : x ≤ u
  · exact sub_threshold d level x u h hl
  · exact above_threshold d level x u (by omega) N hx hr

theorem allocation_opt {I : Type} (ids : List I) (d : I → Nat → Int)
    (N : Nat) (u x : I → Nat) (level : Int)
    (he : totalI ids (fun i => (u i:Int))=totalI ids (fun i => (x i:Int)))
    (hu : ∀ i ∈ ids, u i ≤ N) (hx : ∀ i ∈ ids, x i ≤ N)
    (hl : ∀ i ∈ ids, ∀ j, j < u i → d i j ≤ level)
    (hr : ∀ i ∈ ids, ∀ j, u i ≤ j → j < N → level ≤ d i j) :
    totalI ids (fun i => primitive (d i) (u i)) ≤
      totalI ids (fun i => primitive (d i) (x i)) := by
  have hh := totalI_mono ids
    (fun i => primitive (d i) (u i) - level*(u i))
    (fun i => primitive (d i) (x i) - level*(x i)) (by
      intro i hi
      exact pin (d i) level N (u i) (hu i hi) (hl i hi) (hr i hi) (x i) (hx i hi))
  simp only [totalI_sub,totalI_scale,he] at hh
  omega

/-- Abstract envelope over common multipliers. Each multiplier supplies
    an affine lower bound in the cheap-bin count. -/
def HasDual (F : Nat → Int) :=
  ∀ n, ∃ a b : Int, F n = a*n+b ∧ ∀ i, a*i+b ≤ F i

theorem second_difference (F : Nat → Int) (h : HasDual F) (n : Nat) :
    F (n+1) - F n ≤ F (n+2) - F (n+1) := by
  obtain ⟨a,b,hn,hL⟩ := h (n+1)
  have h1 := hL n
  have h2 := hL (n+2)
  grind

theorem slope_mono (F : Nat → Int)
    (h : ∀ n, F (n+1) - F n ≤ F (n+2) - F (n+1)) (a b : Nat) (hab : a ≤ b) :
    F (a+1) - F a ≤ F (b+1) - F b := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    rw [e]
    exact Int.le_refl _
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]; exact Int.le_refl _
    · have l := ih (by omega)
      have r := h b
      rw [show b+2=b+1+1 by omega] at r
      omega

theorem support_left (F : Nat → Int) (a : Nat)
    (h : ∀ i, i ≤ a → F (i+1)-F i ≤ F (a+1)-F a)
    (r : Nat) (hr : r ≤ a) :
    F a + ((a-r:Nat):Int)*(-(F (a+1)-F a)) ≤ F r := by
  have g : ∀ j, j ≤ a →
      F a - (j:Int)*(F (a+1)-F a) ≤ F (a-j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hh
      have a1 := ih (by omega)
      have a2 := h (a-(j+1)) (by omega)
      rw [show a-(j+1)+1=a-j by omega] at a2
      grind
  have g' := g (a-r) (by omega)
  rw [show a-(a-r)=r by omega] at g'
  grind

theorem support_right (F : Nat → Int) (a : Nat)
    (h : ∀ i, a ≤ i → F (a+1)-F a ≤ F (i+1)-F i)
    (r : Nat) (hr : a ≤ r) :
    F a + ((r-a:Nat):Int)*(F (a+1)-F a) ≤ F r := by
  have g : ∀ j : Nat, F a + (j:Int)*(F (a+1)-F a) ≤ F (a+j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a2 := h (a+j) (by omega)
      rw [show a+j+1=a+(j+1) by omega] at a2
      grind
  have g' := g (r-a)
  rwa [show a+(r-a)=r by omega] at g'

theorem adjacent_support (F : Nat → Int)
    (h : ∀ n, F (n+1) - F n ≤ F (n+2) - F (n+1)) (a r : Nat) :
    F a + ((r:Int)-a)*(F (a+1)-F a) ≤ F r := by
  by_cases ha : a ≤ r
  · have hh := support_right F a (slope_mono F h a) r ha
    rw [Int.ofNat_sub ha] at hh
    exact hh
  · have hh := support_left F a (fun i hi => slope_mono F h i a hi) r (by omega)
    rw [Int.ofNat_sub (by omega : r ≤ a)] at hh
    grind

theorem balanced_lower (F : Nat → Int)
    (h : ∀ n, F (n+1)-F n ≤ F (n+2)-F (n+1))
    (degrees : List Nat) (a r : Nat)
    (hc : totalI degrees (fun i => (i:Int)) = (degrees.length:Int)*a+r) :
    ((degrees.length:Int)-r)*F a + (r:Int)*F (a+1) ≤ totalI degrees F := by
  have hh := totalI_mono degrees
    (fun i => F a + (F (a+1)-F a)*((i:Int)-a)) F (by
      intro i _
      have := adjacent_support F h a i
      grind)
  rw [totalI_add,totalI_const,totalI_scale,totalI_sub,totalI_const,hc] at hh
  grind

end Steering
