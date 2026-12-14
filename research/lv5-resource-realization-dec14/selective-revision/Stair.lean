import Footprint
/- Exact rational part of the supported-direction criterion and safe
   interpolation in the relative interior of a declared support. -/
namespace Revision
set_option maxHeartbeats 2000000

abbrev Vec (X : Type) := X → Rat

variable {X V : Type}

def dot (xs : List X) (u v : Vec X) : Rat := (xs.map (fun i => u i*v i)).sum

def cost (xs : List X) (read : V → Vec X) (u : Vec X) (v : V) : Rat :=
  dot xs (read v) u

theorem dot_add (xs : List X) (u p q : Vec X) :
    dot xs u (fun i => p i+q i)=dot xs u p+dot xs u q := by
  induction xs with
  | nil => simp [dot] <;> grind
  | cons i xs ih =>
    simp only [dot,List.map_cons,List.sum_cons] at *
    grind

theorem dot_sub (xs : List X) (u p q : Vec X) :
    dot xs u (fun i => p i-q i)=dot xs u p-dot xs u q := by
  induction xs with
  | nil => simp [dot] <;> grind
  | cons i xs ih =>
    simp only [dot,List.map_cons,List.sum_cons] at *
    grind

theorem dot_scale (xs : List X) (u p : Vec X) (c : Rat) :
    dot xs u (fun i => c*p i)=c*dot xs u p := by
  induction xs with
  | nil => simp [dot] <;> grind
  | cons i xs ih =>
    simp only [dot,List.map_cons,List.sum_cons] at *
    grind

def direction (xs : List X) (read : V → Vec X) (guard : V → Prop)
    (writes : List V) (u : Vec X) : Prop :=
  dot xs (fun _ => 1) u=0 ∧
  (∀ v, guard v → cost xs read u v=0) ∧
  (∀ v, v∉writes → cost xs read u v=0)

theorem direction_scale (xs : List X) (read : V → Vec X) (guard : V → Prop)
    (writes : List V) (u : Vec X) (c : Rat)
    (h : direction xs read guard writes u) :
    direction xs read guard writes (fun i => c*u i) := by
  refine ⟨?_,?_,?_⟩
  · rw [dot_scale,h.1];grind
  · intro v hv
    have hh := h.2.1 v hv
    unfold cost at *
    rw [dot_scale,hh];grind
  · intro v hv
    have hh := h.2.2 v hv
    unfold cost at *
    rw [dot_scale,hh];grind

theorem move_detected (xs : List X) (read : V → Vec X) (guard : V → Prop)
    (writes : List V) (p q : Vec X)
    (hm : dot xs (fun _ => 1) q=dot xs (fun _ => 1) p)
    (hn : ∀ v, guard v → cost xs read q v=cost xs read p v)
    (hw : ∀ v, v∉writes → cost xs read q v=cost xs read p v) :
    direction xs read guard writes (fun i => q i-p i) := by
  refine ⟨?_,?_,?_⟩
  · rw [dot_sub,hm];grind
  · intro v hv; have h := hn v hv; unfold cost at *;rw [dot_sub,h];grind
  · intro v hv; have h := hw v hv; unfold cost at *;rw [dot_sub,h];grind

def sumVec (moves : List (Vec X)) (i : X) :=
  (moves.map (fun u => u i)).sum

inductive Chain (xs : List X) (read : V → Vec X) (guard : V → Prop) :
    Vec X → Vec X → List (List V × Vec X) → Prop
  | stay (p : Vec X) : Chain xs read guard p p []
  | next {p m q : Vec X} {W : List V} {tail : List (List V × Vec X)} :
      direction xs read guard W (fun i => m i-p i) →
      Chain xs read guard m q tail →
      Chain xs read guard p q ((W,fun i => m i-p i)::tail)

theorem trace_sum (xs : List X) (read : V → Vec X) (guard : V → Prop)
    {p q : Vec X} {ms : List (List V × Vec X)}
    (h : Chain xs read guard p q ms) (x : X) :
    sumVec (ms.map Prod.snd) x=q x-p x := by
  induction h with
  | stay _ => simp [sumVec];grind
  | next _ _ ih =>
    simp only [List.map_cons,sumVec,List.sum_cons] at *
    grind

def segment (p q : Vec X) (t : Rat) (x : X) :=
  (1-t)*p x + t*q x

theorem segment_floor (p q : Vec X) (t gap : Rat)
    (ht : 0 ≤ t ∧ t ≤ 1) (h : ∀ x, gap ≤ p x ∧ gap≤q x) (x : X) :
    gap ≤ segment p q t x := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (h x).1 (show 0≤1-t by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left (h x).2 ht.1
  unfold segment
  grind

theorem stair_positive (p q delta : Vec X) (t gap c : Rat)
    (ht : 0 ≤ t ∧ t ≤ 1) (h : ∀ x, gap≤p x ∧ gap≤q x)
    (hl : c<gap) (hd : ∀ x, -c≤delta x) (x : X) :
    0 < segment p q t x + delta x := by
  have h1 := segment_floor p q t gap ht h x
  have h2 := hd x
  grind

theorem adds_inside (xs : List X) (read : V → Vec X) (pr : V → Prop)
    (p u : Vec X) (W : List V) (c : Rat)
    (hu : direction xs read pr W u) :
    (dot xs (fun _ => 1) (fun x => p x+c*u x) = dot xs (fun _ => 1) p) ∧
    (∀ v, pr v → cost xs read (fun x => p x+c*u x) v=cost xs read p v) ∧
    ∀ v, v∉W → cost xs read (fun x => p x+c*u x) v=cost xs read p v := by
  have hu' := direction_scale xs read pr W u c hu
  refine ⟨?_,?_,?_⟩
  · rw [dot_add,hu'.1];grind
  · intro v hv
    have he := hu'.2.1 v hv
    unfold cost at *
    rw [dot_add,he];grind
  · intro v hv
    have he := hu'.2.2 v hv
    unfold cost at *
    rw [dot_add,he];grind

theorem loop_endpoint (p q : Vec X) (xs : List (Vec X)) (t s : Rat)
    (hs : ∀ x, sumVec xs x=q x-p x) (x : X) :
    segment p q t x + s*sumVec xs x = segment p q (t+s) x := by
  rw [hs x]
  unfold segment
  grind

end Revision
