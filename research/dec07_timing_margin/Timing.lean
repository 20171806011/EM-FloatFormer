import Std

namespace TimestampMargin

-- Each pair contains a weight at the current time and the outgoing increment.
abbrev Edges := List (Int × Int)

def total : Edges → Int
  | [] => 0
  | (w,_)::xs => w+total xs

def endLevel (z : Int) : Edges → Int
  | [] => z
  | (_,d)::xs => endLevel (z+d) xs

def direct (z : Int) : Edges → Int
  | [] => 0
  | (w,d)::xs => w*z+direct (z+d) xs

def charge (p : Int) : Edges → Int
  | [] => 0
  | (w,d)::xs => (p+w)*d+charge (p+w) xs

theorem by_parts (p z : Int) (xs : Edges) :
    direct z xs = (p+total xs)*endLevel z xs-p*z-charge p xs := by
  induction xs generalizing p z with
  | nil => simp [direct,total,endLevel,charge]
  | cons a xs ih =>
    obtain ⟨w,d⟩ := a
    simp only [direct,total,endLevel,charge]
    rw [ih (p+w) (z+d)]
    simp only [Int.add_mul, Int.mul_add]
    omega

theorem zero_total (z : Int) (xs : Edges) (hz : total xs=0) :
    direct z xs = -charge 0 xs := by
  rw [by_parts 0 z xs,hz]
  simp

def weightAbs (x : Int) : Int := if 0 ≤ x then x else -x

theorem max_term (w d c : Int) (lo : -c ≤ d) (hi : d ≤ c) :
    w*d ≤ weightAbs w*c := by
  by_cases h : 0 ≤ w
  · simpa [weightAbs,h] using Int.mul_le_mul_of_nonneg_left hi h
  · have h' := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.lt_of_not_ge h)) lo
    simpa [weightAbs,h, Int.mul_neg,Int.neg_mul] using h'

def bound (p : Int) : Edges → Int
  | [] => 0
  | (w,c)::xs => weightAbs (p+w)*c + bound (p+w) xs

def feasible : Edges → Edges → Prop
  | [],[] => True
  | (w,d)::xs,(v,c)::ys => w=v ∧ -c≤d ∧ d≤c ∧ feasible xs ys
  | _,_ => False

def peak (p : Int) : Edges → Edges
  | [] => []
  | (w,c)::xs => (w,if 0 ≤ p+w then c else -c)::peak (p+w) xs

theorem charge_le (p : Int) (xs caps : Edges) (h : feasible xs caps) :
    charge p xs ≤ bound p caps := by
  induction xs generalizing p caps with
  | nil => cases caps <;> simp_all [charge,bound,feasible]
  | cons a xs ih =>
    obtain ⟨w,d⟩ := a
    cases caps with
    | nil => simp [feasible] at h
    | cons b caps =>
      obtain ⟨v,c⟩ := b
      obtain ⟨rfl,lo,hi,next⟩ := h
      exact Int.add_le_add (max_term (p+w) d c lo hi) (ih (p+w) caps next)

theorem peak_attains (p : Int) (caps : Edges) : charge p (peak p caps) = bound p caps := by
  induction caps generalizing p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨w,c⟩ := a
    by_cases h : 0 ≤ p+w <;> simp [peak,charge,bound,weightAbs,h,ih,Int.mul_neg,Int.neg_mul]

theorem peak_feasible (p : Int) (caps : Edges) (h : ∀ q, q ∈ caps → 0 ≤ q.2) :
    feasible (peak p caps) caps := by
  induction caps generalizing p with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨w,c⟩ := a
    have hc : 0 ≤ c := h (w,c) (by simp)
    have ht : ∀ q, q ∈ xs → 0 ≤ q.2 := fun q hq => h q (by simp [hq])
    have hnext := ih (p+w) ht
    by_cases hw : 0 ≤ p+w <;>
      simp [peak,feasible,hw,hnext,show -c ≤ c by omega]

def mirror (xs : Edges) : Edges := xs.map (fun (w,d) => (w,-d))

theorem charge_mirror (p : Int) (xs : Edges) : charge p (mirror xs) = -charge p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨w,d⟩ := q
    simp only [mirror,List.map_cons,charge,Int.mul_neg]
    change -((p+w)*d)+charge (p+w) (mirror xs) = _
    rw [ih (p+w)]
    omega

theorem feasible_mirror (xs caps : Edges) (h : feasible xs caps) :
    feasible (mirror xs) caps := by
  induction xs generalizing caps with
  | nil => cases caps <;> simp_all [mirror,feasible]
  | cons x xs ih =>
    obtain ⟨w,d⟩ := x
    cases caps with
    | nil => simp [feasible] at h
    | cons c cs =>
      obtain ⟨v,c⟩ := c
      obtain ⟨rfl,lo,hi,ht⟩ := h
      exact ⟨rfl, by omega, by omega, ih cs ht⟩

theorem charge_ge (p : Int) (xs caps : Edges) (h : feasible xs caps) :
    -bound p caps ≤ charge p xs := by
  have hi := charge_le p (mirror xs) caps (feasible_mirror xs caps h)
  rw [charge_mirror] at hi
  omega

#print axioms by_parts
#print axioms zero_total
#print axioms charge_le
#print axioms peak_attains
#print axioms peak_feasible
#print axioms charge_mirror
#print axioms feasible_mirror
#print axioms charge_ge
end TimestampMargin
