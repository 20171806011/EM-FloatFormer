import WordCertificate
/-! Exact finite Fourier cancellation in one parity block over integer
    numerators, including arbitrary omitted coordinates and noisy reads. -/
namespace WorldMemory
set_option maxHeartbeats 3000000

abbrev Pair := Int × Int

def baseMass : List Pair → Int
  | [] => 1
  | w::ws => (w.1+w.2)*baseMass ws

def parityMass : List Pair → Int
  | [] => 1
  | w::ws => (w.1-w.2)*parityMass ws

def blockMass (a b : Int) : List Pair → Int
  | [] => a+b
  | w::ws => w.1*blockMass a b ws + w.2*blockMass a (-b) ws

theorem parity_factor (a b : Int) (ws : List Pair) :
    blockMass a b ws = a*baseMass ws + b*parityMass ws := by
  induction ws generalizing b with
  | nil => simp [blockMass,baseMass,parityMass]
  | cons w ws ih =>
    simp only [blockMass, baseMass, parityMass,ih]
    simp only [Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg]
    ac_rfl

theorem missed_coordinate_zero (ws : List Pair) (h : ∃ w ∈ ws, w.1=w.2) :
    parityMass ws=0 := by
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    obtain ⟨x,hx,he⟩ := h
    rcases List.mem_cons.mp hx with h | h
    · subst x
      simp [parityMass,he]
    · simp [parityMass,ih ⟨x,h,he⟩]

theorem proper_subset_no_tilt (a b : Int) (ws : List Pair)
    (h : ∃ w ∈ ws, w.1=w.2) :
    blockMass a b ws=blockMass a 0 ws := by
  rw [parity_factor,parity_factor,missed_coordinate_zero ws h]
  simp

def sign (x : Bool) : Int := if x then -1 else 1

def productSign : List Bool → Int
  | [] => 1
  | x::xs => sign x*productSign xs

def noisyPairs (u v : Int) : List Bool → List Pair
  | [] => []
  | x::xs => (if x then (v,u) else (u,v))::noisyPairs u v xs

theorem noisy_base (u v : Int) (xs : List Bool) :
    baseMass (noisyPairs u v xs)=(u+v)^xs.length := by
  induction xs with
  | nil => simp [baseMass,noisyPairs]
  | cons x xs ih =>
    cases x <;> simp [baseMass,noisyPairs,ih,Int.pow_succ,Int.add_comm,Int.mul_comm]

theorem noisy_parity (u v : Int) (xs : List Bool) :
    parityMass (noisyPairs u v xs)=productSign xs*(u-v)^xs.length := by
  induction xs with
  | nil => simp [parityMass,noisyPairs,productSign]
  | cons x xs ih =>
    cases x
    · simp only [noisyPairs, Bool.false_eq_true, ↓reduceIte, parityMass, ih,
       productSign,sign,Int.one_mul,List.length_cons,Int.pow_succ]
      ac_rfl
    · simp only [noisyPairs, ↓reduceIte, parityMass, ih, productSign, sign,
       List.length_cons,Int.pow_succ]
      rw [show v-u=-(u-v) by omega]
      simp only [Int.neg_mul,Int.one_mul]
      congr 1
      ac_rfl

theorem noisy_block_likelihood (u v a b : Int) (xs : List Bool) :
    blockMass a b (noisyPairs u v xs)
        = a*(u+v)^xs.length + b*(productSign xs*(u-v)^xs.length) := by
  rw [parity_factor,noisy_base,noisy_parity]

theorem productSign_append (xs ys : List Bool) :
    productSign (xs++ys)=productSign xs*productSign ys := by
  induction xs with
  | nil => simp [productSign]
  | cons x xs ih => simp [productSign,ih,Int.mul_assoc]

end WorldMemory
