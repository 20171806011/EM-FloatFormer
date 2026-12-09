import Std

namespace CrossReceiver

theorem signedGain (e₀ e₁ f : Int) :
    (e₀ + f) * (e₀ + f) - (e₁ + f) * (e₁ + f) =
      e₀ * e₀ - e₁ * e₁ - 2 * ((e₁ - e₀) * f) := by
  rw [show (2 : Int) * ((e₁-e₀)*f) = (e₁-e₀)*f + (e₁-e₀)*f by
    rw [show (2 : Int) = 1+1 by decide, Int.add_mul]
    simp]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem splitRawMoment (d y f : Int) :
    d * (y + f) - d * y = d * f := by
  rw [Int.mul_add]
  omega

theorem uncertainWitness (d k m l z : Int)
    (hl : -z ≤ m - l) (hr : m - l ≤ z) :
    -2*z ≤ (d - 2*(k-m)) - (d - 2*(k-l)) ∧
      (d - 2*(k-m)) - (d - 2*(k-l)) ≤ 2*z := by omega

theorem blendScaled (n a e₀ e₁ f : Int) :
    n*n*((e₀+f)*(e₀+f)) -
      ((n-a)*e₀+a*e₁+n*f)*((n-a)*e₀+a*e₁+n*f) =
    a*(n*(e₀*e₀-e₁*e₁)+(n-a)*((e₁-e₀)*(e₁-e₀))-2*n*((e₁-e₀)*f)) := by
  rw [show (2 : Int)*n*((e₁-e₀)*f) = n*((e₁-e₀)*f) + n*((e₁-e₀)*f) by
    rw [show (2 : Int) = 1+1 by decide, Int.add_mul, Int.add_mul]
    simp]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

def sign (b : Bool) : Int := if b then 1 else -1

def obsA (x u : Bool) : Int := sign x + sign u

def obsB (y f : Bool) : Int := sign y + sign f

def twiceT (s : Int) (x y f u : Bool) : Int :=
  2 * sign x + s * (sign y - sign f) + sign u

theorem exchange (x y f u₀ u₁ : Bool) :
    (obsA x u₀, obsB y f, twiceT 1 x y f u₁) =
      (obsA x u₀, obsB f y, twiceT (-1) x f y u₁) := by
  cases y <;> cases f <;> rfl

theorem swapTwice (y f : Bool) :
    (Prod.swap (Prod.swap (y, f))) = (y, f) := rfl

def bit : List Bool := [false, true]

structure Input where
  x : Bool
  y : Bool
  f : Bool
  u₀ : Bool
  u₁ : Bool
  w : Bool

def worlds : List Input :=
  bit.flatMap fun x => bit.flatMap fun y => bit.flatMap fun f =>
    bit.flatMap fun u₀ => bit.flatMap fun u₁ =>
      bit.map fun w => ⟨x,y,f,u₀,u₁,w⟩

def tot (g : Input → Int) : Int := (worlds.map g).sum

def d₂ (s : Int) (z : Input) : Int :=
  twiceT s z.x z.y z.f z.u₁ - 2 * obsA z.x z.u₀

def e₂ (s : Int) (z : Input) : Int :=
  twiceT s z.x z.y z.f z.u₁ - 2 * sign z.x

def sq (n : Int) : Int := n * n

set_option maxRecDepth 10000 in
theorem finiteRawAndWitness :
    worlds.length = 64 ∧
    tot (fun z => d₂ 1 z * obsB z.y z.f) = 0 ∧
    tot (fun z => d₂ (-1) z * obsB z.y z.f) = 0 ∧
    tot (fun z => d₂ 1 z * sign z.y) = 64 ∧
    tot (fun z => d₂ (-1) z * sign z.y) = -64 ∧
    tot (fun z => d₂ 1 z * (sign z.y + sign z.w)) = 64 ∧
    tot (fun z => d₂ (-1) z * (sign z.y + sign z.w)) = -64 := by decide

set_option maxRecDepth 10000 in
theorem finiteRisks :
    tot (fun z => sq (2 * sign z.u₀)) = 256 ∧
    tot (fun z => sq (e₂ 1 z)) = 192 ∧
    tot (fun z => sq (e₂ (-1) z)) = 192 ∧
    tot (fun z => sq (d₂ 1 z)) = 448 ∧
    tot (fun z => sq (d₂ (-1) z)) = 448 ∧
    tot (fun z => sq (2 * (sign z.u₀ + sign z.f))) = 512 ∧
    tot (fun z => sq (2 * (sign z.u₀ - sign z.f))) = 512 ∧
    tot (fun z => sq (e₂ 1 z + 2 * sign z.f)) = 192 ∧
    tot (fun z => sq (e₂ 1 z - 2 * sign z.f)) = 704 ∧
    tot (fun z => sq (e₂ (-1) z + 2 * sign z.f)) = 704 ∧
    tot (fun z => sq (e₂ (-1) z - 2 * sign z.f)) = 192 := by decide

theorem rationalWorstGuard (a n : Int) (ha : 0 < a) :
    0 ≤ a*(4*n-7*a) ↔ 7*a ≤ 4*n := by
  constructor
  · intro h
    by_cases hc : 7*a ≤ 4*n
    · exact hc
    · have hn : a*(4*n-7*a) < 0 := Int.mul_neg_of_pos_of_neg ha (by omega)
      omega
  · intro h
    exact Int.mul_nonneg (by omega) (by omega)

#print axioms signedGain
#print axioms splitRawMoment
#print axioms uncertainWitness
#print axioms blendScaled
#print axioms exchange
#print axioms swapTwice
#print axioms finiteRawAndWitness
#print axioms finiteRisks
#print axioms rationalWorstGuard

end CrossReceiver
