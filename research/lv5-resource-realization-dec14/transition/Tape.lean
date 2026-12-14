import Walsh

namespace Transition
set_option maxHeartbeats 3000000

def wordList : (n : Nat) → List (Word n)
  | 0 => [()]
  | n+1 => (wordList n).map (fun a => (false,a)) ++ (wordList n).map (fun a => (true,a))

theorem wordList_sum (n : Nat) (f : Word n → Int) :
    ((wordList n).map f).sum = sumWord n f := by
  induction n with
  | zero => change (f ()::[]).sum=f (); simp
  | succ n ih =>
    let g : Bool × Word n → Int := f
    change ((List.map (fun a => (false,a)) (wordList n) ++
             List.map (fun a => (true,a)) (wordList n)).map g).sum =
      sumWord n (fun x => g (false,x)) + sumWord n (fun x => g (true,x))
    simp only [List.map_append,List.sum_append,List.map_map]
    change ((wordList n).map (fun x => g (false,x))).sum +
      ((wordList n).map (fun x => g (true,x))).sum = _
    rw [ih,ih]

theorem wordList_length (n : Nat) : (wordList n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((wordList n).map (fun a => (false,a)) ++ (wordList n).map
            (fun a => (true,a))).length=2^(n+1)
    rw [List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

theorem wordCauchy (n : Nat) (u v : Word n → Int) :
    (sumWord n (fun i => u i * v i))^2 ≤
    sumWord n (fun i => u i^2) * sumWord n (fun i => v i^2) := by
  have h := cauchy_list ((wordList n).map fun i => (u i,v i))
  simp only [List.map_map,wordList_sum] at h
  exact h

/-- A signed rectangle, allowing the output sign to vary by a local input.
    Indicator choices specialize to the communication inequality. -/
theorem l2_certificate (n : Nat) (u v : Word n → Int) :
    (sumWord n (fun i => u i * walsh n v i))^2 ≤
    (2:Int)^n * sumWord n (fun i => u i^2) * sumWord n (fun i => v i^2) := by
  have h := wordCauchy n u (walsh n v)
  rw [parseval] at h
  have he := Int.mul_left_comm (sumWord n fun i => u i^2) ((2:Int)^n)
             (sumWord n fun i => v i^2)
  rw [he,← Int.mul_assoc] at h
  exact h

inductive Protocol (A B M : Type) where
  | stop : (B → Bool) → Protocol A B M
  | alice : (A → M) → (M → Protocol A B M) → Protocol A B M
  | bob : (B → M) → (M → Protocol A B M) → Protocol A B M

def trace : Protocol A B M → A → B → List M
  | .stop _, _, _ => []
  | .alice f g, a, b => f a :: trace (g (f a)) a b
  | .bob f g, a, b => f b :: trace (g (f b)) a b

def leftOK : Protocol A B M → List M → A → Prop
  | .stop _, [], _ => True
  | .alice f g, m::ts, a => f a=m ∧ leftOK (g m) ts a
  | .bob _ g, m::ts, a => leftOK (g m) ts a
  | _, _, _ => False

def rightOK : Protocol A B M → List M → B → Prop
  | .stop _, [], _ => True
  | .alice _ g, m::ts, b => rightOK (g m) ts b
  | .bob f g, m::ts, b => f b=m ∧ rightOK (g m) ts b
  | _, _, _ => False

theorem trace_rectangle (p : Protocol A B M) (ts : List M) (a : A) (b : B) :
    trace p a b = ts ↔ leftOK p ts a ∧ rightOK p ts b := by
  induction p generalizing ts with
  | stop f => cases ts <;> simp [trace,leftOK,rightOK]
  | alice f g ih =>
    cases ts with
    | nil => simp [trace,leftOK]
    | cons z zs =>
      simp only [trace,List.cons.injEq,leftOK,rightOK]
      constructor
      · rintro ⟨rfl,e⟩
        obtain ⟨h1,h2⟩ := (ih _ _).mp e
        exact ⟨⟨rfl,h1⟩,h2⟩
      · rintro ⟨⟨rfl,h1⟩,h2⟩
        exact ⟨rfl,(ih _ _).mpr ⟨h1,h2⟩⟩
  | bob f g ih =>
    cases ts with
    | nil => simp [trace,rightOK]
    | cons z zs =>
      simp only [trace,List.cons.injEq,leftOK,rightOK]
      constructor
      · rintro ⟨rfl,e⟩
        obtain ⟨h1,h2⟩ := (ih _ _).mp e
        exact ⟨h1,⟨rfl,h2⟩⟩
      · rintro ⟨h1,⟨rfl,h2⟩⟩
        exact ⟨rfl,(ih _ _).mpr ⟨h1,h2⟩⟩

def answer : Protocol A B M → A → B → Bool
  | .stop f, _, b => f b
  | .alice f g, a, b => answer (g (f a)) a b
  | .bob f g, a, b => answer (g (f b)) a b

def localAnswer : Protocol A B M → List M → B → Option Bool
  | .stop f, [], b => some (f b)
  | .alice _ g, m::ts, b | .bob _ g, m::ts, b => localAnswer (g m) ts b
  | _, _, _ => none

theorem local_output (p : Protocol A B M) (a : A) (b : B) :
    localAnswer p (trace p a b) b = some (answer p a b) := by
  induction p with
  | stop => rfl
  | alice f g ih => exact ih _
  | bob f g ih => exact ih _

theorem odd_transfers (p : Nat) :
    2*(p+1)-1 = 2*p+1 := by omega

theorem increase_profile (a m : Nat) : (m+2)*a + 1 = m*a + (2*a+1) := by grind

end Transition
