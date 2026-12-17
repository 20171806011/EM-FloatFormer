import Std
/-!
Exact combinatorial identities for the paired voltage calibration companion.
No axioms for logarithms or probability: L,M,N,C are integer weights with
a common scale. J scores and caps below are multiplied by 2457 = 9*39*7.
See README.md for what is and is not proved in Lean.
-/
namespace Cal

def Bit (e : Int) : Prop := e = 0 ∨ e = 1
def flip (a h : Int) := a+h-2*a*h
def agree (t e h : Int) := 1-t*e-(1-2*t*e)*h

theorem xor_average (d p a : Int) :
    (d-p)*flip a 0 + p*flip a 1 = p+(d-2*p)*a := by
  unfold flip
  grind

theorem first_residual (t a : Int) :
    7*(161*(9*flip a 0-2)*t) + 2*(161*(9*flip a 1-2)*t) = 9*(805*t*a) := by
  unfold flip
  grind

theorem second_residual (t e u : Int) :
    7*(279-46*t) - 63*(31*agree t e (flip u 0) + 8*agree t e (flip u 1))
      = 161*(9*e-2)*t + 1449*(1-2*t*e)*u := by
  unfold agree flip
  grind

def third (N f w : Int) := 1053*N*(f-w)
def moved (e u v : Int) := (1-e)*u+e*v

def jDyn (L M N C t aF aW uF uW f w e : Int) :=
  1365*L*(aF-aW) + 1449*M*(uF-uW) + third N f w
    + C*(805*t*aW+1449*(1-2*t*e)*uW)

def uStat (M N a u v f w : Int) :=
  805*M*((1-2*a)*(v-u)) + third N f w

def jStat (M N C t a u v f w : Int) :=
  uStat M N a u v f w
   + 161*C*(5*t*a+(9-(2+5*a))*u+(2+5*a)*(1-2*t)*v)

def capStat (M N C t : Int) := 805*M+1053*N+(322+805*t)*C
def capDyn (L M N : Int) := 1365*L+1449*M+1053*N

-- Average over the FIRST tape only; the actual third summand is
-- subtracted out in both branches and is never counterfactually imputed.
theorem collapse (L M N C t a u v : Int) :
    (9-(2+5*a))*jDyn L M N C t a a v u 0 0 0
      +(2+5*a)*jDyn L M N C t a a u v 0 0 1 =
        9*jStat M N C t a u v 0 0 := by
  unfold jDyn jStat uStat third
  grind

theorem first_cap {L C t f w : Int} (hc : 0 ≤ C) (hl : 805*C ≤ 1365*L)
    (ht : Bit t) (hf : Bit f) (hw : Bit w) :
    1365*L*(f-w)+805*C*t*w ≤ 1365*L := by
  rcases ht with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp <;> omega

theorem second_cap {M C t e f w : Int} (hc : 0 ≤ C) (hm : C ≤ M)
    (ht : Bit t) (he : Bit e) (hf : Bit f) (hw : Bit w) :
    1449*M*(f-w)+1449*C*(1-2*t*e)*w ≤ 1449*M := by
  rcases ht with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    rcases hw with rfl | rfl <;> simp <;> omega

theorem third_cap {N f w : Int} (hn : 0 ≤ N) (hf : Bit f) (hw : Bit w) :
    third N f w ≤ 1053*N := by
  unfold third
  rcases hf with rfl | rfl <;> rcases hw with rfl | rfl <;> simp <;> omega

theorem dyn_cap {L M N C t aF aW uF uW f w e : Int}
    (hc : 0 ≤ C) (hl : 805*C ≤ 1365*L) (hm : C ≤ M) (hn : 0 ≤ N)
    (ht : Bit t) (he : Bit e) (haf : Bit aF) (haw : Bit aW)
    (huf : Bit uF) (huw : Bit uW) (hf : Bit f) (hw : Bit w) :
    jDyn L M N C t aF aW uF uW f w e ≤ capDyn L M N := by
  have h₁ := first_cap hc hl ht haf haw
  have h₂ := second_cap hc hm ht he huf huw
  have h₃ := third_cap hn hf hw
  unfold jDyn capDyn
  grind

theorem stat_cap {M N C t a u v f w : Int}
    (hc : 0 ≤ C) (hm : 7*C ≤ 5*M) (hn : 0 ≤ N)
    (ht : Bit t) (ha : Bit a) (hu : Bit u) (hv : Bit v) (hf : Bit f) (hw : Bit w) :
    jStat M N C t a u v f w ≤ capStat M N C t := by
  have h₃ := third_cap hn hf hw
  unfold jStat uStat capStat
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp <;> omega

theorem u_cap {M N a u v f w : Int}
    (hm : 0 ≤ M) (hn : 0 ≤ N) (ha : Bit a) (hu : Bit u)
    (hv : Bit v) (hf : Bit f) (hw : Bit w) :
    uStat M N a u v f w ≤ 805*M+1053*N := by
  have h₃ := third_cap hn hf hw
  unfold uStat
  rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;>
    rcases hv with rfl | rfl <;> simp <;> omega

theorem sharp_outer (M N C : Int) :
    jStat M N C 1 1 1 0 1 0 = capStat M N C 1 := by
  unfold jStat uStat third capStat
  grind

theorem sharp_inner (M N C : Int) :
    jStat M N C 0 0 0 1 1 0 = capStat M N C 0 := by
  unfold jStat uStat third capStat
  grind

theorem sharp_dyn (L M N C t e : Int) :
    jDyn L M N C t 1 0 1 0 1 0 e = capDyn L M N := by
  unfold jDyn third capDyn
  grind

theorem clean_stat (M N C t : Int) : jStat M N C t 0 0 0 0 0 = 0 := by
  simp [jStat,uStat,third]

theorem sign_majorant {cap j : Int} (h : j ≤ cap) :
    j ≤ cap * (if j > 0 then 1 else 0) := by
  split <;> simp <;> omega

def capMatched (M N C : Int) := 1449*M+1053*N+805*C

theorem matched_cap {L M N C t a uF uW f w e : Int}
    (hc : 0 ≤ C) (hm : C ≤ M) (hn : 0 ≤ N)
    (ht : Bit t) (he : Bit e) (ha : Bit a)
    (huf : Bit uF) (huw : Bit uW) (hf : Bit f) (hw : Bit w) :
    jDyn L M N C t a a uF uW f w e ≤ capMatched M N C := by
  have h₂ := second_cap hc hm ht he huf huw
  have h₃ := third_cap hn hf hw
  have h₁ : 805*C*t*a ≤ 805*C := by
    rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;> simp <;> omega
  unfold jDyn capMatched
  grind

theorem sharp_matched (L M N C e : Int) :
    jDyn L M N C 1 1 1 1 0 1 0 e = capMatched M N C := by
  unfold jDyn third capMatched
  grind

theorem bias_identity (L M N C t a u v f w : Int) {e : Int} (he : Bit e) :
    9*(jDyn L M N C t a a (moved e v u) (moved e u v) f w e - jStat M N C t a u v f w)
      = (9*e-(2+5*a))*1449*(-2*M*(v-u)+C*((1-2*t)*v-u)) := by
  unfold jDyn jStat uStat moved
  rcases he with rfl | rfl <;> grind

theorem clean_dyn (L M N C t e : Int) : jDyn L M N C t 0 0 0 0 0 0 e = 0 := by
  simp [jDyn, third]

theorem static_u_only_obstruction (M N C : Int) :
    uStat M N 1 0 0 0 0 = 0 ∧ jStat M N C 1 1 0 0 0 0 = 805*C := by
  unfold uStat jStat uStat third
  grind

end Cal

namespace Tail

-- Integer numerators only. d is a common denominator and w is a list of
-- Bernoulli probability numerators. mass is scaled by d^w.length.
def mass (d : Int) : List Int → Nat → Int
  | [], 0 => 1
  | [], _+1 => 0
  | p::w, 0 => (d-p)*mass d w 0
  | p::w, k+1 => (d-p)*mass d w (k+1)+p*mass d w k

def cdf (d : Int) (w : List Int) : Nat → Int
  | 0 => mass d w 0
  | k+1 => cdf d w k + mass d w (k+1)

def valid (s : Int) (w : List Int) := ∀ i ∈ w, 0 ≤ i ∧ i ≤ s

theorem mass_nn {d s : Int} {w : List Int} (hd : s ≤ d) (hw : valid s w) (k : Nat) :
    0 ≤ mass d w k := by
  induction w generalizing k with
  | nil => cases k <;> simp [mass]
  | cons p w ih =>
    have h := hw p (by simp)
    have tail : valid s w := fun i hi => hw i (by simp [hi])
    have hp : 0 ≤ d-p := by omega
    cases k with
    | zero => exact Int.mul_nonneg hp (ih tail 0)
    | succ k => exact Int.add_nonneg (Int.mul_nonneg hp (ih tail (k+1))) (Int.mul_nonneg h.1 (ih tail k))

theorem adjacent {d s : Int} {w : List Int} (hd : s ≤ d) (hw : valid s w) (k : Nat) :
    (w.sum - (k:Int)*s)*mass d w k ≤ ((k:Int)+1)*d*mass d w (k+1) := by
  induction w generalizing k with
  | nil => cases k <;> simp [mass]
  | cons p w ih =>
    have h := hw p (by simp)
    have tail : valid s w := fun i hi => hw i (by simp [hi])
    have hp : 0 ≤ d-p := by omega
    have hp2 : 0 ≤ p*p := Int.mul_nonneg h.1 h.1
    have hps : 0 ≤ p*(s-p) := Int.mul_nonneg h.1 (by omega)
    have z := Int.mul_le_mul_of_nonneg_left (ih tail k) hp
    have z2 := Int.mul_nonneg hp2 (mass_nn hd tail k)
    cases k with
    | zero =>
      simp only [List.sum_cons, mass, Int.ofNat_zero] at z z2 ⊢
      grind
    | succ k =>
      have z3 := Int.mul_le_mul_of_nonneg_left (ih tail k) h.1
      have z4 := Int.mul_nonneg hps (mass_nn hd tail k)
      simp only [List.sum_cons, mass] at z z2 z3 z4 ⊢
      grind

theorem cdf_cons (d p : Int) (w : List Int) (k : Nat) :
    cdf d (p::w) k = d*cdf d w k-p*mass d w k := by
  induction k with
  | zero => simp only [cdf,mass]; grind
  | succ k ih => simp only [cdf,ih,mass]; grind

theorem mass_perm {u w : List Int} (h : u.Perm w) (d : Int) (k : Nat) :
    mass d u k = mass d w k := by
  induction h generalizing k with
  | nil => rfl
  | cons _ _ ih => cases k <;> simp only [mass,ih]
  | swap _ _ _ => cases k with
    | zero => simp only [mass]; grind
    | succ k => cases k <;> simp only [mass] <;> grind
  | trans _ _ ih it => exact (ih k).trans (it k)

theorem cdf_perm {u w : List Int} (h : u.Perm w) (d : Int) (k : Nat) :
    cdf d u k = cdf d w k := by
  induction k with
  | zero => exact mass_perm h d 0
  | succ k ih => simp only [cdf, ih, mass_perm h]

theorem level {p q m d : Int} {w : List Int} {k : Nat}
    (hd : 0 < d) (hs : 2*m ≤ d) (hw : valid (2*m) w) (hpq : p+q=2*m)
    (hk : (k:Int)*d ≤ w.sum - ((k:Int)-1)*(2*m)) :
    cdf d (p::q::w) k ≤ cdf d (m::m::w) k := by
  have hh : q = 2*m-p := by omega
  subst q
  cases k with
  | zero =>
    have z := Int.mul_nonneg (Int.sq_nonneg (p-m)) (mass_nn hs hw 0)
    simp only [cdf_cons,mass]
    grind
  | succ k =>
    have h := adjacent hs hw k
    have h₀ : ((k:Int)+1)*d ≤ w.sum-(k:Int)*(2*m) := by grind
    have h₁ := Int.mul_le_mul_of_nonneg_right h₀ (mass_nn hs hw k)
    have h₂ := Int.le_of_mul_le_mul_left (Int.le_trans h₁ h) (Int.mul_pos (by omega) hd)
    have z := Int.mul_le_mul_of_nonneg_left h₂ (Int.sq_nonneg (p-m))
    simp only [cdf_cons,mass]
    grind

def pairs (p q : Int) : Nat → List Int
  | 0 => []
  | n+1 => p :: q :: pairs p q n

theorem sum_pairs (p q : Int) (n : Nat) :
    (pairs p q n).sum = (n:Int)*(p+q) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => simp only [pairs,List.sum_cons,ih]; grind

theorem valid_pairs {p q m : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=2*m)
    (n : Nat) {w : List Int} (h : valid (2*m) w) :
    valid (2*m) (pairs p q n ++ w) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i hi
    simp only [pairs,List.cons_append,List.mem_cons] at hi
    rcases hi with h'|h'|h'
    · omega
    · omega
    · exact ih i h'

theorem move_pair (m : Int) (w a : List Int) :
    (m::m::(a++w)).Perm (a++(m::m::w)) := by
  have h : ([m,m]++a).Perm (a++[m,m]) := List.perm_append_comm
  simpa using List.Perm.append_right w h

theorem balance {p q m d : Int} {w : List Int} {k n : Nat}
    (hd : 0 < d) (hs : 2*m ≤ d) (hw : valid (2*m) w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=2*m)
    (hk : (k:Int)*d ≤ w.sum + ((n:Int)-(k:Int))*(2*m)) :
    cdf d (pairs p q n ++ w) k ≤ cdf d (pairs m m n ++ w) k := by
  induction n generalizing w with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have v := valid_pairs hp hq hpq n hw
    have z : (k:Int)*d ≤ (pairs p q n ++ w).sum - ((k:Int)-1)*(2*m) := by
      rw [List.sum_append, sum_pairs, hpq]
      grind
    have z₁ := level hd hs v hpq z
    have v' : valid (2*m) (m::m::w) := by
      intro i hi
      simp at hi
      rcases hi with h'|h'
      · omega
      · exact hw i h'
    have z' : (k:Int)*d ≤ (m::m::w).sum + ((n:Int)-(k:Int))*(2*m) := by
      simp only [List.sum_cons]
      grind
    simp only [pairs,List.cons_append]
    apply Int.le_trans z₁
    rw [cdf_perm (move_pair m w (pairs p q n)),cdf_perm (move_pair m w (pairs m m n))]
    exact ih v' z'

theorem equal_bins {p q m d : Int} {k n : Nat}
    (hd : 0 < d) (hs : 2*m ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=2*m)
    (hk : (k:Int)*d ≤ ((n:Int)-(k:Int))*(2*m)) :
    cdf d (pairs p q n) k ≤ cdf d (pairs m m n) k := by
  have v : valid (2*m) [] := by simp [valid]
  simpa using balance hd hs v hp hq hpq (k:=k) (n:=n) (by simpa using hk)

-- Monotonicity with independent, heterogeneous coordinates.
theorem cdf_mono_one {d p p' : Int} {w : List Int}
    (hw : valid d w) (hp : p' ≤ p) (k : Nat) :
    cdf d (p::w) k ≤ cdf d (p'::w) k := by
  rw [cdf_cons,cdf_cons]
  have h := Int.mul_le_mul_of_nonneg_right hp (mass_nn (Int.le_refl _) hw k)
  omega

theorem reduce_bins {d p q p' q' : Int} {n : Nat} {w : List Int}
    (hp : 0 ≤ p') (hq : 0 ≤ q') (h₁ : p' ≤ p) (h₂ : q' ≤ q)
    (h₃ : p ≤ d) (h₄ : q ≤ d) (hw : valid d w) (k : Nat) :
    cdf d (pairs p q n ++ w) k ≤ cdf d (pairs p' q' n ++ w) k := by
  induction n generalizing w with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have v : valid d (pairs p q n ++ w) := by
      have vp : ∀ i ∈ pairs p q n, i=p ∨ i=q := by
        clear ih
        induction n with
        | zero => simp [pairs]
        | succ n hn =>
          intro i hi
          simp only [pairs,List.mem_cons] at hi
          rcases hi with h|h|h
          · exact Or.inl h
          · exact Or.inr h
          · exact hn _ h
      intro i hi
      rcases List.mem_append.mp hi with h|h
      · specialize vp i h
        omega
      · exact hw i h
    have add : ∀ {i : Int} {u : List Int}, 0 ≤ i → i ≤ d → valid d u → valid d (i::u) := by
      intro i u hi hj vu z hz
      rcases List.mem_cons.mp hz with h|h
      · omega
      · exact vu z h
    have h₅ := cdf_mono_one (add (i:=q) (by omega) h₄ v) h₁ k
    have h₆ := cdf_mono_one (add (i:=p') hp (by omega) v) h₂ k
    have v' : valid d (p'::q'::w) := add hp (by omega) (add hq (by omega) hw)
    simp only [pairs,List.cons_append]
    refine Int.le_trans h₅ ?_
    rw [cdf_perm (List.Perm.swap q p' (pairs p q n ++ w))]
    apply Int.le_trans h₆
    rw [cdf_perm (List.Perm.swap p' q' (pairs p q n ++ w))]
    have mv (x y : Int) : (p'::q'::(pairs x y n ++ w)).Perm (pairs x y n ++ (p'::q'::w)) := by
      have h : ([p',q'] ++ pairs x y n).Perm (pairs x y n ++ [p',q']) := List.perm_append_comm
      simpa using List.Perm.append_right w h
    rw [cdf_perm (mv p q),cdf_perm (mv p' q')]
    exact ih v'

theorem worst_tail {p q m d : Int} {k n : Nat}
    (hd : 0 < d) (hm : 0 ≤ m) (hs : 2*m ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ d) (hq' : q ≤ d) (hpq : 2*m ≤ p+q)
    (hk : (k:Int)*d ≤ ((n:Int)-(k:Int))*(2*m)) :
    cdf d (pairs p q n) k ≤ cdf d (pairs m m n) k := by
  let a := min p (2*m)
  let b := 2*m-a
  have h₁ : 0 ≤ a := by unfold a; omega
  have h₂ : 0 ≤ b := by unfold b a; omega
  have h₃ : a ≤ p := by unfold a; omega
  have h₄ : b ≤ q := by unfold b a; omega
  have h₅ := reduce_bins (n:=n) h₁ h₂ h₃ h₄ hp' hq' (w:=[]) (by simp [valid]) k
  simp only [List.append_nil] at h₅
  exact Int.le_trans h₅ (equal_bins hd hs h₁ h₂ (by unfold b; omega) hk)

end Tail
