import Decision

/-! Four traces with two independently variable coordinates of the input
word. Arbitrary scalar amplitude in (0,1]. The inactive positions are zero.
The geometric hypotheses will be proved for the actual rotation separately. -/
noncomputable section
namespace PhaseCost.Lag
open PhaseCost.Rotation

variable {T d p W : ℕ} {a : Input} {M : Type}

def bit (a : Input) (b : Bool) : Input := if b then a else zero

def word (d : ℕ) (a : Input) (b c : Bool) (i : ℕ) : Input :=
  if i = 0 then bit a b else if i = d then bit a c else zero

def restriction (T d : ℕ) (a : Input) (x : ℕ → Input) (s : Policy) :=
  ∀ b c, word d a b c = x → experiment T x s

def pulse (T t : ℕ) (a : Input) : ℂ := frame T t * a.val / T

def included (v : ℂ) (b : Bool) := if b then v else 0

def A (T : ℕ) (a : Input) := pulse T 1 a
def B (T d : ℕ) (a : Input) := pulse T (d+1) a

structure Geometric (T d : ℕ) (a : Input) : Prop where
  positive : 0 < a.val
  later : 0 < d
  horizon : d < T
  first : ∃ j, 2*(noise T)^3 < |proj j (A T a)|
  second : ∀ j, |proj j (B T d a)| ≤ 2*(noise T)^3

theorem before_second (b c : Bool) (a : Input) (n : ℕ) (hn : n+1 ≤ d) :
    plant (word d a b c) (n+1) = R^n * (bit a b).val := by
  induction n with
  | zero => simp [plant,word]
  | succ n ih =>
    rw [plant,ih (by omega),pow_succ']
    have eq : word d a b c (n+1) = zero := by simp [word,show n+1 ≠ d by omega]
    rw [eq,mul_assoc]; simp [zero]

theorem after_second (hd : 0 < d) (b c : Bool) (a : Input) (n : ℕ) :
    plant (word d a b c) (d+1+n) =
      R^(d+n) * (bit a b).val + R^n * (bit a c).val := by
  induction n with
  | zero =>
    have first := before_second (d:=d) b c a (d-1) (by omega)
    rw [Nat.sub_add_cancel hd] at first
    rw [Nat.add_zero,plant,first,Nat.add_zero,pow_zero,one_mul]
    have eq : word d a b c d = bit a c := by simp [word,hd.ne']
    rw [eq,← mul_assoc,← pow_succ',Nat.sub_add_cancel hd]
  | succ n ih =>
    rw [← Nat.add_assoc,plant,ih,← Nat.add_assoc,pow_succ' R (d+n),pow_succ' R n]
    have eq : word d a b c (d+1+n) = zero := by
      simp [word,show d+1+n ≠ d by omega]
    rw [eq,mul_add]
    simp [zero,mul_assoc]

theorem target (hd : 0 < d) (ht : d < T) (b c : Bool) (a : Input) :
    plant (word d a b c) T / T = included (A T a) b + included (B T d a) c := by
  have act := after_second hd b c a (T-(d+1))
  rw [show d+1+(T-(d+1)) = T by omega,show d+(T-(d+1)) = T-1 by omega] at act
  rw [act,add_div]
  cases b <;> cases c <;> simp [bit,included,A,B,pulse,frame,zero]

theorem pulse_small (t : ℕ) (ht : 0 < T) (a : Input) : ‖pulse T t a‖ ≤ noise T := by
  rw [pulse,norm_div,norm_mul,unit_frame,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg a.property.1,Complex.norm_natCast,noise]
  have one : (1:ℝ) ≤ T := by exact_mod_cast ht
  have less : Real.sqrt T ≤ T :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  exact div_le_div₀ zero_le_one a.property.2 (by positivity) less

theorem proj_add (j : Bool) (x y : ℂ) : proj j (x+y) = proj j x + proj j y := by
  cases j <;> rfl

theorem proj_included (j : Bool) (x : ℂ) (b : Bool) :
    proj j (included x b) = if b then proj j x else 0 := by
  cases b <;> cases j <;> simp [proj,included]

def response (T d : ℕ) (a : Input) (b : Bool) : Policy :=
  ⟨id,fun j _ => proj j (included (A T a) b) + proj j (B T d a)/2⟩

theorem response_ok (g : Geometric T d a) (b c : Bool) :
    experiment T (word d a b c) (response T d a b) := by
  intro j _ _
  rw [target g.later g.horizon,proj_add,proj_included j (B T d a)]
  have h := g.second j
  rw [abs_le] at h ⊢
  dsimp only [response]
  cases c <;> simp <;> constructor <;> linarith

def latch (T d : ℕ) (a : Input) : Machine Input Policy (Option Bool) where
  start := none
  write _ s u := some (s.getD (decide (0 < u.val)))
  out s := response T d a (s.getD false)

theorem latch_run (g : Geometric T d a) (p : ℕ) (b c : Bool) (n : ℕ) :
    run (latch T d a) p (word d a b c) (n+1) = some b := by
  induction n with
  | zero => cases b <;> simp [latch,run,word,bit,zero]; exact g.positive
  | succ i ih => rw [run,ih]; rfl

theorem always_three (g : Geometric T d a) (p : ℕ) :
    Fits (restriction T d a) T p 3 := by
  refine ⟨Option Bool,inferInstance,by simp,latch T d a,?_⟩
  rintro _ b c rfl
  have pos : 0 < T := g.later.trans g.horizon
  have sim := latch_run g p b c (T-1)
  rw [Nat.sub_add_cancel pos] at sim
  rw [sim]; exact response_ok g b c

def gate (T d : ℕ) (a : Input) (p : ℕ) : Machine Input Policy Bool where
  start := false
  write r s u := if r = 1%p ∧ 0 < u.val then true else s
  out := response T d a

theorem equal_tags (p d : ℕ) : (d+1)%p = 1%p ↔ p ∣ d := by
  change d+1 ≡ 1 [MOD p] ↔ p ∣ d
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    exact h
  · exact fun h => h.add_right 1

theorem gate_run (g : Geometric T d a) (distinct : ¬ p ∣ d) (b c : Bool) (n : ℕ) :
    run (gate T d a p) p (word d a b c) (n+1) = b := by
  induction n with
  | zero => cases b <;> simp [gate,run,word,bit,zero]; exact g.positive
  | succ i ih =>
    rw [run,ih]
    by_cases eq : i+1 = d
    · have miss := mt (equal_tags p d).mp distinct
      simp [gate,eq,miss]
    · simp [gate,word,eq,zero]

theorem two_when_distinct (g : Geometric T d a) (distinct : ¬ p ∣ d) :
    Fits (restriction T d a) T p 2 := by
  refine ⟨Bool,inferInstance,Fintype.card_bool.le,gate T d a p,?_⟩
  rintro _ b c rfl
  have pos : 0 < T := g.later.trans g.horizon
  have sim := gate_run g distinct b c (T-1)
  rw [Nat.sub_add_cancel pos] at sim
  rw [sim]; exact response_ok g b c

section Lower
variable (m : Machine Input Policy M)

def state (p d : ℕ) (a : Input) (n : ℕ) (b c : Bool) :=
  run m p (word d a b c) n

def works (T d p : ℕ) (a : Input) :=
  ∀ x, restriction T d a x (m.out (run m p x T))

theorem shared_tail (i k : ℕ) (hi : d < i) {b c b' c' : Bool}
    (eq : state m p d a i b c = state m p d a i b' c') :
    state m p d a (i+k) b c = state m p d a (i+k) b' c' := by
  unfold state at *
  induction k with
  | zero => exact eq
  | succ k ih =>
    have next (x y : Bool) : word d a x y (i+k) = zero := by
      simp only [word,ite_eq_right (show i+k ≠ 0 by omega),ite_eq_right (show i+k ≠ d by omega)]
    rw [← Nat.add_assoc,run,run,ih,next,next]

theorem coordinates_close (g : Geometric T d a) (ok : works m T d p a)
    {i : ℕ} (hi : d < i) (ht : i ≤ T) {b c b' c' : Bool}
    (eq : state m p d a i b c = state m p d a i b' c') (j : Bool) :
    |proj j (included (A T a) b + included (B T d a) c -
      (included (A T a) b' + included (B T d a) c'))| ≤ 2*(noise T)^3 := by
  have E := shared_tail m i (T-i) hi eq
  rw [Nat.add_sub_of_le ht] at E
  unfold state at E
  have one := ok (word d a b c) b c rfl
  have two := ok (word d a b' c') b' c' rfl
  rw [E] at one
  unfold experiment task at one two
  rw [target g.later g.horizon] at one two
  apply common_receipt one two j
  let j' := (m.out (run m p (word d a b' c') T)).probe j
  have pos := g.later.trans g.horizon
  have x : |proj j' (A T a)| ≤ noise T := (proj_le _ _).trans (pulse_small _ pos a)
  have y : |proj j' (B T d a)| ≤ noise T := (proj_le _ _).trans (pulse_small _ pos a)
  have bound (v : ℂ) (h : |proj j' v| ≤ noise T) (r s : Bool) :
      |proj j' (included v r) - proj j' (included v s)| ≤ noise T := by
    rw [proj_included,proj_included]
    have pos := (abs_nonneg _).trans h
    cases r <;> cases s <;> simp [h,pos]
  rw [proj_sub,proj_add,proj_add]
  have h1 := bound _ x b b'
  have h2 := bound _ y c c'
  rw [abs_le] at h1 h2 ⊢
  change -_ ≤ proj j' _ + proj j' _ - (proj j' _ + proj j' _) ∧
    proj j' _ + proj j' _ - (proj j' _ + proj j' _) ≤ _
  constructor <;> linarith

theorem vertical (g : Geometric T d a) (ok : works m T d p a) {i : ℕ}
    (hi : d < i) (ht : i ≤ T) (c : Bool) :
    state m p d a i true c ≠ state m p d a i false c := by
  obtain ⟨j,hj⟩ := g.first
  intro eq
  have h := coordinates_close m g ok hi ht eq j
  simp [included] at h
  exact hj.not_ge h

theorem at_least_two (g : Geometric T d a) (fit : Fits (restriction T d a) T p W) : 2 ≤ W := by
  obtain ⟨N,inst,card,k,ok⟩ := fit
  let _ : Fintype N := inst
  by_contra! bad
  exact vertical k g ok g.horizon le_rfl false
    (Fintype.card_le_one_iff.mp (show Fintype.card N ≤ 1 by omega) _ _)

theorem either_name [Fintype M] (small : Fintype.card M ≤ 2) {s t : M} (ne : s ≠ t)
    (x : M) : x = s ∨ x = t := by
  let f : Bool → M := fun b => if b then s else t
  have inj : Function.Injective f := by
    rintro (_|_) (_|_) <;> simp [f,ne,Ne.symm ne]
  have size : Fintype.card Bool = Fintype.card M :=
    Nat.le_antisymm (Fintype.card_le_of_injective _ inj) (by rwa [Fintype.card_bool])
  obtain ⟨b,eq⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩).2 x
  cases b
  · exact Or.inr eq.symm
  · exact Or.inl eq.symm

theorem fixed_first [Fintype M] (small : Fintype.card M ≤ 2)
    (g : Geometric T d a) (ok : works m T d p a) (b : Bool) :
    state m p d a (d+1) b false = state m p d a (d+1) b true := by
  let s := state m p d a (d+1)
  have v (c : Bool) : s true c ≠ s false c := vertical m g ok (Nat.lt_succ_self _) g.horizon c
  have diag : ¬(s true true = s false false ∧ s true false = s false true) := by
    obtain ⟨j,hj⟩ := g.first
    rintro ⟨h,k⟩
    have plus := coordinates_close m g ok (Nat.lt_succ_self _) g.horizon h j
    have minus := coordinates_close m g ok (Nat.lt_succ_self _) g.horizon k j
    simp only [included,ite_true,ite_false,Bool.false_eq_true,add_zero,zero_add,sub_zero,
      proj_add,proj_sub,abs_le] at plus minus
    apply hj.not_ge
    rw [abs_le]
    constructor <;> linarith
  have u := either_name small (v false) (s true true)
  have w := either_name small (v false) (s false true)
  rcases u with u|u <;> rcases w with w|w
  · exact False.elim (v true (u.trans w.symm))
  · cases b
    · exact w.symm
    · exact u.symm
  · exact False.elim (diag ⟨u,w.symm⟩)
  · exact False.elim (v true (u.trans w.symm))

theorem before_same (b c : Bool) (i : ℕ) (hi : i ≤ d) :
    state m p d a i b c = state m p d a i b false := by
  unfold state
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,run,ih (by omega)]
    simp only [word,ite_eq_right (show i ≠ d by omega)]

theorem at_second (hd : 0 < d) (b c : Bool) :
    state m p d a (d+1) b c =
      m.write ((d+1)%p) (state m p d a d b false) (bit a c) := by
  change m.write _ (state m p d a d b c) (word d a b c d) = _
  rw [before_same m b c d le_rfl]
  simp [word,hd.ne']

theorem first_forced (g : Geometric T d a) (ok : works m T d p a) :
    m.write (1%p) m.start (bit a true) ≠ m.write (1%p) m.start (bit a false) := by
  intro start
  have eq (n : ℕ) : state m p d a (n+1) true false = state m p d a (n+1) false false := by
    unfold state
    induction n with
    | zero => simpa [run,word] using start
    | succ n ih =>
      conv_rhs => rw [run]
      rw [run,ih]
      simp only [word,Nat.succ_ne_zero,ite_false]
  exact vertical m g ok (Nat.lt_succ_self _) g.horizon false (eq d)

theorem collision_lower (g : Geometric T d a) (same : p ∣ d)
    (fit : Fits (restriction T d a) T p W) : 3 ≤ W := by
  obtain ⟨N,inst,card,k,ok⟩ := fit
  let _ : Fintype N := inst
  by_contra! bad
  have small : Fintype.card N ≤ 2 := by omega
  have diff : state k p d a d true false ≠ state k p d a d false false := by
    intro eq
    apply vertical k g ok (Nat.lt_succ_self _) g.horizon false
    rw [at_second k g.later,at_second k g.later,eq]
  have exists_b : ∃ b, k.start = state k p d a d b false := by
    rcases either_name small diff k.start with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨b,before⟩ := exists_b
  have late := fixed_first k small g ok b
  rw [at_second k g.later,at_second k g.later,← before,(equal_tags p d).mpr same] at late
  exact first_forced k g ok late.symm

end Lower

theorem lag_optimum (g : Geometric T d a) (p : ℕ) :
    Optimal (restriction T d a) T p (if p ∣ d then 3 else 2) := by
  split
  · rename_i h
    exact ⟨always_three g p,fun _ => collision_lower g h⟩
  · rename_i h
    exact ⟨two_when_distinct g h,fun _ => at_least_two g⟩

theorem terminal (g : Geometric T d a) (p : ℕ) :
    Late (restriction T d a) T p 3 ∧ ∀ W, Late (restriction T d a) T p W → 3 ≤ W :=
  ⟨terminal_only.mpr (always_three g 1), fun _ h =>
    collision_lower g (one_dvd d) (terminal_only.mp h)⟩

#print axioms before_second
#print axioms after_second
#print axioms target
#print axioms pulse_small
#print axioms proj_add
#print axioms proj_included
#print axioms response_ok
#print axioms latch_run
#print axioms always_three
#print axioms equal_tags
#print axioms gate_run
#print axioms two_when_distinct
#print axioms shared_tail
#print axioms coordinates_close
#print axioms vertical
#print axioms at_least_two
#print axioms either_name
#print axioms fixed_first
#print axioms before_same
#print axioms at_second
#print axioms first_forced
#print axioms collision_lower
#print axioms lag_optimum
#print axioms terminal

end PhaseCost.Lag
