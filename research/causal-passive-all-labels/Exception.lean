import Bins
namespace PassiveGrid
open Letter
variable {N k : Nat}

theorem either_two {a b c : Nat} (ha : a<2) (hb : b<2) (hc : c<2)
    (ab : a≠b) (ac : a≠c) : b=c := by omega

/-- At two labels the midpoint obstruction has a different finite threshold. -/
theorem two_grid {R : Type} (hk : 0<k) (h : 3*k≤2*N) (s : Layer R 2 N k) : False := by
  have z := s.pc 0 (by omega)
  have e := s.pc N (by omega)
  have b := s.ps 0 N (by omega) (by omega)
  have low := either_two e (s.pc (N-k) (by omega)) z
    (s.ps (N-k) N (by omega) (by omega)).symm b.symm
  have high := either_two z (s.pc k (by omega)) e (s.ps 0 k (by omega) (by omega)) b
  have left := s.left k N (by omega) (by omega) high
  have right := s.right (N-k) 0 (by omega) (by omega) low
  rw [Nat.add_zero] at right
  have d₁ := s.cs 0 (N+(N-k)) (by omega) (by omega)
  have d₂ := s.cs k (2*N) (by omega) (by omega)
  have d₃ := s.cs 0 (2*N) (by omega) (by omega)
  have a : s.child N ≠ s.child 0 := fun eq => d₁ ((congrArg s.read eq).symm.trans right.symm)
  have a' : s.child N ≠ s.child (2*N) := fun eq => d₂ (left.trans (congrArg s.read eq))
  exact d₃ (congrArg s.read (either_two (s.cc _ (by omega)) (s.cc _ (by omega))
    (s.cc _ (by omega)) a a'))

variable {r : Rat} {p : Forecast 2}

theorem two_clock_lb (g : Accurate p r) (c : Causal p) (t : Tie p) : 1/3 ≤ r := by
  by_cases h : r<1/3
  · have b := radius_nonneg p g
    obtain ⟨n,k,hk,hn,gap⟩ := pick (m:=3) (by decide) (r/2) (by grind) (by grind)
    have gap' : 2*r*((2^n:Nat):Rat) < ((2*k:Nat):Rat) := by
      rw [Rat.natCast_mul]
      grind
    obtain ⟨s⟩ := before_after p c g n gap' (tie_middle p t n)
    exact False.elim (two_grid (by omega) (by omega) s)
  · grind

def cutoff (n : Nat) : Rat := if n%2=0 then 1 else 2

def alt : Forecast 2 where
  tag := fun w => if 3*x w < cutoff w.length then 0 else 1
  cap := fun _ => by split <;> omega
  out := fun _ j => if j=0 then 1/3 else 2/3

theorem alt_accurate : Accurate alt (1/3) := by
  intro w
  have := unit_posterior w
  have d : (1/3:Rat)*3=1 := Rat.div_mul_cancel (by decide)
  have e : (2/3:Rat)*3=2 := Rat.div_mul_cancel (by decide)
  have a : say alt w * 3 = if 3*x w < cutoff w.length then 1 else 2 := by
    by_cases k : 3*x w < cutoff w.length
    · simp only [say,alt,ite_eq_left k,ite_true,d]
    · simp only [say,alt,ite_eq_right k,e,ite_eq_right (show (1:Nat)≠0 by decide)]
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=3) _ (by decide) <;>
    simp only [Rat.add_mul,a,d,cutoff] <;> grind

theorem alt_tied : Tie alt := by
  intro u v l e
  simp only [say,alt,l,e]

theorem alt_causal : Causal alt := by
  intro a u v l e
  have i := unit_posterior u
  have j := unit_posterior v
  have h : (v.length+1)%2=0 ↔ v.length%2≠0 := by omega
  cases a <;> simp only [alt,cutoff,l,x,h,List.length_cons] at e ⊢ <;> grind

theorem clock_exception :
    (∃ a : Forecast 2, Accurate a (1/3) ∧ Causal a ∧ Tie a) ∧
    (∀ (a : Forecast 2) e, Accurate a e → Causal a → Tie a → 1/3 ≤ e) :=
  ⟨⟨_,alt_accurate,alt_causal,alt_tied⟩,fun _ _ g c t => two_clock_lb g c t⟩

theorem same_at {u v : Word} (l : u.length=v.length) (e : p.tag u=p.tag v) :
    say p u=say p v := by unfold say; rw [l,e]

theorem ends (g : Accurate p r) (u : Word) :
    say p (A::u) ≤ r ∧ 1 ≤ say p (B::u)+r := by
  have a := (g (A::u)).1
  have b := (g (B::u)).2
  simp only [x] at a b
  grind

theorem differ (g : Accurate p r) (h : r<1/2) (u : Word) :
    p.tag (A::u) ≠ p.tag (B::u) := by
  intro e
  have a := same_at (u:=A::u) (v:=B::u) rfl e
  have b := ends g u
  grind

def Frozen (p : Forecast 2) :=
  ∃ v, ∀ w, say p (H::A::w)=v ∧ say p (L::B::w)=v

def run (a b : Letter) : Nat → Word
  | 0 => [b]
  | n+1 => a::run a b n

theorem run_len (a b : Letter) (n : Nat) : (run a b n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,ih]

theorem run_prefix (a : Letter) (n : Nat) : ∃ w, run a a n=a::w := by
  cases n with
  | zero => exact ⟨[],rfl⟩
  | succ n => exact ⟨run a a n,rfl⟩

theorem run_bound (n : Nat) :
    x (run L B n)*((2^n:Nat):Rat)=1 ∧ (1-x (run H A n))*((2^n:Nat):Rat)=1 := by
  induction n with
  | zero => simp [run,x] <;> grind
  | succ n ih =>
    simp only [run,x,Nat.pow_succ,Rat.natCast_mul]
    grind

theorem trap (c : Causal p) (a b : Letter)
    (e : ∀ w, p.tag (a::b::w)=p.tag (b::b::w)) (n : Nat) :
    p.tag (run a b n)=p.tag (run b b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := c a _ _ ((run_len a b n).trans (run_len b b n).symm) ih
    obtain ⟨w,ew⟩ := run_prefix b n
    simp only [run]
    exact h.trans (by rw [ew]; exact e w)

theorem trapped_report (c : Causal p) (a b : Letter)
    (e : ∀ w, p.tag (a::b::w)=p.tag (b::b::w)) (n : Nat) :
    ∃ w, say p (run a b n)=say p (b::w) := by
  have h := same_at ((run_len a b n).trans (run_len b b n).symm) (trap c a b e n)
  obtain ⟨w,k⟩ := run_prefix b n
  exact ⟨w, k ▸ h⟩

theorem frozen_lb (g : Accurate p r) (c : Causal p) (f : Frozen p) : 1/2 ≤ r := by
  by_cases h : r<1/2
  · obtain ⟨v,pin⟩ := f
    obtain ⟨n,k,_,hn,close⟩ := pick (m:=1) (by decide) r (radius_nonneg p g) (by grind)
    have hn' := Rat.natCast_le_natCast.mpr (show k+1≤2^n by omega)
    rw [Rat.natCast_add] at hn'
    have e := run_bound n
    by_cases vlow : v≤r
    · have low (w : Word) : p.tag (H::A::w)=p.tag (A::A::w) := by
        apply either_two (p.cap (B::A::w)) (p.cap _) (p.cap _) _ (differ g h (A::w)).symm
        intro he
        have l := same_at (u:=B::A::w) (v:=H::A::w) rfl he
        have a := (pin w).1
        have b := (ends g (A::w)).2
        grind
      obtain ⟨u,hu⟩ := trapped_report c H A low n
      have a := (ends g u).1
      have b := (g (run H A n)).2
      have t := Rat.mul_le_mul_of_nonneg_right
        (show x (run H A n)≤2*r by grind) (Rat.natCast_nonneg (a:=2^n))
      grind
    · have high (w : Word) : p.tag (L::B::w)=p.tag (B::B::w) := by
        apply either_two (p.cap (A::B::w)) (p.cap _) (p.cap _) _ (differ g h (B::w))
        intro he
        have l := same_at (u:=A::B::w) (v:=L::B::w) rfl he
        have a := (pin w).2
        have b := (ends g (B::w)).1
        grind
      obtain ⟨u,hu⟩ := trapped_report c L B high n
      have a := (ends g u).2
      have b := (g (run L B n)).1
      have t := Rat.mul_le_mul_of_nonneg_right
        (show 1-x (run L B n)≤2*r by grind) (Rat.natCast_nonneg (a:=2^n))
      grind
  · grind

theorem global_two (g : Accurate p r) (c : Causal p) (t : Global p) : 1/2 ≤ r := by
  apply frozen_lb g c
  refine ⟨say p [],fun w => ⟨t _ _ ?_,t _ _ ?_⟩⟩ <;> simp only [x] <;> grind

theorem stat_two (g : Accurate p r) (c : Stationary p) (t : Tie p) : 1/2 ≤ r := by
  by_cases h : r<1/2
  · apply frozen_lb g (stat_causal c)
    refine ⟨say p [L,B], fun w => ?_⟩
    have pv {u v : Word} (e : p.tag u=p.tag v) : say p u=say p v := by
      unfold say
      rw [e,c.2 u.length v.length]
    have b : p.tag (B::w)=p.tag [B] := by
      apply either_two (p.cap [A]) (p.cap _) (p.cap _) _ (differ g h [])
      intro he
      have z := pv he
      have a := (ends g []).1
      have b' := (ends g w).2
      grind
    have e := pv (c.1 L _ _ b)
    exact ⟨(t (H::A::w) (L::B::w) rfl (by simp only [x]; grind)).trans e,e⟩
  · grind

theorem pinned_exception :
    (∃ a : Forecast 2, Accurate a (1/2) ∧ Stationary a ∧ Global a) ∧
    (∀ (a : Forecast 2) e, Accurate a e →
      (Causal a ∧ Global a) ∨ (Stationary a ∧ Tie a) → 1/2 ≤ e) := by
  have h : 0<1 := by decide
  have u : Accurate (spare h) (1/2) := by rw [← show rad 1=1/2 by unfold rad; grind]; exact spare_accurate h
  refine ⟨⟨_,u,spare_stat h,spare_tied h (by decide)⟩,fun a e g d => ?_⟩
  rcases d with ⟨c,t⟩|⟨c,t⟩
  · exact global_two g c t
  · exact stat_two g c t


def altNext (t j : Nat) : Letter → Nat
  | A => 0
  | B => 1
  | L => if t%2=0 then 0 else j
  | H => if t%2=0 then j else 1

theorem alt_implementation (a : Letter) (w : Word) :
    alt.tag (a::w)=altNext w.length (alt.tag w) a := by
  have i := unit_posterior w
  have h : (w.length+1)%2=0 ↔ w.length%2≠0 := by omega
  cases a <;> simp only [alt,cutoff,x,List.length_cons,altNext,h] <;> grind

/-- For every sufficiently fine dyadic test, not only one exceptional time. -/
theorem late_mismatch {h n : Nat} (hh : 1≤h) (p : Forecast (2*h+1+1))
    (c : Causal p) (g : Accurate p r) (hk : 0<k) (hn : (2*h+1)*k < 2^n)
    (gap : 2*r*((2^n:Nat):Rat) < (k:Rat)) : ¬ Middle p n := by
  intro tie
  obtain ⟨s⟩ := before_after p c g n gap tie
  exact no_layer hh hk hn s

/-- Conversion back to the probability of A. -/
def prob (y : Rat) := 1/8+y/4

theorem conversion (y z e : Rat) :
    (prob z ≤ prob y+e ∧ prob y ≤ prob z+e) ↔ (z ≤ y+4*e ∧ y ≤ z+4*e) := by
  unfold prob
  grind

theorem physical_tie (u v : Rat) :
    (1/8+3*u/4:Rat) = 1/8+3*v/4 ↔ u=v := by grind

end PassiveGrid

#print axioms PassiveGrid.either_two
#print axioms PassiveGrid.two_grid
#print axioms PassiveGrid.two_clock_lb
#print axioms PassiveGrid.alt_accurate
#print axioms PassiveGrid.alt_tied
#print axioms PassiveGrid.alt_causal
#print axioms PassiveGrid.clock_exception
#print axioms PassiveGrid.same_at
#print axioms PassiveGrid.ends
#print axioms PassiveGrid.differ
#print axioms PassiveGrid.run_len
#print axioms PassiveGrid.run_prefix
#print axioms PassiveGrid.run_bound
#print axioms PassiveGrid.trap
#print axioms PassiveGrid.trapped_report
#print axioms PassiveGrid.frozen_lb
#print axioms PassiveGrid.global_two
#print axioms PassiveGrid.stat_two
#print axioms PassiveGrid.pinned_exception
#print axioms PassiveGrid.alt_implementation
#print axioms PassiveGrid.late_mismatch
#print axioms PassiveGrid.conversion
#print axioms PassiveGrid.physical_tie
