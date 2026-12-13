import Init

/-! A unary cyclic source. Time zero emits the old phase. The current
label is the entire memory of a deterministic simulator. -/
namespace RingPeriod

inductive Tone where
  | low | mid | high
open Tone

/-- The representative domain may be infinite. Only these interval facts
are needed. The extra middle representative lets the construction read the
exact middle value at labels other than the two distinguished residues. -/
structure Rule (R : Type) where
  ok : R → Tone → Prop
  lo : R
  center : R
  hi : R
  lowOK : ok lo low
  leftOK : ok lo mid
  middleOK : ok center mid
  rightOK : ok hi mid
  highOK : ok hi high
  separate : ∀ z, ok z low → ok z high → False

def phase (h x t : Nat) : Nat := (x+t) % (h+h)

def tone (h u : Nat) : Tone :=
  if u=0 then low else if u=h then high else mid

def emit (h x t : Nat) : Tone := tone h (phase h x t)

variable {R L : Type} (rule : Rule R)

def conflict (h x y : Nat) : Prop :=
  ∃ t : Nat, ¬∃ z, rule.ok z (emit h x t) ∧ rule.ok z (emit h y t)

theorem incompatible_iff (a b : Tone) :
    (¬∃ z, rule.ok z a ∧ rule.ok z b) ↔
      ((a=low ∧ b=high) ∨ (a=high ∧ b=low)) := by
  constructor
  · intro no
    cases a <;> cases b <;>
      first | exact Or.inl ⟨rfl,rfl⟩
            | exact Or.inr ⟨rfl,rfl⟩
            | exact False.elim (no ⟨rule.lo,rule.lowOK,rule.lowOK⟩)
            | exact False.elim (no ⟨rule.lo,rule.lowOK,rule.leftOK⟩)
            | exact False.elim (no ⟨rule.lo,rule.leftOK,rule.lowOK⟩)
            | exact False.elim (no ⟨rule.center,rule.middleOK,rule.middleOK⟩)
            | exact False.elim (no ⟨rule.hi,rule.rightOK,rule.highOK⟩)
            | exact False.elim (no ⟨rule.hi,rule.highOK,rule.rightOK⟩)
            | exact False.elim (no ⟨rule.hi,rule.highOK,rule.highOK⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) ⟨z,ha,hb⟩
    · exact rule.separate z ha hb
    · exact rule.separate z hb ha

theorem tone_low (h u : Nat) : tone h u=low ↔ u=0 := by
  unfold tone
  split <;> simp_all
  split <;> simp_all

theorem tone_high {h : Nat} (hp : 0<h) (u : Nat) : tone h u=high ↔ u=h := by
  unfold tone
  split
  · simp_all; omega
  · split <;> simp_all

theorem phase_shift (h x t d : Nat) :
    phase h (x+d) t = (phase h x t+d) % (h+h) := by
  unfold phase
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem phase_zero {h : Nat} (hp : 0<h) (x t : Nat) :
    ∃ j, phase h x (t+j)=0 := by
  let j := h+h-phase h x t
  have bound : phase h x t < h+h := Nat.mod_lt _ (by omega)
  refine ⟨j,?_⟩
  change (x+(t+j))%(h+h)=0
  rw [← Nat.add_assoc, ← Nat.mod_add_mod]
  change (phase h x t + (h+h-phase h x t))%(h+h)=0
  rw [Nat.add_sub_of_le (Nat.le_of_lt bound)]
  exact Nat.mod_self _

theorem matching {h x y : Nat} (hp : 0<h) (lt : x<y) (bound : y<h+h) :
    conflict rule h x y ↔ y=x+h := by
  let d := y-x
  have ds : x+d=y := by omega
  have dl : d<h+h := by omega
  constructor
  · rintro ⟨t,cl⟩
    have step := phase_shift h x t d
    rw [ds] at step
    rcases (incompatible_iff rule _ _).mp cl with ⟨p,q⟩|⟨p,q⟩
    · have a := (tone_low _ _).mp p
      have b := (tone_high hp _).mp q
      rw [a,b,Nat.zero_add,Nat.mod_eq_of_lt dl] at step
      omega
    · have a := (tone_high hp _).mp p
      have b := (tone_low _ _).mp q
      rw [a,b] at step
      by_cases small : h+d < h+h
      · rw [Nat.mod_eq_of_lt small] at step
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : h+d ≥ h+h),
            Nat.mod_eq_of_lt (by omega : h+d-(h+h)<h+h)] at step
        omega
  · intro eq
    obtain ⟨j,hj⟩ := phase_zero hp x 0
    refine ⟨0+j,(incompatible_iff rule _ _).mpr (Or.inl ⟨(tone_low _ _).mpr hj,?_⟩)⟩
    apply (tone_high hp _).mpr
    rw [eq,phase_shift,hj,Nat.zero_add,Nat.mod_eq_of_lt (by omega : h < h+h)]

theorem two_colors {h x y : Nat} (hp : 0<h) (lt : x<y) (bound : y<h+h)
    (edge : conflict rule h x y) : decide (x<h) ≠ decide (y<h) := by
  have eq := (matching rule hp lt bound).mp edge
  simp [show x<h by omega,show ¬y<h by omega]

theorem one_color_fails {h : Nat} (hp : 0<h) (c : Nat → Unit) :
    conflict rule h 0 h ∧ c 0=c h :=
  ⟨(matching rule hp hp (by omega)).mpr (by omega),Subsingleton.elim _ _⟩

/-- k=2^(r+1) and N=2h. The arithmetic obstruction works even when the
second factor m of the half-turn h is even; oddness is needed for attainment. -/
def size (r : Nat) : Nat := 2^r * 2

theorem odd_multiple (h d : Nat) (odd : d%2=1) :
    ∃ i q, i*d=h+(h+h)*q := by
  refine ⟨h,d/2,?_⟩
  have e : d=1+2*(d/2) := by omega
  calc
    h*d = h*(1+2*(d/2)) := congrArg (fun x => h*x) e
    _ = _ := by rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_two]

theorem antipode_multiple (r m d : Nat) (bad : ¬size r ∣ d) :
    ∃ i q, i*d=2^r*m+(2^r*m+2^r*m)*q := by
  induction r generalizing d with
  | zero =>
    apply odd_multiple
    have b : ¬ 2 ∣ d := bad
    rcases Nat.mod_two_eq_zero_or_one d with h|h
    · exact False.elim (b (Nat.dvd_of_mod_eq_zero h))
    · exact h
  | succ r ih =>
    rcases Nat.mod_two_eq_zero_or_one d with h|h
    · let e := d/2
      have de : d=2*e := by omega
      have be : ¬size r ∣ e := by
        rintro ⟨j,ej⟩
        apply bad
        refine ⟨j,?_⟩
        rw [de,ej]
        unfold size
        rw [Nat.pow_succ]
        ac_rfl
      obtain ⟨i,q,eq⟩ := ih e be
      refine ⟨i,q,?_⟩
      have hh : 2^(r+1)*m = 2*(2^r*m) := by rw [Nat.pow_succ]; ac_rfl
      rw [hh,de,Nat.mul_left_comm i 2 e,eq,Nat.mul_add, ← Nat.mul_assoc 2 (2^r*m+2^r*m) q,
          Nat.mul_add 2 (2^r*m) (2^r*m)]
    · exact odd_multiple _ d h

def run (advance : L → L) (initial : L) : Nat → L
  | 0 => initial
  | t+1 => advance (run advance initial t)

def validFrom (h x : Nat) (advance : L → L) (read : L → R) (initial : L) : Prop :=
  ∀ t, rule.ok (read (run advance initial t)) (emit h x t)

theorem propagate {advance : L → L} {initial : L} {t d : Nat}
    (eq : run advance initial t = run advance initial (t+d)) (j : Nat) :
    run advance initial (t+j) = run advance initial (t+j+d) := by
  induction j with
  | zero => exact eq
  | succ j ih =>
    rw [show t+j.succ+d=(t+j+d)+1 by omega,Nat.add_succ,run,run,ih]

theorem iterate_period {advance : L → L} {initial : L} {t d : Nat}
    (eq : run advance initial t = run advance initial (t+d)) (i : Nat) :
    run advance initial t = run advance initial (t+i*d) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (propagate eq (i*d))

theorem phase_lift {h x t j : Nat} (hp : 0<h) (zero : phase h x t=0)
    (q : Nat) (step : j=h+(h+h)*q) : phase h x (t+j)=h := by
  change (x+(t+j))%(h+h)=h
  rw [← Nat.add_assoc, ← Nat.mod_add_mod]
  change (phase h x t+j)%(h+h)=h
  rw [zero,Nat.zero_add,step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : h<h+h)]

/-- No stationarity or finiteness assumption is needed for the repeated-label
obstruction. The repeated pair may already occur during a proposed transient. -/
theorem every_repeat {r m x t d : Nat} (hm : 0<m) {advance : L → L} {read : L → R}
    {initial : L} (ok : validFrom rule (2^r*m) x advance read initial)
    (eq : run advance initial t = run advance initial (t+d)) :
    size r ∣ d := by
  apply Classical.byContradiction
  intro bad
  have hp : 0<2^r*m := Nat.mul_pos (Nat.two_pow_pos r) hm
  obtain ⟨i,q,step⟩ := antipode_multiple r m d bad
  obtain ⟨j,hj⟩ := phase_zero hp x t
  have antipode := phase_lift hp hj q step
  have before := ok (t+j)
  have after := ok (t+j+i*d)
  have lo : emit (2^r*m) x (t+j)=low := (tone_low _ _).mpr hj
  have hi : emit (2^r*m) x (t+j+i*d)=high := (tone_high hp _).mpr antipode
  rw [lo,iterate_period (propagate eq j) i] at before
  rw [hi] at after
  exact rule.separate _ before after

theorem early_distinct {r m x t u : Nat} (hm : 0<m) {advance : L → L} {read : L → R}
    {initial : L} (ok : validFrom rule (2^r*m) x advance read initial)
    (lt : t<u) (bound : u<size r) : run advance initial t ≠ run advance initial u := by
  intro eq
  have d : size r ∣ u-t := every_repeat rule hm ok (t:=t) (d:=u-t) (by
    rw [Nat.add_sub_of_le (Nat.le_of_lt lt)]; exact eq)
  have enough := Nat.le_of_dvd (by omega : 0<u-t) d
  omega

theorem first_block {r m x : Nat} (hm : 0<m) {advance : L → L} {read : L → R}
    {initial : L} (ok : validFrom rule (2^r*m) x advance read initial) :
    Function.Injective (fun t : Fin (size r) => run advance initial t.val) := by
  intro t u eq
  rcases Nat.lt_trichotomy t.val u.val with h|h|h
  · exact False.elim (early_distinct rule hm ok h u.isLt eq)
  · exact Fin.ext h
  · exact False.elim (early_distinct rule hm ok h t.isLt eq.symm)

theorem label_lower {r m x n : Nat} (hm : 0<m)
    {advance : Fin n → Fin n} {read : Fin n → R} {initial : Fin n}
    (ok : validFrom rule (2^r*m) x advance read initial) : size r ≤ n := by
  let f := fun t : Fin (size r) => run advance initial t.val
  have inj : Function.Injective f := first_block rule hm ok
  have unique : ((List.finRange (size r)).map f).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun ne eq => ne (inj eq))
  have sub : (List.finRange (size r)).map f ⊆ List.finRange n := by
    intro z _
    exact List.mem_finRange z
  simpa using unique.length_le_of_subset sub

def half (r b : Nat) : Nat := 2^r*(2*b+1)

theorem size_pos (r : Nat) : 0<size r :=
  Nat.mul_pos (Nat.two_pow_pos _) (by decide)

theorem half_decomposition (r b : Nat) : half r b = 2^r+size r*b := by
  unfold half size
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  exact Nat.add_comm _ _

theorem half_residue (r b : Nat) : half r b % size r = 2^r := by
  have lt : 2^r < size r := by
    unfold size
    have := Nat.two_pow_pos r
    omega
  rw [half_decomposition,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem size_divides (r b : Nat) : size r ∣ half r b+half r b := by
  refine ⟨2*b+1,?_⟩
  unfold size half
  rw [← Nat.mul_two,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (2*b+1) 2]

def encode (r x : Nat) : Fin (size r) :=
  ⟨x%size r,Nat.mod_lt _ (size_pos _)⟩

def advanceK (r : Nat) (z : Fin (size r)) : Fin (size r) := encode r (z.val+1)

def readK (r : Nat) (z : Fin (size r)) : R :=
  if z.val=0 then rule.lo else if z.val=2^r then rule.hi else rule.center

theorem runK (r x t : Nat) :
    run (advanceK r) (encode r x) t = encode r (x+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    apply Fin.ext
    exact Nat.mod_add_mod (x+t) (size r) 1

theorem fixed_quotient (r b x t : Nat) :
    run (advanceK r) (encode r x) t = encode r (phase (half r b) x t) := by
  rw [runK]
  apply Fin.ext
  exact (Nat.mod_mod_of_dvd (x+t) (size_divides r b)).symm

theorem read_correct (r b u : Nat) :
    rule.ok (readK rule r (encode r u)) (tone (half r b) u) := by
  unfold tone
  by_cases hz : u=0
  · subst u
    simpa [readK,encode] using rule.lowOK
  · by_cases ht : u=half r b
    · have nz : 2^r ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
      have hm : u%size r = 2^r := ht ▸ half_residue r b
      rw [ite_eq_right hz,ite_eq_left ht]
      simpa [readK,encode,hm,nz] using rule.highOK
    · rw [ite_eq_right hz,ite_eq_right ht]
      unfold readK
      split
      · exact rule.leftOK
      · split
        · exact rule.rightOK
        · exact rule.middleOK

theorem all_starts_upper (r b x : Nat) :
    validFrom rule (half r b) x (advanceK r) (readK rule r) (encode r x) := by
  intro t
  rw [fixed_quotient r b x t]
  exact read_correct rule _ _ _

def realizes (h n : Nat) : Prop :=
  ∃ (advance : Fin n → Fin n) (read : Fin n → R) (init : Fin (h+h) → Fin n),
    ∀ x, validFrom rule h x.val advance read (init x)

theorem sharp (r b : Nat) :
    realizes rule (half r b) (size r) ∧
    ∀ n, realizes rule (half r b) n → size r ≤ n := by
  constructor
  · exact ⟨advanceK r,readK rule r,fun x => encode r x.val,fun x => all_starts_upper rule r b x.val⟩
  · rintro n ⟨advance,read,init,ok⟩
    have mpos : 0<2*b+1 := by omega
    have hp : 0<half r b := Nat.mul_pos (Nat.two_pow_pos r) mpos
    exact label_lower rule mpos (ok ⟨0,by omega⟩)

theorem factor_half {h : Nat} (hp : 0<h) : ∃ r b, h=half r b := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    rcases Nat.mod_two_eq_zero_or_one h with h0|h1
    · obtain ⟨r,b,e⟩ := ih (h/2) (by omega) (by omega)
      refine ⟨r+1,b,?_⟩
      calc
        h = 2*(h/2) := by omega
        _ = 2*half r b := by rw [e]
        _ = half (r+1) b := by unfold half; rw [Nat.pow_succ]; ac_rfl
    · refine ⟨0,h/2,?_⟩
      unfold half
      rw [Nat.pow_zero,Nat.one_mul]
      omega

theorem every_even_ring {h : Nat} (hp : 0<h) :
    ∃ r b, h+h=2^(r+1)*(2*b+1) ∧
      realizes rule h (2^(r+1)) ∧
      ∀ n, realizes rule h n → 2^(r+1)≤n := by
  obtain ⟨r,b,rfl⟩ := factor_half hp
  refine ⟨r,b,?_,?_⟩
  · unfold half
    rw [← Nat.mul_two,Nat.pow_succ]
    ac_rfl
  · exact sharp rule r b

theorem powers_unbounded (bound : Nat) :
    ∃ h, 0<h ∧ 2*bound<h+h ∧ realizes rule h (h+h) ∧
      ∀ n, realizes rule h n → h+h≤n := by
  have lt : bound<2^bound := Nat.lt_two_pow_self
  have eq : half bound 0=2^bound := by simp [half]
  have sz : size bound = half bound 0 + half bound 0 := by
    rw [eq]
    exact Nat.mul_two _
  refine ⟨half bound 0,by omega,by omega,?_⟩
  rw [←sz]
  exact sharp rule bound 0

/-- One tick is 1/8. Source: (0,2*u,4*u). Radius: four ticks.
The two tests use u=4 (inclusive boundary) and u=3 (strict slack). -/
def tickOK (u z : Int) : Tone → Prop
  | low => -4 ≤ z ∧ z ≤ 4
  | mid => 2*u-4 ≤ z ∧ z ≤ 2*u+4
  | high => 4*u-4 ≤ z ∧ z ≤ 4*u+4

def ticks (u : Int) (cond : 2<u ∧ u≤4) : Rule Int where
  ok := tickOK u
  lo := u
  center := 2*u
  hi := 3*u
  lowOK := by simp only [tickOK]; omega
  leftOK := by simp only [tickOK]; omega
  middleOK := by simp only [tickOK]; omega
  rightOK := by simp only [tickOK]; omega
  highOK := by simp only [tickOK]; omega
  separate z hl hh := by simp only [tickOK] at hl hh; omega

theorem four_phase_examples (u : Int) (cond : 2<u ∧ u≤4) :
    realizes (ticks u cond) 2 4 ∧ ∀ n, realizes (ticks u cond) 2 n → 4≤n :=
  sharp (ticks u cond) 1 0

#print axioms incompatible_iff
#print axioms tone_low
#print axioms tone_high
#print axioms phase_shift
#print axioms phase_zero
#print axioms matching
#print axioms two_colors
#print axioms one_color_fails
#print axioms odd_multiple
#print axioms antipode_multiple
#print axioms propagate
#print axioms iterate_period
#print axioms phase_lift
#print axioms every_repeat
#print axioms early_distinct
#print axioms first_block
#print axioms label_lower
#print axioms size_pos
#print axioms half_decomposition
#print axioms half_residue
#print axioms size_divides
#print axioms runK
#print axioms fixed_quotient
#print axioms read_correct
#print axioms all_starts_upper
#print axioms sharp
#print axioms factor_half
#print axioms every_even_ring
#print axioms powers_unbounded
#print axioms four_phase_examples

end RingPeriod
