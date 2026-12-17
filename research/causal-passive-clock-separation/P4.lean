import Init

/- A passive binary filter. Chronological words are stored newest symbol first.
   value = 48*x, and report = 192*forecast - 24.  Accuracy r here means
   absolute error r/192 in the probability of the next symbol A. -/
namespace P4

inductive Sym where
  | A | B | L | H
  deriving DecidableEq
open Sym
abbrev W := List Sym

def step : Sym → Rat → Rat
  | A, _ => 0
  | B, _ => 48
  | L, x => x / 2
  | H, x => (48+x) / 2

def value : W → Rat
  | [] => 24
  | a::w => step a (value w)

structure Machine (S : Type) where
  start : S
  push : Nat → S → Sym → S
  out : Nat → S → Rat

def label {S : Type} (m : Machine S) : W → S
  | [] => m.start
  | a::w => m.push w.length (label m w) a

def report {S : Type} (m : Machine S) (w : W) : Rat :=
  m.out w.length (label m w)

def Accurate {S : Type} (m : Machine S) (r : Rat) (w : W) : Prop :=
  report m w ≤ value w + r ∧ value w ≤ report m w + r

def UpTo {S : Type} (m : Machine S) (r : Rat) (n : Nat) : Prop :=
  ∀ w, w.length ≤ n → Accurate m r w

def Tie {S : Type} (m : Machine S) : Prop :=
  ∀ u v : W, u.length = v.length → value u = value v → report m u = report m v

def Global {S : Type} (m : Machine S) : Prop :=
  ∀ u v : W, value u = value v → report m u = report m v

theorem range (w : W) : 0 ≤ value w ∧ value w ≤ 48 := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp only [value, step] <;> grind

variable {S : Type} {m : Machine S} {u v : W} {r : Rat}

theorem same (len : u.length = v.length) (eq : label m u = label m v) :
    report m u = report m v := by
  unfold report
  rw [len, eq]

theorem next (len : u.length = v.length) (eq : label m u = label m v) (a : Sym) :
    label m (a::u) = label m (a::v) := by
  simp only [label, len, eq]

theorem sep (gu : Accurate m r u) (gv : Accurate m r v)
    (len : u.length = v.length) (dist : value u + 2*r < value v) :
    label m u ≠ label m v := by
  intro e
  have := same len e
  unfold Accurate at gu gv
  grind

theorem pair {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

variable {p : Machine Bool} {w : W}

theorem forced (gA : Accurate p r (A::w)) (gB : Accurate p r (B::w))
    (gu : Accurate p r u) (len : u.length = w.length+1) (rs : 2*r < 48) :
    (value u + 2*r < 48 → label p u = label p (A::w)) ∧
    (2*r < value u → label p u = label p (B::w)) := by
  have h := sep gA gB rfl (by simp only [value, step]; grind)
  constructor
  · intro e
    exact pair (sep gu gB len e) h
  · intro e
    exact pair (Ne.symm (sep gA gu len.symm (by simp only [value, step]; grind))) h.symm

/-- Relative to a common base length, a pair of reachable parents forces
opposite forecasts for two children of value 24. A public clock is allowed. -/
theorem collision (b u v : W) (g : UpTo p r (b.length+2)) (rs : 2*r < 48)
    (lu : u.length = b.length+1) (lv : v.length = b.length+1)
    (low : value u + 2*r < 48) (high : 2*r < value v)
    (low' : value v / 2 + 2*r < 48) (high' : 2*r < (48+value u)/2) :
    report p (L::B::b) ≤ r ∧ 48 ≤ report p (H::A::b) + r := by
  have ga := g (A::b) (by simp)
  have gb := g (B::b) (by simp)
  have gu := g u (by omega)
  have gv := g v (by omega)
  have eu := (forced ga gb gu lu rs).1 low
  have ev := (forced ga gb gv lv rs).2 high
  have gla := g (A::A::b) (by simp)
  have ghb := g (B::A::b) (by simp)
  have gl := g (L::v) (by simp [lv])
  have gh := g (H::u) (by simp [lu])
  have el := (forced gla ghb gl (by simp [lv]) rs).1 low'
  have eh := (forced gla ghb gh (by simp [lu]) rs).2 high'
  have rl := same (m := p) (u := L::B::b) (v := A::A::b) rfl
    ((next lv ev L).symm.trans el)
  have rh := same (m := p) (u := H::A::b) (v := B::A::b) rfl
    ((next lu eu H).symm.trans eh)
  rw [rl,rh]
  unfold Accurate at gla ghb
  simp only [value, step] at gla ghb
  grind

theorem short (g : UpTo p r 2) (h : r < 15) :
    report p [L,B] ≤ r ∧ 48 ≤ report p [H,A] + r := by
  exact collision [] [L] [H] g (by grind) rfl rfl
    (by simp only [value,step]; grind) (by simp only [value,step]; grind)
    (by simp only [value,step]; grind) (by simp only [value,step]; grind)

theorem free_lb (g : UpTo p r 2) : 12 ≤ r := by
  by_cases h : r < 15
  · have a := (short g h).1
    have b := (g [L,B] (by decide)).2
    have c : value [L,B] = 24 := by simp only [value,step]; grind
    grind
  · grind

theorem reports_at_threshold (g : UpTo p 12 2) :
    value [L,B] = 24 ∧ value [H,A] = 24 ∧
    report p [L,B] = 12 ∧ report p [H,A] = 36 := by
  have a := short g (by decide)
  have b := (g [L,B] (by decide)).2
  have c := (g [H,A] (by decide)).1
  have d : value [L,B] = 24 := by simp only [value,step]; grind
  have e : value [H,A] = 24 := by simp only [value,step]; grind
  grind

theorem tie_lb_two (g : UpTo p r 2) (eq : report p [L,B] = report p [H,A]) :
    15 ≤ r := by
  by_cases h : r < 15
  · have := short g h
    grind
  · grind

def freely : Machine Bool where
  start := false
  push := fun _ _ a => match a with | A | L => false | B | H => true
  out := fun _ s => if s then 36 else 12

theorem free_ub (u : W) : Accurate freely 12 u := by
  cases u with
  | nil =>
    unfold Accurate
    simp only [freely,report,label,value]; grind
  | cons a v =>
    have := range v
    cases a <;> simp [Accurate,report,label,freely,value,step] <;> grind

inductive Bin where
  | small | mid | big
  deriving DecidableEq
open Bin

def bin (x : Rat) := if x < 16 then small else if x < 32 then mid else big

def three : Machine Bin where
  start := mid
  push := fun _ s a => match a with
    | A => small | B => big
    | L => if s == big then mid else small
    | H => if s == small then mid else big
  out := fun _ s => match s with | small => 8 | mid => 24 | big => 40

theorem bins (u : W) : label three u = bin (value u) := by
  induction u with
  | nil => decide
  | cons a v ih =>
    have := range v
    simp only [label,ih,value]
    cases a <;> simp [three,bin,step] <;> grind

theorem three_ub (u : W) : Accurate three 8 u := by
  have := range u
  simp only [Accurate,report,bins]
  simp [three,bin] <;> grind

theorem three_tie : Global three := by
  intro u v he
  simp only [report,bins,he]
  rfl


/-- Fixed threshold witnesses attain the two-arrival bound with clock. -/
def horizon : Machine Bool where
  start := true
  push := fun t s a => match a with
    | A => false | B | H => true | L => if t = 0 then false else s
  out := fun _ s => if s then 33 else 12

theorem horizon_cases (u : W) (h : u.length ≤ 2) :
    label horizon u = decide (18 ≤ value u) ∧ Accurate horizon 15 u := by
  cases u with
  | nil =>
    simp only [Accurate,horizon,label,report,value]; grind
  | cons a u =>
    cases u with
    | nil =>
      cases a <;> simp only [Accurate,horizon,label,report,value,step,List.length_nil] <;> grind
    | cons b u =>
      cases u with
      | nil =>
        cases a <;> cases b <;>
          simp only [Accurate,horizon,label,report,value,step,List.length_nil,List.length_cons] <;> grind
      | cons c u => simp at h

theorem horizon_ub : UpTo horizon 15 2 := fun u h => (horizon_cases u h).2

theorem horizon_tie (hu : u.length ≤ 2) (hv : v.length ≤ 2) (e : value u = value v) :
    report horizon u = report horizon v := by
  simp only [report, (horizon_cases u hu).1,(horizon_cases v hv).1,e]
  rfl

/-- No bounded realisation can have a strictly positive uniform increment. -/
theorem no_drift (f : Nat → Rat) (d : Rat) (hd : 0 < d)
    (cap : ∀ n, f n ≤ 48) (inc : ∀ n, f n + d ≤ f (n+1)) : False := by
  have h : ∀ n : Nat, f 0 + (n:Rat)*d ≤ f n := by
    intro n
    induction n with
    | zero => grind
    | succ n ih =>
      have k := inc n
      have l : ((n+1:Nat):Rat) = (n:Rat)+1 := by simp [Rat.natCast_add]
      grind
  let q := (48-f 0)/d
  let n := (q.floor+1).toNat
  have le : q.floor < (n:Int) := by
    dsimp [n]
    omega
  have rat : q < (n:Rat) := Rat.floor_lt_iff.mp le
  have lt := (Rat.div_lt_iff hd).mp rat
  have k := cap n
  have l := h n
  grind

def lo : Nat → W
  | 0 => [A]
  | n+1 => L::H::lo n

def hi : Nat → W
  | 0 => [B]
  | n+1 => H::L::hi n

def base : Nat → W
  | 0 => []
  | n+1 => A::A::base n

theorem reached (n : Nat) :
    (lo n).length = (base n).length+1 ∧ (hi n).length = (base n).length+1 ∧
    value (lo n) ≤ 16 ∧ value (hi n) = 48 - value (lo n) := by
  induction n with
  | zero => simp only [lo,hi,base,List.length_cons,List.length_nil,value,step]; grind
  | succ n ih =>
    simp only [lo,hi,base,List.length_cons,value,step]
    grind

theorem clock_lb (g : ∀ w, Accurate p r w) (t : Tie p) : 16 ≤ r := by
  by_cases h : r < 16
  · exfalso
    apply no_drift (fun n => value (lo n)) (48-3*r) (by grind) (fun n => (range (lo n)).2)
    intro n
    obtain ⟨lu,lv,b,e⟩ := reached n
    by_cases q : 4*r-48 < value (lo n)
    · have s := collision (base n) (lo n) (hi n) (p:=p) (r:=r) (fun w _ => g w)
        (by grind) lu lv (by grind) (by grind) (by grind) (by grind)
      have eq := t (L::B::base n) (H::A::base n) rfl (by simp only [value,step]; grind)
      grind
    · simp only [lo,value,step]
      grind
  · grind

def cut (n : Nat) : Rat := if n%2 = 0 then 16 else 32

def clock : Machine Bool where
  start := true
  push := fun t s a => match a with
    | A => false | B => true
    | L => if t%2 = 0 then false else s
    | H => if t%2 = 0 then s else true
  out := fun _ s => if s then 32 else 16

theorem clock_bins (w : W) : label clock w = decide (cut w.length ≤ value w) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have := range w
    have h : (w.length + 1) % 2 = 0 ↔ w.length % 2 ≠ 0 := by omega
    simp only [label,ih,value,List.length_cons]
    cases a <;> simp [clock,cut,step,h] <;> grind

theorem clock_ub (w : W) : Accurate clock 16 w := by
  have := range w
  simp only [Accurate,report,clock_bins]
  simp [clock,cut] <;> grind

theorem clock_tie : Tie clock := by
  intro u v len e
  simp only [report,clock_bins,len,e]


def iterate (a b : Sym) : Nat → W
  | 0 => [b]
  | n+1 => a :: iterate a b n

theorem iter_len (a b : Sym) (n : Nat) :
    (iterate a b n).length = (b::List.replicate n b).length := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate,ih]

theorem trapped (a b : Sym)
    (trap : ∀ w, label p (a::b::w) = label p (b::b::w)) (n : Nat) :
    label p (iterate a b n) = label p (b::List.replicate n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate,List.replicate_succ]
    exact (next (iter_len a b n) ih a).trans (trap (List.replicate n b))

theorem either_end (g : ∀ w, Accurate p r w) (rs : 2*r < 48) (a : Sym) (w : W) :
    label p (a::w) = label p (A::w) ∨ label p (a::w) = label p (B::w) := by
  have h := sep (g (A::w)) (g (B::w)) rfl (by simp only [value,step]; grind)
  by_cases k : label p (a::w) = label p (B::w)
  · exact Or.inr k
  · exact Or.inl (pair k h)

theorem endpoint_reports (g : ∀ w, Accurate p r w) (w : W) :
    report p (A::w) ≤ r ∧ 48 ≤ report p (B::w) + r := by
  have a := (g (A::w)).1
  have b := (g (B::w)).2
  simp only [value,step] at a b
  grind

theorem drift_high (g : ∀ w, Accurate p r w) (rs : 2*r < 48)
    (hi' : ∀ w, 48 ≤ report p (L::B::w) + r) : False := by
  have trap : ∀ w, label p (L::B::w) = label p (B::B::w) := by
    intro w
    rcases either_end g rs L (B::w) with l|h
    · have e := same (u:=L::B::w) (v:=A::B::w) rfl l
      have lt := (endpoint_reports g (B::w)).1
      have k := hi' w
      grind
    · exact h
  apply no_drift (fun n => 48-value (iterate L B n)) (24-r) (by grind)
  · intro n
    have := (range (iterate L B n)).1
    grind
  · intro n
    have e := same (iter_len L B n) (trapped L B trap n)
    have lb := (endpoint_reports g (List.replicate n B)).2
    have ub := (g (iterate L B n)).1
    simp only [iterate,value,step]
    grind

theorem drift_low (g : ∀ w, Accurate p r w) (rs : 2*r < 48)
    (lo' : ∀ w, report p (H::A::w) ≤ r) : False := by
  have trap : ∀ w, label p (H::A::w) = label p (A::A::w) := by
    intro w
    rcases either_end g rs H (A::w) with l|h
    · exact l
    · have e := same (u:=H::A::w) (v:=B::A::w) rfl h
      have lt := (endpoint_reports g (A::w)).2
      have k := lo' w
      grind
  apply no_drift (fun n => value (iterate H A n)) (24-r) (by grind) (fun n => (range _).2)
  intro n
  have e := same (iter_len H A n) (trapped H A trap n)
  have ub := (endpoint_reports g (List.replicate n A)).1
  have lb := (g (iterate H A n)).2
  simp only [iterate,value,step]
  grind

def Pinned (p : Machine Bool) : Prop :=
  ∃ c, ∀ w, report p (L::B::w) = c ∧ report p (H::A::w) = c

theorem pinned_lb (g : ∀ w, Accurate p r w) (pin : Pinned p) : 24 ≤ r := by
  obtain ⟨c,h⟩ := pin
  by_cases rs : 2*r < 48
  · exfalso
    have v := (h []).1
    rcases either_end g rs L [B] with l|k
    · have e := same (u:=[L,B]) (v:=[A,B]) rfl l
      have ub := (endpoint_reports g [B]).1
      exact drift_low g rs (fun w => by have := (h w).2; grind)
    · have e := same (u:=[L,B]) (v:=[B,B]) rfl k
      have lb := (endpoint_reports g [B]).2
      exact drift_high g rs (fun w => by have := (h w).1; grind)
  · grind

theorem global_lb (g : ∀ w, Accurate p r w) (tie : Global p) : 24 ≤ r := by
  apply pinned_lb g
  refine ⟨report p [], fun w => ⟨tie _ _ ?_, tie _ _ ?_⟩⟩ <;>
    simp only [value,step] <;> grind

def Stationary {S : Type} (m : Machine S) : Prop :=
  (∀ n s a, m.push n s a = m.push 0 s a) ∧ (∀ n s, m.out n s = m.out 0 s)

theorem time_free (s : Stationary p) (e : label p u = label p v) :
    report p u = report p v := by
  unfold report
  rw [s.2 u.length, s.2 v.length,e]

theorem fixed_reset (g : ∀ w, Accurate p r w) (rs : 2*r < 48) (s : Stationary p)
    (w : W) : label p (B::w) = label p [B] := by
  have h := sep (g [A]) (g [B]) rfl (by simp only [value,step]; grind)
  apply pair _ h.symm
  intro l
  have e := time_free s l
  have a := (endpoint_reports g []).1
  have b := (endpoint_reports g w).2
  grind

theorem stationary_lb (g : ∀ w, Accurate p r w) (s : Stationary p) (tie : Tie p) :
    24 ≤ r := by
  by_cases rs : 2*r < 48
  · apply pinned_lb g
    refine ⟨report p [L,B], fun w => ?_⟩
    have eq : report p (L::B::w) = report p [L,B] := by
      apply time_free s
      simp only [label] -- expose the final L transition
      have eh := fixed_reset g rs s w
      change p.push (B::w).length (label p (B::w)) L =
             p.push [B].length (label p [B]) L
      rw [s.1 (B::w).length,s.1 [B].length,eh]
    exact ⟨eq, (tie (H::A::w) (L::B::w) rfl (by simp only [value,step]; grind)).trans eq⟩
  · grind

def constant : Machine Bool where
  start := false
  push := fun _ _ _ => false
  out := fun _ _ => 24

theorem constant_ub (w : W) : Accurate constant 24 w := by
  have := range w
  simp only [Accurate,report,constant]
  grind

theorem constant_global : Global constant := by
  intro u v _
  rfl

theorem constant_stationary : Stationary constant := by
  constructor <;> intros <;> rfl

theorem free_stationary : Stationary freely := by
  constructor <;> intros <;> rfl

theorem three_stationary : Stationary three := by
  constructor <;> intros <;> rfl


theorem first_distinct (a b : Sym) (h : value [a] = value [b]) : a = b := by
  cases a <;> cases b <;> simp only [value,step] at h <;> grind

theorem one_lb [Subsingleton S] (g : UpTo m r 1) : 24 ≤ r := by
  have e := same (m:=m) (u:=[A]) (v:=[B]) rfl (Subsingleton.elim _ _)
  have a := (g [A] (by decide)).1
  have b := (g [B] (by decide)).2
  simp only [value,step] at a b
  grind

end P4

#print axioms P4.range
#print axioms P4.same
#print axioms P4.next
#print axioms P4.sep
#print axioms P4.pair
#print axioms P4.forced
#print axioms P4.collision
#print axioms P4.short
#print axioms P4.free_lb
#print axioms P4.reports_at_threshold
#print axioms P4.tie_lb_two
#print axioms P4.free_ub
#print axioms P4.bins
#print axioms P4.three_ub
#print axioms P4.three_tie
#print axioms P4.horizon_cases
#print axioms P4.horizon_ub
#print axioms P4.horizon_tie
#print axioms P4.no_drift
#print axioms P4.reached
#print axioms P4.clock_lb
#print axioms P4.clock_bins
#print axioms P4.clock_ub
#print axioms P4.clock_tie
#print axioms P4.iter_len
#print axioms P4.trapped
#print axioms P4.either_end
#print axioms P4.endpoint_reports
#print axioms P4.drift_high
#print axioms P4.drift_low
#print axioms P4.pinned_lb
#print axioms P4.global_lb
#print axioms P4.time_free
#print axioms P4.fixed_reset
#print axioms P4.stationary_lb
#print axioms P4.constant_ub
#print axioms P4.constant_global
#print axioms P4.constant_stationary
#print axioms P4.free_stationary
#print axioms P4.three_stationary
#print axioms P4.first_distinct
#print axioms P4.one_lb
