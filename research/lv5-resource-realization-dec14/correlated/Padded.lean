import Portfolio

namespace Correlated
set_option maxHeartbeats 3000000

structure EdgeTable (V E : Type) where
  tail : E → V
  head : E → V
  endsDistinct : ∀ e, head e ≠ tail e
  noParallel : ∀ e f, e ≠ f → ∀ x y, x ≠ y →
    (x = head e ∨ x = tail e) → (y = head e ∨ y = tail e) →
    (x = head f ∨ x = tail f) → (y = head f ∨ y = tail f) → False

variable {V E L : Type} [DecidableEq V]

abbrev World (V E : Type) := V × (E → Bool)
def incident (G : EdgeTable V E) (e : E) (x : V) := x = G.head e ∨ x = G.tail e
def cell (G : EdgeTable V E) (e : E) (x : V) : Option V :=
  if x = G.head e ∨ x = G.tail e then none else some x
def read (G : EdgeTable V E) (e : E) (z : World V E) := (cell G e z.1,z.2 e)
def mark (G : EdgeTable V E) (e : E) (x : V) : Bool := decide (x = G.head e)
def value (G : EdgeTable V E) (e : E) (z : World V E) := z.2 e ^^ mark G e z.1
def padded (G : EdgeTable V E) : Lawful (World V E) E (Option V × Bool) Bool :=
  ⟨fun z e o => read G e z = o,value G⟩

theorem same_cell (G : EdgeTable V E) (e : E) (x y : V) :
    cell G e x = cell G e y ↔ x = y ∨ (incident G e x ∧ incident G e y) := by
  unfold cell incident
  by_cases a : x = G.head e ∨ x = G.tail e
  · by_cases b : y = G.head e ∨ y = G.tail e
    · simp [a,b]
    · have n : x ≠ y := by intro eq; apply b; simpa [←eq] using a
      simp [a,b,n]
  · by_cases b : y = G.head e ∨ y = G.tail e
    · have n : x ≠ y := by intro eq; apply a; simpa [eq] using b
      simp [a,b,n]
    · simp [a,b]

theorem different_marks (G : EdgeTable V E) (e : E) (x y : V)
    (h : x ≠ y) (a : incident G e x) (b : incident G e y) :
    mark G e x ≠ mark G e y := by
  rcases a with a|a <;> rcases b with b|b <;> subst x <;> subst y
  · exact False.elim (h rfl)
  · unfold mark
    simp [Ne.symm (G.endsDistinct e)]
  · unfold mark
    simp [Ne.symm (G.endsDistinct e)]
  · exact False.elim (h rfl)

theorem observational_conflict (G : EdgeTable V E) (x y : World V E) :
    Conflicts (padded G) x y ↔
      ∃ e, x.1 ≠ y.1 ∧ incident G e x.1 ∧ incident G e y.1 ∧ x.2 e = y.2 e := by
  constructor
  · rintro ⟨e,o,a,b,c⟩
    have eq : read G e x = read G e y := a.trans b.symm
    have b := Prod.mk.inj eq
    have h : x.1 ≠ y.1 := by
      intro h
      apply c
      change value G e x = value G e y
      unfold value
      rw [h,b.2]
    rcases (same_cell G e x.1 y.1).mp b.1 with t|t
    · exact False.elim (h t)
    · exact ⟨e,h,t.1,t.2,b.2⟩
  · rintro ⟨e,h,a,b,p⟩
    have eq : read G e x = read G e y := Prod.ext ((same_cell G e x.1 y.1).mpr (Or.inr ⟨a,b⟩)) p
    refine ⟨e,read G e x,rfl,eq.symm,?_⟩
    have neq := different_marks G e _ _ h a b
    change value G e x ≠ value G e y
    unfold value
    rw [p]
    cases y.2 e <;> simp_all

def Adjacent (G : EdgeTable V E) (x y : V) :=
  ∃ e, x ≠ y ∧ incident G e x ∧ incident G e y

def GraphPaint (G : EdgeTable V E) (U : V → Prop) (c : V → L) :=
  ∀ x y, U x → U y → Adjacent G x y → c x ≠ c y

theorem lifted_paint (G : EdgeTable V E) (U : V → Prop) (c : V → L)
    (h : GraphPaint G U c) :
    Paint (padded G) (fun x => U x.1) (fun x => c x.1) := by
  intro x y hx hy he
  obtain ⟨e,a,b,c,_⟩ := (observational_conflict G x y).mp he
  exact h _ _ hx hy ⟨e,a,b,c⟩

theorem fixed_tape_paint (G : EdgeTable V E) (tape : E → Bool)
    (U : V → Prop) (c : World V E → L)
    (h : Paint (padded G) (fun x => U x.1 ∧ x.2 = tape) c) :
    GraphPaint G U (fun x => c (x,tape)) := by
  intro x y hx hy he
  obtain ⟨e,a,b,d⟩ := he
  apply h (x,tape) (y,tape) ⟨hx,rfl⟩ ⟨hy,rfl⟩
  exact (observational_conflict G (x,tape) (y,tape)).mpr ⟨e,a,b,d,rfl⟩

theorem exact_labels_iff (G : EdgeTable V E) :
    (∃ (code : World V E → L) (dec : L → E → (Option V × Bool) → Bool),
      ∀ x, Good (padded G) code dec x) ↔
    ∃ color : V → L, GraphPaint G (fun _ => True) color := by
  constructor
  · rintro ⟨code,dec,hex⟩
    let b : E → Bool := fun _ => false
    refine ⟨fun x => code (x,b),fixed_tape_paint G b _ code ?_⟩
    intro x y _ _ e
    exact good_coloring (padded G) code dec x y (hex x) (hex y) e
  · rintro ⟨c,proper⟩
    obtain ⟨f,d,h⟩ := (portfolio_iff (L:=L) (padded G) (fun x => True) false).mpr
      ⟨fun x => c x.1,lifted_paint G (fun _ => True) c proper⟩
    exact ⟨f,d,fun x => h x trivial⟩

theorem two_reads (G : EdgeTable V E) (e f : E) (h : e ≠ f)
    (x y : World V E) (a : read G e x = read G e y) (b : read G f x = read G f y) :
    x.1 = y.1 := by
  have ae := congrArg Prod.fst a
  have be := congrArg Prod.fst b
  rcases (same_cell G e x.1 y.1).mp ae with a|a
  · exact a
  · rcases (same_cell G f x.1 y.1).mp be with b|b
    · exact b
    · exact Classical.byContradiction (fun ne => G.noParallel e f h _ _ ne a.1 a.2 b.1 b.2)

theorem paired_read_answer (G : EdgeTable V E) (e : E) (x y : World V E)
    (h : read G e x = read G e y) (q : value G e x = value G e y) : x.1 = y.1 := by
  apply Classical.byContradiction
  intro hh
  have a := congrArg Prod.fst h
  have b : x.2 e = y.2 e := congrArg Prod.snd h
  rcases (same_cell G e x.1 y.1).mp a with a|a
  · contradiction
  · have c := different_marks G e _ _ hh a.1 a.2
    unfold value at q
    rw [b] at q
    cases y.2 e <;> simp_all

def retape (G : EdgeTable V E) (J : E → Bool) (x y : V) (b : E → Bool) : E → Bool :=
  fun e => if J e then (b e ^^ mark G e x) ^^ mark G e y else b e

theorem retape_preserves_target (G : EdgeTable V E) (J : E → Bool) (x y : V)
    (b : E → Bool) (e : E) (h : J e = true) :
    value G e (y,retape G J x y b) = value G e (x,b) := by
  simp [value,retape,h]

theorem retape_involutive (G : EdgeTable V E) (J : E → Bool) (x y : V)
    (b : E → Bool) : retape G J y x (retape G J x y b) = b := by
  funext e
  cases h : J e <;> simp [retape,h]

theorem retape_preserves_read (G : EdgeTable V E) (J : E → Bool) (e : E)
    (x y : V) (b : E → Bool) (h : cell G e x = cell G e y)
    (k : J e = false) : read G e (x,b) = read G e (y,retape G J x y b) := by
  simp [read,retape,h,k]


def signatures (G : EdgeTable V E) (R J : E → Prop) (x y : World V E) :=
  (∀ e, R e → read G e x = read G e y) ∧ (∀ e, J e → value G e x = value G e y)

theorem signature_fixed_vertex (G : EdgeTable V E) (R J : E → Prop)
    (x y : World V E) (h : x.1=y.1) :
    signatures G R J x y ↔ ∀ e, R e ∨ J e → x.2 e = y.2 e := by
  constructor
  · rintro ⟨a,b⟩ e (r|j)
    · exact congrArg Prod.snd (a e r)
    · have q := b e j
      unfold value at q
      rw [h] at q
      cases mark G e y.1 <;> simp_all
  · intro k
    constructor
    · intro e r
      unfold read
      rw [h,k e (Or.inl r)]
    · intro e j
      unfold value
      rw [h,k e (Or.inr j)]

theorem signature_two_reads (G : EdgeTable V E) (R J : E → Prop)
    (e f : E) (r : R e) (s : R f) (ne : e ≠ f) (x y : World V E) :
    signatures G R J x y ↔ x.1=y.1 ∧ ∀ k, R k ∨ J k → x.2 k = y.2 k := by
  constructor
  · intro h
    have v := two_reads G e f ne x y (h.1 e r) (h.1 f s)
    exact ⟨v,(signature_fixed_vertex G R J x y v).mp h⟩
  · rintro ⟨v,p⟩; exact (signature_fixed_vertex G R J x y v).mpr p

theorem signature_paired (G : EdgeTable V E) (R J : E → Prop)
    (e : E) (r : R e) (j : J e) (x y : World V E) :
    signatures G R J x y ↔ x.1=y.1 ∧ ∀ k, R k ∨ J k → x.2 k = y.2 k := by
  constructor
  · intro h
    have v := paired_read_answer G e x y (h.1 e r) (h.2 e j)
    exact ⟨v,(signature_fixed_vertex G R J x y v).mp h⟩
  · rintro ⟨v,p⟩; exact (signature_fixed_vertex G R J x y v).mpr p

theorem all_targets (G : EdgeTable V E) (v : V) (q : E → Bool) :
    ∃ z : World V E, z.1=v ∧ ∀ e, value G e z = q e := by
  refine ⟨(v,fun e => q e ^^ mark G e v),rfl,?_⟩
  intro e
  simp [value]

theorem retape_lone_read_signature (G : EdgeTable V E) (J : E → Bool) (e : E)
    (x y : V) (t : E → Bool) (h : cell G e x = cell G e y) (k : J e = false) :
    signatures G (fun f => f=e) (fun f => J f = true) (x,t) (y,retape G J x y t) := by
  constructor
  · rintro f r; subst f; exact retape_preserves_read G J e x y t h k
  · exact fun f j => (retape_preserves_target G J x y t f j).symm

end Correlated
