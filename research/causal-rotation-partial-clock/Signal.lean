import Charges

/-! General data-independent public tag strings. Two different numbers
govern generation of the string and recovery of the write dates. -/
noncomputable section
namespace PhaseCost.Signal
open Finset

variable {A B M C : Type} {e : ℕ → ℕ} {T D F W U P : ℕ}
    {test : (ℕ → A) → B → Prop}

/-- e i is the visible tag on the (i+1)-st write. -/
def feed (m : Machine A B M) (e : ℕ → ℕ) (x : ℕ → A) : ℕ → M
  | 0 => m.start
  | i+1 => m.write (e i) (feed m e x i) (x i)

def Fit (test : (ℕ → A) → B → Prop) (T : ℕ) (e : ℕ → ℕ) (W : ℕ) :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ W ∧
    ∃ m : Machine A B M, ∀ x, test x (m.out (feed m e x T))

theorem periodic (test : (ℕ → A) → B → Prop) (T p W : ℕ) :
    Fit test T (fun i => (i+1)%p) W ↔ Fits test T p W := by
  have f (M : Type) (m : Machine A B M) (x : ℕ → A) (n : ℕ) :
      feed m (fun i => (i+1)%p) x n = run m p x n := by
    induction n with
    | zero => rfl
    | succ i ih => rw [feed,run,ih]
  simp only [Fit,Fits,f]

def occurrences (e : ℕ → ℕ) (T r : ℕ) := (range T).filter (fun i => e i = r)

def Frequency (e : ℕ → ℕ) (T F : ℕ) := ∀ r, (occurrences e T r).card ≤ F

theorem occurs (i : ℕ) (hi : i < T) : i ∈ occurrences e T (e i) :=
  mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩

structure Selector (F : ℕ) where
  start : Fin F
  write : ℕ → Fin F → Fin F
  index : ℕ → Fin F → ℕ

def cursor (s : Selector F) (e : ℕ → ℕ) : ℕ → Fin F
  | 0 => s.start
  | i+1 => s.write (e i) (cursor s e i)

/-- The index is zero-based, referring to the write *about to occur*. -/
def Recognizes (s : Selector F) (e : ℕ → ℕ) (T : ℕ) :=
  ∀ i, i < T → s.index (e i) (cursor s e i) = i

theorem exact_date_cost (hT : 0 < T) :
    (∃ s : Selector F, Recognizes s e T) ↔ Frequency e T F := by
  constructor
  · rintro ⟨s,h⟩ r
    have read (i : ↥(occurrences e T r)) : s.index r (cursor s e i) = i := by
      obtain ⟨hi,hr⟩ := mem_filter.mp i.property
      have hh := h _ (mem_range.mp hi)
      rwa [hr] at hh
    have inject : Function.Injective (fun i : ↥(occurrences e T r) => cursor s e i) := by
      intro i j ij
      apply Subtype.ext
      exact (read i).symm.trans ((congrArg (s.index r) ij).trans (read j))
    simpa using Fintype.card_le_of_injective _ inject
  · intro h
    have pos : 0 < F := (card_pos.mpr ⟨_,occurs 0 hT⟩).trans_le (h _)
    obtain ⟨code,decode,undo⟩ := name_codes (occurrences e T) h 0 pos
    let c := fun i => if i < T then code (e i) i else (⟨0,pos⟩ : Fin F)
    have pre (i : ℕ) (hi : i < T) : decode (e i) (c i) = i := by
      simp only [c,ite_eq_left hi,undo _ _ (occurs i hi)]
    let s : Selector F := ⟨c 0, fun r z => c (decode r z + 1), decode⟩
    have sim (i : ℕ) (hi : i ≤ T) : cursor s e i = c i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [cursor,ih (by omega)]
        exact congrArg (fun j => c (j+1)) (pre i hi)
    refine ⟨s,fun i hi => ?_⟩
    rw [sim i hi.le]
    exact pre i hi

def combine (s : Selector F) (m : Machine A B M) : Machine A B (Fin F × M) where
  start := (s.start,m.start)
  write r z a := (s.write r z.1,m.write (s.index r z.1 + 1) z.2 a)
  out z := m.out z.2

theorem upper (hT : 0 < T) (freq : Frequency e T F) (pub : Fits test T 0 P) :
    Fit test T e (F*P) := by
  obtain ⟨s,corr⟩ := (exact_date_cost hT).mpr freq
  obtain ⟨M,inst,card,m,ok⟩ := pub
  let _ : Fintype M := inst
  have size : Fintype.card (Fin F × M) ≤ F*P := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ card
  refine ⟨_,inferInstance,size,combine s m,?_⟩
  intro x
  have sim (n : ℕ) (hn : n ≤ T) :
      feed (combine s m) e x n = (cursor s e n,run m 0 x n) := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [feed,ih (by omega),run,cursor,Nat.mod_zero]
      simp only [combine,corr _ hn]
  rw [sim T le_rfl]
  exact ok x

def Generates (c : Clock C) (e : ℕ → ℕ) (T : ℕ) :=
  ∀ n, n < T → c.tag (c.next^[n] c.start) = e n

/-- The final T-D tags duplicate a substring starting strictly earlier.
The duplicate may overlap the original. The empty suffix is allowed. -/
def Echo (e : ℕ → ℕ) (T D : ℕ) :=
  D ≤ T ∧ ∃ i, i < D ∧ ∀ n, D+n < T → e (D+n) = e (i+n)

theorem echo_exists (hT : 0 < T) (e : ℕ → ℕ) : ∃ D, Echo e T D :=
  ⟨T,le_rfl,0,hT,fun n h => by omega⟩

def LeastEcho (e : ℕ → ℕ) (T D : ℕ) :=
  Echo e T D ∧ ∀ d, Echo e T d → D ≤ d

theorem least_echo_exists (hT : 0 < T) (e : ℕ → ℕ) : ∃ D, LeastEcho e T D := by
  classical
  have some := echo_exists hT e
  exact ⟨Nat.find some,Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem repeat_state (c : Clock C) {i j : ℕ}
    (same : c.next^[j] c.start = c.next^[i] c.start) (n : ℕ) :
    c.next^[j+n] c.start = c.next^[i+n] c.start := by
  rw [Nat.add_comm j,Nat.add_comm i,Function.iterate_add_apply,
    Function.iterate_add_apply c.next n i,same]

theorem necessary [Fintype C] (least : LeastEcho e T D)
    (c : Clock C) (g : Generates c e T) : D ≤ Fintype.card C := by
  have nt (i j : Fin D) (ij : i.val < j.val)
      (same : c.next^[j.val] c.start = c.next^[i.val] c.start) : False := by
    have h : Echo e T j.val := by
      refine ⟨j.isLt.le.trans least.1.1,i.val,ij,?_⟩
      intro n hn
      rw [← g (j.val+n) hn,← g (i.val+n) (by omega), repeat_state c same n]
    exact j.isLt.not_ge (least.2 _ h)
  have inj : Function.Injective (fun i : Fin D => c.next^[i.val] c.start) := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · exact False.elim (nt i j lt eq.symm)
    · exact Fin.ext same
    · exact False.elim (nt j i gt eq)
  simpa using Fintype.card_le_of_injective _ inj

theorem generator (h : Echo e T D) : ∃ c : Clock (Fin D), Generates c e T := by
  obtain ⟨_,i,hi,dup⟩ := h
  let c : Clock (Fin D) := ⟨⟨0,by omega⟩,
    fun s => if b : s.val+1 < D then ⟨s.val+1,b⟩ else ⟨i,hi⟩, fun s => e s.val⟩
  have path (n : ℕ) (hn : n < D) : (c.next^[n] c.start).val = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have ok : (c.next^[n] c.start).val+1 < D := by rw [ih (by omega)]; exact hn
      exact (congrArg Fin.val (show c.next (c.next^[n] c.start) =
        ⟨(c.next^[n] c.start).val+1,ok⟩ from dite_eq_left ok)).trans
        (congrArg Nat.succ (ih (by omega)))
  have loop : c.next^[D] c.start = c.next^[i] c.start := by
    have edge : c.next^[D] c.start = c.next (c.next^[D-1] c.start) := by
      rw [← Function.iterate_succ_apply' c.next (D-1) c.start,show (D-1).succ = D by omega]
    have no : ¬(c.next^[D-1] c.start).val+1 < D := by rw [path _ (by omega)]; omega
    rw [edge,show c.next (c.next^[D-1] c.start) = ⟨i,hi⟩ from dite_eq_right no]
    exact Fin.ext (path i hi).symm
  refine ⟨c,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases small : n < D
    · exact congrArg e (path n small)
    have hs : n = D+(n-D) := by omega
    rw [hs,repeat_state c loop (n-D),dup (n-D) (by omega)]
    exact ih _ (by omega) (by omega)

theorem lower (h : Echo e T D) (given : Fit test T e W) : Fits test T 1 (D*W) := by
  obtain ⟨c,g⟩ := generator h
  obtain ⟨M,inst,card,m,ok⟩ := given
  let _ : Fintype M := inst
  have combined : Fits test T 1 (Fintype.card (Fin D) * Fintype.card M) := by
    apply any_clock c m
    intro x
    have sim (i : ℕ) (hi : i ≤ T) : clocked c m x i = feed m e x i := by
      induction i with
      | zero => rfl
      | succ t ih => rw [clocked,feed,g _ hi,ih (by omega)]
    rw [sim T le_rfl]; exact ok x
  rw [Fintype.card_fin] at combined
  obtain ⟨N,i,b,a⟩ := combined
  exact ⟨N,i,b.trans (Nat.mul_le_mul_left _ card),a⟩

theorem product (hT : 0 < T) (seq : Echo e T D) (freq : Frequency e T F) :
    T ≤ D*F := by
  obtain ⟨c,g⟩ := generator seq
  obtain ⟨s,r⟩ := (exact_date_cost hT).mpr freq
  let code := fun i : Fin T => (c.next^[i.val] c.start, cursor s e i)
  let read := fun u : Fin D × Fin F => s.index (c.tag u.1) u.2
  have decode (i : Fin T) : read (code i) = i.val := by
    simp only [read,code,g _ i.isLt,r _ i.isLt]
  have inj : Function.Injective code := by
    intro i j eq
    exact Fin.ext ((decode i).symm.trans ((congrArg read eq).trans (decode j)))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective code inj

def Union (test : (ℕ → A) → B → Prop) (T : ℕ) (e : ℕ → ℕ) (W : ℕ) :=
  ∃ (M : Type) (m : Machine A B M) (V : Finset M),
    V.card ≤ W ∧ (∀ x i, i ≤ T → feed m e x i ∈ V) ∧
    ∀ x, test x (m.out (feed m e x T))

theorem union_fit (sample : A) : Union test T e W ↔ Fit test T e W := by
  constructor
  · rintro ⟨M,m,V,card,mem,ok⟩
    have positive := (card_pos.mpr ⟨_,mem (fun _ => sample) 0 (Nat.zero_le T)⟩).trans_le card
    obtain ⟨code,decode,undo⟩ := name_codes (fun _ => V) (fun _ => card) m.start positive
    let n : Machine A B (Fin W) :=
      ⟨code 0 m.start, fun r s a => code 0 (m.write r (decode 0 s) a),
        fun s => m.out (decode 0 s)⟩
    refine ⟨Fin W,inferInstance,(Fintype.card_fin W).le,n,?_⟩
    intro x
    have sim (i : ℕ) (hi : i ≤ T) : feed n e x i = code 0 (feed m e x i) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [feed,feed,ih (by omega)]
        simp only [n,undo 0 _ (mem x i (by omega))]
    rw [sim T le_rfl]
    dsimp only [n]
    rw [undo 0 _ (mem x T le_rfl)]
    exact ok x
  · rintro ⟨M,inst,card,m,ok⟩
    let _ : Fintype M := inst
    exact ⟨M,m,univ,by rwa [card_univ], fun _ _ _ => mem_univ _,ok⟩

theorem public_fit (h : Fit test T e W) : Fits test T 0 W := by
  obtain ⟨M,inst,card,m,ok⟩ := h
  let n : Machine A B M := ⟨m.start,fun i => m.write (e (i-1)),m.out⟩
  refine ⟨M,inst,card,n,?_⟩
  intro x
  have sim (i) : run n 0 x i = feed m e x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run,feed,Nat.mod_zero,ih]
      rfl
  rw [sim T]
  exact ok x

open PhaseCost.Rotation

theorem rotation_signal {q : ℕ} (hq : 0 < q) (rec : Angles.Record q θ)
    (seq : Echo e (2*q) D) (freq : Frequency e (2*q) F) :
    Union (experiment (2*q)) (2*q) e (F*width (2*q) 0) ∧
    ∀ W, Union (experiment (2*q)) (2*q) e W →
      width (2*q) 0 ≤ W ∧ (2*q)^5 < 2^96*(D*W) := by
  have pos : 0 < 2*q := by omega
  have pub := is_optimal pos 0
  refine ⟨(union_fit zero).mpr (upper pos freq pub.1),?_⟩
  intro W h
  have given := (union_fit zero).mp h
  exact ⟨pub.2 _ (public_fit given),charged_lower rec (finite_union (lower seq given))⟩

theorem periodic_echo {p : ℕ} (hT : 0 < T) (hp : 0 < p) :
    LeastEcho (fun i => (i+1)%p) T (min p T) := by
  refine ⟨⟨min_le_right _ _,0,by omega,?_⟩,?_⟩
  · intro n hn
    dsimp only
    rw [min_eq_left (show p ≤ T by omega),Nat.add_assoc,Nat.add_mod_left,zero_add]
  · rintro d ⟨_,i,hi,dup⟩
    by_contra! small
    have eq : d+1 ≡ i+1 [MOD p] := by simpa [Nat.ModEq] using dup 0 (by omega)
    have bad := (Nat.ModEq.add_right_cancel' 1 eq).eq_of_lt_of_lt
      (show d < p by omega) (show i < p by omega)
    omega

theorem periodic_frequency {p : ℕ} (hT : 0 < T) (hp : 0 < p) :
    Frequency (fun i => (i+1)%p) T F ↔ slots T p ≤ F := by
  constructor
  · intro freq
    have h := (product hT (periodic_echo hT hp).1 freq).trans
      (Nat.mul_le_mul_right _ (min_le_left p T))
    exact (Nat.div_lt_iff_lt_mul hp).mpr
      (show T-1 < F*p by rw [Nat.mul_comm]; omega)
  · intro cap
    have hf : 0 < F := (show 0 < slots T p from Nat.succ_pos _).trans_le cap
    let s : Selector F :=
      ⟨counter p hf 0,fun r q => advance hf q r,fun r q => p*q.val + previous p r⟩
    have seq (n) : cursor s (fun i => (i+1)%p) n = counter p hf n := by
      induction n with
      | zero => rfl
      | succ i ih => rw [cursor,ih]; exact advance_ok hf i
    apply (exact_date_cost hT).mp
    refine ⟨s,fun i hi => ?_⟩
    rw [seq]
    change p*((i/p)%F) + previous p ((i+1)%p) = i
    rw [Nat.mod_eq_of_lt ((before_last hi).trans_le cap),previous_phase hp,Nat.div_add_mod]

#print axioms periodic
#print axioms occurs
#print axioms exact_date_cost
#print axioms upper
#print axioms echo_exists
#print axioms least_echo_exists
#print axioms repeat_state
#print axioms necessary
#print axioms generator
#print axioms lower
#print axioms product
#print axioms union_fit
#print axioms public_fit
#print axioms rotation_signal
#print axioms periodic_echo
#print axioms periodic_frequency

end PhaseCost.Signal
