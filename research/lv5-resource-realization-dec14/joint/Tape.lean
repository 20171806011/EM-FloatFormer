import Std
/- Finite linear core of the revelation-tape interface.
   Integer coefficients = cleared rational units, not a rounded entropy oracle.
   See PROOF.md for the real/probability and codebook bridges. -/
namespace Tape
set_option maxHeartbeats 1600000

abbrev Fee (I : Type) := I → Int
abbrev View (I : Type) := List I → Int
abbrev Stair (I : Type) := List (List I × Int)
variable {I : Type}

def bill (v : Fee I) (s : List I) : Int := (s.map v).sum

theorem bill_cons (v : Fee I) (i : I) (s : List I) :
    bill v (i::s) = v i + bill v s := by simp [bill]

theorem bill_zero (s : List I) : bill (fun _ => 0) s = 0 := by
  induction s with
  | nil => simp [bill]
  | cons i s ih => rw [bill_cons,ih];omega

theorem bill_add (f g : Fee I) (s : List I) :
    bill (fun i => f i + g i) s = bill f s + bill g s := by
  induction s with
  | nil => simp [bill]
  | cons i s ih => rw [bill_cons,ih,bill_cons,bill_cons];omega

theorem bill_sub (f g : Fee I) (s : List I) :
    bill (fun i => f i - g i) s = bill f s - bill g s := by
  induction s with
  | nil => simp [bill]
  | cons i s ih => rw [bill_cons,ih,bill_cons,bill_cons];omega

theorem bill_scale (a : Int) (f : Fee I) (s : List I) :
    bill (fun i => a * f i) s = a * bill f s := by
  induction s with
  | nil => simp [bill]
  | cons i s ih => rw [bill_cons,ih,bill_cons,Int.mul_add]

theorem bill_mono (f g : Fee I) (s : List I) (h : ∀ i, f i ≤ g i) :
    bill f s ≤ bill g s := by
  induction s with
  | nil => simp [bill]
  | cons i s ih => rw [bill_cons,bill_cons]; exact Int.add_le_add (h i) ih

theorem bill_const (a : Int) (s : List I) :
    bill (fun _ => a) s = (s.length:Int)*a := by
  induction s with
  | nil => simp [bill]
  | cons i s ih => rw [bill_cons,ih,List.length_cons];grind

/-- One revelation step. lhs is current joint uncertainty by subset, rhs
    is its residual; v is the expected entropy purchased per address. -/
structure Tick (all : List I) (lhs rhs : View I) (v : Fee I) : Prop where
  pos : ∀ i, 0 ≤ v i
  localBound : ∀ s : List I, s.Nodup → bill v s ≤ lhs s - rhs s
  globalId : bill v all = lhs all - rhs all

/-- Concatenations, not assumed to preserve any fixed coordinate order. -/
inductive Chain (all : List I) : View I → View I → List (Fee I) → Prop
  | done (a) : Chain all a a []
  | more {a b c v vs} : Tick all a b v → Chain all b c vs →
      Chain all a c (v::vs)

def charge (vs : List (Fee I)) : Fee I := fun i => (vs.map (fun v => v i)).sum

theorem charge_nil : charge ([]:List (Fee I)) = fun _ => 0 := by
  funext i; simp [charge]

theorem charge_cons (v : Fee I) (vs : List (Fee I)) :
    charge (v::vs) = fun i => v i + charge vs i := by
  funext i; simp [charge]

theorem charge_append (xs ys : List (Fee I)) :
    charge (xs++ys) = fun i => charge xs i + charge ys i := by
  funext i; simp [charge]

theorem tick_chain {all : List I} {a b : View I} {vs : List (Fee I)}
    (h : Chain all a b vs) : Tick all a b (charge vs) := by
  induction h with
  | done a =>
    rw [charge_nil]
    exact ⟨fun i => by omega, fun s _ => by rw [bill_zero];omega, by rw [bill_zero];omega⟩
  | more h _ ih =>
    rw [charge_cons]
    refine ⟨fun i => Int.add_nonneg (h.pos i) (ih.pos i),?_,?_⟩
    · intro s hs
      have h1 := h.localBound s hs
      have h2 := ih.localBound s hs
      rw [bill_add];omega
    · rw [bill_add,h.globalId,ih.globalId];omega

def inventory (unit : Int) (vs : List (Fee I)) : Fee I :=
  fun i => unit - charge vs i

theorem room {all : List I} {a : View I} {vs : List (Fee I)} {unit capacity : Int}
    (h : Chain all a (fun _ => 0) vs) (hm : (all.length:Int)*unit - capacity ≤ a all)
    (hu : ∀ i, a [i] ≤ unit) :
    bill (inventory unit vs) all ≤ capacity ∧
      ∀ i, 0 ≤ inventory unit vs i ∧ inventory unit vs i ≤ unit := by
  have ht := tick_chain h
  constructor
  · unfold inventory
    rw [bill_sub,bill_const,ht.globalId];omega
  · intro i
    have hp := ht.pos i
    have hr := ht.localBound [i] (by simp)
    simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hr
    have hi := hu i
    unfold inventory;omega

theorem start_empty {all : List I} {a : View I} {vs : List (Fee I)} {unit : Int}
    (h : Chain all a (fun _ => 0) vs)
    (hm : (all.length:Int)*unit ≤ a all)
    (hu : ∀ i, a [i] ≤ unit)
    (i : I) (hi : i ∈ all) : inventory unit vs i = 0 := by
  have hh := room (capacity:=0) h (by simpa using hm) hu
  by_cases he : inventory unit vs i = 0
  · exact he
  have hpos := (hh.2 i).1
  have gr : ∀ s : List I, i ∈ s → 0 < bill (inventory unit vs) s := by
    intro s hs
    induction s with
    | nil => simp at hs
    | cons j s ih =>
      rw [bill_cons]
      have hj := (hh.2 j).1
      have hn := bill_mono (fun _ => 0) (inventory unit vs) s (fun t => (hh.2 t).1)
      rw [bill_zero] at hn
      rcases List.mem_cons.mp hs with e|e
      · subst j;omega
      · have := ih e;omega
  have := gr all hi
  have := hh.1
  omega

inductive Refines : List (Fee I) → List (Fee I) → Prop
  | nil : Refines [] []
  | cons {x y : Fee I} {xs ys : List (Fee I)} (h : ∀ i, x i ≤ y i)
      (g : Refines xs ys) : Refines (x::xs) (y::ys)

theorem shrink {xs ys : List (Fee I)}
    (h : Refines xs ys) (i : I) :
    charge xs i ≤ charge ys i := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [charge_cons,charge_cons]
    exact Int.add_le_add (h i) ih

theorem step {now oldTail next : List (Fee I)} {z : Fee I}
    (h : Refines oldTail next)
    (hr : ∀ i, charge now i ≤ z i) (unit : Int) (i : I) :
    inventory unit next i ≤ inventory unit (now++oldTail) i + z i := by
  have hs := shrink h i
  have hh := hr i
  unfold inventory
  simp only [charge_append]
  omega

def area (h : View I) : Stair I → Int
  | [] => 0
  | (s,k)::tail => k*h s + area h tail

theorem support {all : List I} {a : View I} {vs : List (Fee I)}
    (h : Chain all a (fun _ => 0) vs) (p : Stair I)
    (hp : ∀ x ∈ p, x.1.Nodup ∧ 0 ≤ x.2) :
    area (bill (charge vs)) p ≤ area a p := by
  induction p with
  | nil => simp [area]
  | cons x p ih =>
    obtain ⟨s,k⟩ := x
    obtain ⟨hs,hk⟩ := hp (s,k) (by simp)
    have hc := (tick_chain h).localBound s hs
    simp only [Int.sub_zero] at hc
    rw [area,area]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left hc hk)
      (ih (fun x hx => hp x (by simp [hx])))

structure Event (I : Type) where
  label : I
  mass : Int
  drop : View I
  nn : 0 ≤ mass
  loss_nn : ∀ s, 0 ≤ drop s
  exact_inside : ∀ s, label ∈ s → drop s = mass

variable [DecidableEq I]

def debit (e : Event I) (i : I) : Int := if e.label=i then e.mass else 0

theorem debit_out (e : Event I) (s : List I) (ho : e.label ∉ s) :
    bill (debit e) s = 0 := by
  induction s with
  | nil => simp [bill]
  | cons i s ih =>
    simp only [List.mem_cons,not_or] at ho
    rw [bill_cons,ih ho.2];simp [debit,ho.1]

theorem debit_in (e : Event I) (s : List I) (hs : s.Nodup) (hi : e.label ∈ s) :
    bill (debit e) s = e.mass := by
  induction s with
  | nil => simp at hi
  | cons i s ih =>
    rw [bill_cons]
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    by_cases he : e.label=i
    · rw [debit_out e s (by rwa [he])]
      simp [debit,he]
    · rw [ih ht ((List.mem_cons.mp hi).resolve_left he)]
      simp [debit,he]

theorem atoms (all : List I) (ha : all.Nodup) (hc : ∀ i, i ∈ all)
    (lhs rhs : View I) (es : List (Event I))
    (h : ∀ s, lhs s - rhs s = (es.map (fun e => e.drop s)).sum) :
    Tick all lhs rhs (charge (es.map debit)) := by
  have hp : ∀ i, 0 ≤ charge (es.map debit) i := by
    intro i
    clear h
    induction es with
    | nil => simp [charge]
    | cons e es ih =>
      rw [List.map_cons,charge_cons]
      simp only
      apply Int.add_nonneg
      · unfold debit;split;exact e.nn;omega
      · exact ih
  refine ⟨hp,?_,?_⟩
  · intro s hs;rw [h s]
    clear hp h
    induction es with
    | nil => simp [charge_nil,bill_zero]
    | cons e es ih =>
      rw [List.map_cons,charge_cons,bill_add,List.map_cons,List.sum_cons]
      refine Int.add_le_add ?_ ih
      by_cases hi : e.label∈s
      · rw [debit_in e s hs hi,e.exact_inside s hi]
        exact Int.le_refl _
      · rw [debit_out e s hi];exact e.loss_nn s
  · rw [h all]
    clear hp h
    induction es with
    | nil => simp [charge_nil,bill_zero]
    | cons e es ih =>
      rw [List.map_cons,charge_cons,bill_add,List.map_cons,List.sum_cons,
          debit_in e all ha (hc _),e.exact_inside all (hc _),ih]

end Tape
