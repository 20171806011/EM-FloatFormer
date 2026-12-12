import SwitchLaw
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k g h R L : ℕ} {v : Route k}

def singles (k g h : ℕ) : Calendar k :=
  ⟨g,fun j G => j<h ∧ G.card=1⟩

theorem address_count (k : ℕ) : Fintype.card (Addr k)=2^k := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem single_access (k g h : ℕ) :
    available (singles k g h) ↔ 1≤min g h := by
  constructor
  · intro full
    obtain ⟨j,a,G,⟨b,_⟩,_⟩ := full (fun _ => false)
    change j<g at a
    omega
  intro pos i
  exact ⟨0,show 0<g by omega,{i},⟨by omega,card_singleton _⟩,mem_singleton_self _⟩

theorem single_floor (sel : selectable (singles k g h) v)
    (hit : ∀ i, sees (singles k g h) v i) :
    2^k≤min g h ∧ 2^k≤gates (singles k g h) v := by
  choose j m G e inside using hit
  have enabled (i : Addr k) : j i<min g h := lt_min (m i) (sel _ (m i) _ (e i)).1
  have one (i : Addr k) : G i={i} := by
    obtain ⟨z,eq⟩ := card_eq_one.mp (sel _ (m i) _ (e i)).2
    have a := inside i
    rw [eq,mem_singleton] at a
    rw [eq,a]
  have inject : Function.Injective j := by
    intro a b eq
    have c := e a
    rw [eq,e b,one a,one b] at c
    simpa using c.symm
  have sub : (univ.image j)⊆range (min g h) := by
    intro r a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact mem_range.mpr (enabled i)
  have count : (univ.image j).card=2^k := by
    rw [card_image_of_injective _ inject,card_univ,address_count]
  constructor
  · simpa only [count,card_range] using card_le_card sub
  have sub' : univ.image j⊆range g :=
    sub.trans (range_mono (min_le_left _ _))
  calc
    2^k = ∑ _t∈univ.image j,(1:ℕ) := by simp [count]
    _ = ∑ t∈univ.image j,charge (v t) := by
      apply sum_congr rfl
      intro r a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      rw [e i];rfl
    _ ≤ _ := sum_le_sum_of_subset sub'

noncomputable def enumerate (k : ℕ) : Route k := fun j =>
  if m : j<2^k then some {((Fintype.equivFinOfCardEq (address_count k)).symm ⟨j,m⟩)}
  else none

theorem enumerate_all (room : 2^k≤min g h) :
    selectable (singles k g h) (enumerate k) ∧
    (∀ i, sees (singles k g h) (enumerate k) i) ∧
    gates (singles k g h) (enumerate k)=2^k := by
  refine ⟨?_,?_,?_⟩
  · intro j _ G e
    by_cases m : j<2^k
    · simp [enumerate,m] at e
      rw [←e]
      exact ⟨by omega,card_singleton _⟩
    simp [enumerate,m] at e
  · intro i
    let f := Fintype.equivFinOfCardEq (address_count k)
    have a := (f i).isLt
    refine ⟨(f i).val,show (f i).val<g by omega,{i},?_,mem_singleton_self _⟩
    rw [enumerate,dite_eq_left a]
    exact congrArg (fun z => some ({z} : Gate k)) (f.symm_apply_apply i)
  have sub : (range g).filter (fun j => j<2^k)=range (2^k) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  calc
    _ = ∑ j∈range g,(if j<2^k then 1 else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases e : j<2^k <;> simp [enumerate,e,charge]
    _ = _ := by rw [sum_boole,sub,card_range,Nat.cast_id]

theorem single_install (k g h : ℕ) :
    Installable (singles k g h) ↔ 2^k≤min g h := by
  constructor
  · rintro ⟨v,sel,hit⟩
    exact (single_floor sel hit).1
  intro room
  obtain ⟨sel,hit,_⟩ := enumerate_all room
  exact ⟨enumerate k,sel,hit⟩

theorem single_cover (k g h R : ℕ) :
    Cover (singles k g h) R ↔ 2^k≤min g h ∧ k+2^k+1≤R := by
  constructor
  · rintro ⟨v,sel,hit,budget⟩
    obtain ⟨time,cost⟩ := single_floor sel hit
    exact ⟨time,by omega⟩
  rintro ⟨time,cost⟩
  obtain ⟨sel,hit,price⟩ := enumerate_all time
  exact ⟨enumerate k,sel,hit,by rw [price];exact cost⟩

#print axioms address_count
#print axioms single_access
#print axioms single_floor
#print axioms enumerate_all
#print axioms single_install
#print axioms single_cover
end Reveal.Acquire
