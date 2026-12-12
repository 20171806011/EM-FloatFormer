import Margin
namespace Reset
open Finset
open scoped Classical

/-- d+1 scratch bits, n+d+1 board pairs. -/
abbrev Source (d n : ℕ) := (Fin d → Bool) × (Fin (n+1) → Bool)
abbrev Tag (d : ℕ) := (Fin d → Bool) × Bool
abbrev Rows (d n : ℕ) := Fin d ⊕ Fin (n+1)
abbrev Lamp (d n : ℕ) := Rows d n × Bool

variable {d n q w : ℕ}

def valueAt (x : Source d n) : Rows d n → Bool := Sum.elim x.1 x.2

def stored (x : Source d n) : Finset (Lamp d n) :=
  univ.image fun i => (i,valueAt x i)

def askLamp (d : ℕ) (v : Bool) (j : Fin (n+1)) : Lamp d n := (Sum.inr j,v)
def sites (d : ℕ) (v : Bool) (U : Finset (Fin (n+1))) := U.image (askLamp d v)

theorem stored_card (x : Source d n) : (stored x).card=d+(n+1) := by
  have inj : Function.Injective (fun i => (i,valueAt x i)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [stored,card_image_of_injective _ inj,card_univ,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin]

theorem stored_signal (x : Source d n) (j : Fin (n+1)) (v : Bool) :
    askLamp d v j∈stored x ↔ x.2 j=v := by
  rw [stored,mem_image]
  constructor
  · rintro ⟨i,_,h⟩
    have u : i=Sum.inr j := congrArg Prod.fst h
    subst i
    exact congrArg Prod.snd h
  exact fun h => ⟨Sum.inr j,mem_univ _,Prod.ext rfl h⟩

theorem ask_injective (d : ℕ) (v : Bool) :
    Function.Injective (askLamp (n:=n) d v) := by
  intro i j h
  have e : (Sum.inr i : Rows d n)=Sum.inr j := congrArg Prod.fst h
  exact Sum.inr.inj e

theorem site_count (d : ℕ) (v : Bool) (U : Finset (Fin (n+1))) :
    (sites d v U).card=U.card := card_image_of_injective _ (ask_injective _ _)

theorem site_member (d : ℕ) (v : Bool) (U : Finset (Fin (n+1))) (j : Fin (n+1)) :
    askLamp d v j∈sites d v U ↔ j∈U := by
  simp [sites,mem_image,Function.Injective.eq_iff (ask_injective d v)]

theorem split_count (x : Source d n) (v : Bool) :
    (sites d v univ ∩ stored x).card=(univ.filter fun i => x.2 i=v).card := by
  have e : sites d v univ ∩ stored x=sites d v (univ.filter fun i => x.2 i=v) := by
    ext a
    constructor
    · intro h
      obtain ⟨f,g⟩ := mem_inter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp f
      exact (site_member _ _ _ _).mpr (mem_filter.mpr ⟨mem_univ _,(stored_signal _ _ _).mp g⟩)
    intro h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact mem_inter.mpr ⟨(site_member _ _ _ _).mpr (mem_univ _),
      (stored_signal _ _ _).mpr (mem_filter.mp m).2⟩
  rw [e,site_count]

theorem read_limit (r : Readable (stored (d:=d) (n:=n)) (Tag d) q w) :
    2^n≤volume (min (d+(n+1)) w) (d+(n+1)) q := by
  have size : Fintype.card (Lamp d n)=d+(n+1)+(d+(n+1)) := by
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    omega
  have u := fixed_bound size stored_card r
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at u
  rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,←Nat.mul_assoc] at u
  exact Nat.le_of_mul_le_mul_left u (by exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))

theorem time_floor (r : Readable (stored (d:=d) (n:=n)) (Tag d) q w) : n≤q :=
  (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((read_limit r).trans (bit_bound _ _ _))

theorem short_money (r : Readable (stored (d:=d) (n:=n)) (Tag d) n w) : n≤w := by
  by_contra e
  exact (not_lt_of_ge (read_limit r)) (misses_all_hits (by omega) (by omega))

theorem long_money (r : Readable (stored (d:=d) (n:=n)) (Tag d) (n+1) w) : (n+1)/2≤w := by
  by_contra e
  have t := misses_middle (show n+1≤d+(n+1) by omega) (show w<(n+1)/2 by omega)
  rw [Nat.pow_succ] at t
  have u := read_limit r
  omega

#print axioms stored_card
#print axioms stored_signal
#print axioms ask_injective
#print axioms site_count
#print axioms site_member
#print axioms split_count
#print axioms read_limit
#print axioms time_floor
#print axioms short_money
#print axioms long_money
end Reset
