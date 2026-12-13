import PrefixReplay
namespace Switching
open Rolling Bridge Beacon Window

variable {k r : Nat} {u : Word}

def currentX (k t : Nat) (p : Reg (3*k)) :=
  if t≤k then track (hard k) (replay k p t) else encode p

def burst (k r : Nat) : Writer (3*k) :=
  fun t p i =>
    if t<k then
      let a := write3 k (replay k p t) i
      if dist (initial (3*k)) p (3*k)+pc a≤r then store t a p else p
    else decode (3*k) (hard k (currentX k t p) i)

def readX (k : Nat) : Verdict (3*k) := fun t p => (currentX k t p).testBit 0
def reportX (k : Nat) : Report (3*k) := fun t p => prob (readX k t p)

theorem guarded (k r : Nat) (a : Legal 8 u) (l : u.length≤k) :
    fresh u.length (atW (burst k r) u) ∧
    charge (burst k r) [] u=dist (initial (3*k)) (atW (burst k r) u) (3*k) ∧
    charge (burst k r) [] u≤r := by
  induction u with
  | nil => exact ⟨init_fresh _ _,(dist_zero _ _).symm,Nat.zero_le _⟩
  | cons i w ih =>
    rw [List.length_cons] at l
    obtain ⟨x,y,z⟩ := ih a.1 (by omega)
    let p := atW (burst k r) w
    let j := write3 k (replay k p w.length) i
    have s : j<8 := three_in _ _ a.2
    have t : 3*(w.length+1)≤3*k := by omega
    have step : atW (burst k r) (i::w) =
        if dist (initial (3*k)) p (3*k)+pc j≤r then store w.length j p else p := by
      rw [atW];simp only [burst,show w.length<k by omega,↓reduceIte];rfl
    rw [charge,List.append_nil,List.append_nil,List.length_cons,step]
    change fresh w.length p at x
    by_cases q : dist (initial (3*k)) p (3*k)+pc j≤r
    · rw [ite_eq_left q,add_slot (init_fresh _ _) x t s,add_slot x x t s,
        dist_zero,Nat.zero_add,y]
      exact ⟨advance _ _ s,rfl,q⟩
    · rw [ite_eq_right q,dist_zero,Nat.add_zero]
      exact ⟨fun i h => x i (by omega),y,z⟩

theorem always_limited (k r : Nat) : Limit k (burst k r) r := by
  intro w h l
  exact (guarded k r h (Nat.le_of_eq l)).2.2

theorem no_abort (a : Legal 8 u) (l : u.length≤k) (s : fee k u≤r) :
    atW (burst k r) u=full k u := by
  induction u with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons] at l
    rw [fee] at s
    have t : w.length<k := by omega
    obtain ⟨e,_,y⟩ := honest_state k a.1 (by omega)
    rw [atW,ih a.1 (by omega) (by omega),full]
    simp only [burst,t,↓reduceIte,e,y,←show tariff k w i=pc (write3 k w i) by rfl,s]

theorem paid_exactly (a : Legal 8 u) (l : u.length≤k) (s : fee k u≤r) :
    charge (burst k r) [] u=fee k u := by
  rw [(guarded k r a l).2.1,no_abort a l s,(honest_state k a l).2.2]

end Switching

#print axioms Switching.guarded
#print axioms Switching.always_limited
#print axioms Switching.no_abort
#print axioms Switching.paid_exactly
