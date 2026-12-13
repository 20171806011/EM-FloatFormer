import LastCell
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {u w : Word} {a : Nat}

def remembered (p : Reg 12) :=
  let w := replay 4 p 3
  firstOf (fee 4 w) (row11 w) (read3 3 p)::w

def midpoint (p : Reg 12) :=
  let w := replay 4 p 3
  uncertain (fee 4 w) (row11 w) (read3 3 p)

def getX (t : Nat) (p : Reg 12) :=
  if t<4 then track (hard 4) (replay 4 p t)
  else if t=4 then track (hard 4) (remembered p)
  else encode p

def offer : Report 12 := fun t p =>
  if t=4 ∧ midpoint p=true then 1/8 else prob ((getX t p).testBit 0)

def write : Writer 12 := fun t p i =>
  if t<3 then burst 4 12 t p i
  else if t=3 then store 3 (tag (replay 4 p 3) i) p
  else decode 12 (hard 4 (getX t p) i)

theorem early (l : u.length≤3) :
    atW write u = atW (burst 4 12) u ∧ charge write [] u=charge (burst 4 12) [] u := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    rw [List.length_cons] at l
    obtain ⟨p,q⟩ := ih (by omega)
    have z : atW write (i::w) = atW (burst 4 12) (i::w) := by
      rw [atW,atW,p]
      simp only [write,show w.length<3 by omega,ite_true]
    exact ⟨z,by rw [charge,charge,List.append_nil,List.append_nil,p,q,z]⟩

theorem prefix_ok (h : Legal 8 u) (l : u.length≤3) :
    atW write u=full 4 u ∧ charge write [] u=fee 4 u ∧
      offer u.length (atW write u)=prob (lowX 4 u) := by
  have t : u.length≤4 := by omega
  have r : fee 4 u≤12 := by have := fee_cap 4 u;omega
  obtain ⟨p,q⟩ := early l
  rw [p,q,no_abort h t r,paid_exactly h t r]
  simp only [offer,getX,show u.length≠4 by omega,show u.length<4 by omega,
    false_and,ite_false,ite_true,(honest_state 4 h t).1,lowX,and_self]

theorem last_write (h : Legal 8 w) (l : w.length=3) :
    atW write (a::w)=store 3 (tag w a) (full 4 w) := by
  rw [atW,(prefix_ok h (by omega)).1]
  have g := (honest_state 4 h (by omega)).1
  rw [l] at g
  simp only [l,write,show ¬3<3 by decide,ite_false,ite_true,g]

theorem legal_cost : Limit 4 write 9 := by
  intro u h l
  cases u with
  | nil => contradiction
  | cons i w =>
    rw [List.length_cons] at l
    have z := prefix_ok h.1 (by omega)
    have p := (honest_state 4 h.1 (by omega)).2.1
    rw [show w.length=3 by omega] at p
    obtain ⟨s,t,_⟩ := last_facts (w:=w) (by omega) h.2
    rw [charge,List.append_nil,List.append_nil,z.1,z.2.1,last_write h.1 (by omega),
        add_slot p p (by decide) s,dist_zero,Nat.zero_add]
    exact t

end Nine

#print axioms Nine.early
#print axioms Nine.prefix_ok
#print axioms Nine.last_write
#print axioms Nine.legal_cost
