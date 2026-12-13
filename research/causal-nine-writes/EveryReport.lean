import MistakeUnits
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {w v u : Word} {a n : Nat}

theorem front_zero (sq : Bool) (h : Legal 8 u) (l : u.length=4) :
    addRat 4 (burstTimed 4 write offer (metric sq) 4 [] u)=0 := by
  have t (j : Nat) (g : j<4) : burstTimed 4 write offer (metric sq) 4 [] u j=(0:Rat) := by
    have e := (legal_split h (4-j)).2
    have s : (u.drop (4-j)).length≤3 := by rw [List.length_drop];omega
    simp only [burstTimed,seen,List.append_nil,(prefix_ok e s).2.2]
    have a (b : Bool) : metric sq (prob b) b=0 := by cases sq <;> cases b <;> decide +kernel
    exact a _
  rw [same_sum t];decide +kernel

theorem tick_paid (sq : Bool) (h : Legal 8 w) (l : w.length=3) (s : a<8) (t : Legal 8 v)
    (q : v.length=12) (b : n<12) :
    unitsPer sq*burstTimed 4 write offer (metric sq) 12 ((a::w)++[]) v n =
      (↑(chargeTick sq w a n):Rat) := by
  have e := (legal_split t (12-n)).2
  have r : (v.drop (12-n)).length=n := by rw [List.length_drop];omega
  by_cases z : n=0
  · subst n
    have drop : v.drop (12-0)=[] := List.drop_eq_nil_of_le (by omega)
    simp only [burstTimed, seen, List.append_nil,drop,List.nil_append, List.length_cons,l,
       show 3+1=4 by decide, cut_offer h l s, chargeTick, ite_true,cutMark]
    cases eq : sharedCell w a
    · simp only [Bool.false_eq_true,ite_false]
      rw [show (track (hard 4) (a::w)).testBit 0=lowX 4 (a::w) by rfl,rate_tick,
        Bool.xor_self]
      rfl
    · simp only [ite_true]
      exact midpoint_tick _ _
  · have g := difference h l s e (by omega)
    rw [r] at g
    simp only [burstTimed,seen,List.append_nil,after_offer h l s e (by omega),
      chargeTick,ite_eq_right z]
    rw [rate_tick]
    unfold lowX at g ⊢
    rw [g]

theorem rendered (sq : Bool) (h : Legal 8 w) (l : w.length=3) (s : a<8) (t : Legal 8 v)
    (q : v.length=12) :
    unitsPer sq * fullPair 4 write offer (metric sq) (a::w) v = (↑(invoice sq w a):Rat) := by
  rw [fullPair,front_zero (u:=a::w) sq ⟨h,s⟩ (by rw [List.length_cons,l]),Rat.zero_add,
    ←scaled_sum,←invoice_sum sq l s,←cast_sum]
  exact same_sum (fun _ i => tick_paid sq h l s t q i)

end Nine

#print axioms Nine.front_zero
#print axioms Nine.tick_paid
#print axioms Nine.rendered
