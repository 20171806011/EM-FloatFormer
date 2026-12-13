import RatSums
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {k m n : Nat} {h : Word} {f g : Word → Rat}

theorem compare_words (q : ∀ u, Legal 8 u → u.length=n → f u≤g u) :
    weighed k h n f≤weighed k h n g := by
  apply less_sum
  intro i _
  obtain ⟨a,l⟩ := digits_ok (by decide :0<8) i n
  exact Rat.mul_le_mul_of_nonneg_left (q _ a l) Rat.natCast_nonneg

theorem match_words (q : ∀ u, Legal 8 u → u.length=n → f u=g u) :
    weighed k h n f=weighed k h n g := by
  apply same_sum
  intro i _
  obtain ⟨a,l⟩ := digits_ok (by decide :0<8) i n
  exact congrArg _ (q _ a l)

theorem rat_branch (k n : Nat) (h : Word) (f : Word → Rat) :
    weighed k h (n+1) f = weighed k h n
      (fun w => addRat 8 (fun i => (channel k (w++h) i:Rat)*f (i::w))) := by
  unfold weighed
  rw [Nat.pow_succ,Nat.mul_comm _ 8,radix_rat]
  apply same_sum
  intro i _
  rw [←scaled_sum]
  apply same_sum
  intro j l
  rw [appended_index i l,digits,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mul_add_div
      (by decide :0<8),Nat.div_eq_of_lt l,Nat.add_zero,Rat.natCast_mul,Rat.mul_assoc]

theorem empty_law (k : Nat) (u : Word) (f : Word → Rat) : weighed k u 0 f=f [] := by
  simp [weighed,actual,intensity,digits,addRat,Rat.zero_add,Rat.one_mul]

theorem split_law (k n j : Nat) (h : Word) (f : Word → Word → Rat) :
    weighed k h (n+j) (fun w => f (w.drop j) (w.take j)) =
      weighed k h n (fun u => weighed k (u++h) j (fun v => f u v)) := by
  induction j generalizing f with
  | zero => simp [empty_law]
  | succ j ih =>
    let G := fun u v : Word => addRat 8 (fun a => (channel k (v++(u++h)) a:Rat)*f u (a::v))
    rw [←Nat.add_assoc,rat_branch]
    have t : (fun w : Word => addRat 8 (fun a => (channel k (w++h) a:Rat)*
        f ((a::w).drop (j+1)) ((a::w).take (j+1)))) =
      (fun w : Word => G (w.drop j) (w.take j)) := by
      funext w
      simp only [G,←List.append_assoc,List.take_append_drop,List.drop_succ_cons,List.take_succ_cons]
    rw [t,ih G]
    apply match_words
    intro u _ _
    rw [rat_branch k j]

end Nine

#print axioms Nine.compare_words
#print axioms Nine.match_words
#print axioms Nine.rat_branch
#print axioms Nine.empty_law
#print axioms Nine.split_law
