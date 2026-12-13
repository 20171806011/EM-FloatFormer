import NineWriter
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {w v : Word} {a : Nat}

theorem snapshot (h : Legal 8 w) (l : w.length=3) (s : a<8) :
    let p := atW write (a::w)
    midpoint p=sharedCell w a ∧ remembered p=rep w a::w := by
  have g := (honest_state 4 h (by omega)).1
  rw [l] at g
  have e : replay 4 (atW write (a::w)) 3 = w := by
    rw [last_write h l]
    exact (replay_agrees (fun _ q => preserved _ _ q)).trans g
  have t : read3 3 (atW write (a::w))=tag w a := by
    rw [last_write h l,slot_recall _ (by decide) (last_facts l s).1]
  simp only [midpoint,remembered,e,t,sharedCell,rep,and_self]

theorem cut_offer (h : Legal 8 w) (l : w.length=3) (s : a<8) :
    offer 4 (atW write (a::w))=
      if sharedCell w a then 1/8 else prob (lowX 4 (a::w)) := by
  obtain ⟨m,r⟩ := snapshot h l s
  simp only [offer,m,true_and,getX,show ¬4<4 by decide,ite_false,ite_true,r]
  cases e : sharedCell w a
  · rw [(last_facts l s).2.2.2 e];rfl
  · rfl

theorem after_code (h : Legal 8 w) (l : w.length=3) (s : a<8) (c : Legal 8 v) :
    getX (v++a::w).length (atW write (v++a::w)) = track (hard 4) (v++rep w a::w) := by
  induction v with
  | nil =>
    simp only [List.nil_append,List.length_cons,l,getX,show ¬3+1<4 by decide,
      ite_false,ite_true,(snapshot h l s).2]
  | cons j v ih =>
    have t : 4≤(v++a::w).length := by rw [List.length_append,List.length_cons,l];omega
    have g : Legal 8 (j::(v++rep w a::w)) :=
      legal_cat c ⟨h,(last_facts l s).2.2.1⟩
    have z : track (hard 4) (j::(v++rep w a::w)) <2^12 :=
      legal_shift (show 0<3*4 by decide) (three_spaced (by decide :0<4)).bound g
    have q : atW write (j::(v++a::w))=decode 12 (track (hard 4) (j::(v++rep w a::w))) := by
      rw [atW]
      simp only [write,show ¬(v++a::w).length<3 by omega,show (v++a::w).length≠3 by omega,
        ite_false,ih c.1,track]
    rw [List.cons_append,List.cons_append,q,List.length_cons,getX,ite_eq_right (by omega),
      ite_eq_right (by omega),binary_decode z]

theorem after_offer (h : Legal 8 w) (l : w.length=3) (s : a<8) (c : Legal 8 v)
    (q : 0<v.length) :
    offer (v++a::w).length (atW write (v++a::w)) = prob (lowX 4 (v++rep w a::w)) := by
  have t : (v++a::w).length≠4 := by rw [List.length_append,List.length_cons,l];omega
  rw [offer,ite_eq_right (fun z => t z.1),after_code h l s c]
  rfl

end Nine

#print axioms Nine.snapshot
#print axioms Nine.cut_offer
#print axioms Nine.after_code
#print axioms Nine.after_offer
