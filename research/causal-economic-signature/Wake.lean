import Population
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]


variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem value_full (h : H) (z : ∀ a o, opt h (n a o) free=0) (a : A) :
    amount r l n h free a=risk r h := by
  change risk r h - ∑ o,l.q h a o * opt h (n a o) free=_
  simp [z]

theorem cap_full (h : H) (z : ∀ a o, opt h (n a o) free=0) (a : A) :
    cap r l n h a=risk r h := by
  rw [cap,value_full _ _ _ _ z,max_eq_right (risk_pos _ _)]

theorem solvable [Nonempty A] (h : H) (z : ∀ a o, opt h (n a o) free=0) :
    opt h (.ask r l n) free=0 := by
  apply le_antisymm _ (opt_nonneg h _ _)
  rw [opt,desk,sub_nonpos,free_cap]
  let a := Classical.arbitrary A
  exact (cap_full r l n h z a).symm.le.trans (offer _ _)

theorem active (h : H) (z : ∀ a o, opt h (n a o) free=0)
    (v : 0 < risk r h) (a : A) (o : O) (w : 0 < risk (desk (n a o)) h) :
    gate r l n h a o=l.q h a o := by
  have p := z a o
  rw [opt,sub_eq_zero] at p
  rw [gate,ite_eq_left (And.intro (v.trans_eq (cap_full r l n h z a).symm) (w.trans_eq p))]

theorem assemble {h k : H} (p : r.p h=r.p k)
    (q : ∀ a o, l.q h a o=l.q k a o)
    (c : ∀ a o, label h (n a o)=label k (n a o)) :
    label h (.ask r l n)=label k (.ask r l n) := by
  have u : cap r l n h=cap r l n k := by
    funext a
    change max 0 (risk r h - ∑ o,l.q h a o * opt h (n a o) free) =
      max 0 (risk r k - ∑ o,l.q k a o * opt k (n a o) free)
    simp only [risk,p,q,fun a o => same_opt (c a o) free]
  have v : gate r l n h=gate r l n k := by
    funext a o
    rw [gate,gate,u,q,free_equal (c a o)]
  rw [label,label,p,u,v,show (fun a o => label h (n a o))=(fun a o => label k (n a o))
    from funext (fun a => funext (c a))]

end Recovery

#print axioms Recovery.value_full
#print axioms Recovery.cap_full
#print axioms Recovery.solvable
#print axioms Recovery.active
#print axioms Recovery.assemble
