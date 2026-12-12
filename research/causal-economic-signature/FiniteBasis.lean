import AuditPrices
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]


theorem tested {S : Set H} {t : Tree H A O W} (p : fullWin S t) :
    battery S t := by
  induction t with
  | endAt r => exact (whole_local p) _
  | ask r l n ih =>
    exact ⟨p.1 _,fun _ _ _ _ _ => ⟨p.1 _,fun _ => p.1 _⟩,fun a o => ih a o (p.2 a o)⟩

theorem certified {S : Set H} {t : Tree H A O W} (p : battery S t) :
    fullWin S t := by
  induction t with
  | endAt r =>
    obtain ⟨π,e⟩ := p
    have z (h : H) (u : h ∈ S) := mandated _ _ _ (e h u)
    exact leaf_policy r (π []).say (π []).send (fun h u => (z h u).1) (fun h u => (z h u).2)
  | ask r l n ih =>
    obtain ⟨⟨π,e⟩,q,b⟩ := p
    have s (h : H) (u : h ∈ S) := mandated _ _ _ (e h u)
    have f (a : A) (o : O) := sound (ih a o (b a o))
    apply complete
    · intro h x k y
      have childEq (a : A) (o : O) := (f a o).1 h x k y
      have u : r.p h=r.p k := (s h x).1.symm.trans (s k y).1
      have v : cap r l n h=cap r l n k := funext (fun a =>
        contrast r l n x y free a (q h x k y a).1)
      have w : gate r l n h=gate r l n k := funext (fun a => funext (fun o =>
        pulse r l n x y a o (congrFun v a) (free_equal (childEq a o)) ((q h x k y a).2 o)))
      rw [label,label,u,v,w,show (fun a o => label h (n a o))=(fun a o => label k (n a o))
        from funext (fun a => funext (childEq a))]
    choose B z using fun a o => (f a o).2
    exact ⟨stitch (π []).send B,fun h u => ⟨(s h u).2,fun a o => z a o h u⟩⟩

theorem finite_basis (S : Set H) (t : Tree H A O W) :
    fullWin S t ↔ battery S t := ⟨tested,certified⟩

end Recovery

#print axioms Recovery.tested
#print axioms Recovery.certified
#print axioms Recovery.finite_basis
