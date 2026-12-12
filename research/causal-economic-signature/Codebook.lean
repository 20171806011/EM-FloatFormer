import Sharing
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]


variable {M : Type}

def works (E : H → M) (t : Tree H A O W) :=
  ∀ m, fullWin {h | E h=m} t

theorem codebook (E : H → M) (t : Tree H A O W) :
    works E t ↔ ∃ (L : M → Label A O) (V : M → Script A O W),
      ∀ h, label h t=L (E h) ∧ cert h t (V (E h)) := by
  classical
  constructor
  · intro u
    have piece (m : M) : ∃ L V, ∀ h, E h=m → label h t=L ∧ cert h t V := by
      obtain ⟨f,B,d⟩ := sound (u m)
      by_cases b : ∃ h, E h=m
      · obtain ⟨h,p⟩ := b
        exact ⟨label h t,B,fun k q => ⟨f k q h p,d k q⟩⟩
      exact ⟨.endAt 0,B,fun h p => False.elim (b ⟨h,p⟩)⟩
    choose L V c using piece
    exact ⟨L,V,fun h => c (E h) h rfl⟩
  rintro ⟨L,V,q⟩ m
  apply complete
  · intro h a k b
    change E h=m at a
    change E k=m at b
    rw [(q h).1,(q k).1,a,b]
  refine ⟨V m,?_⟩
  intro h b
  rw [← show E h=m from b]
  exact (q h).2

theorem covering (t : Tree H A O W) :
    (∃ E : H → M, works E t) ↔
    ∃ (L : M → Label A O) (V : M → Script A O W),
      ∀ h, ∃ m, label h t=L m ∧ cert h t (V m) := by
  constructor
  · rintro ⟨E,w⟩
    obtain ⟨L,V,q⟩ := (codebook E t).mp w
    exact ⟨L,V,fun h => ⟨E h,q h⟩⟩
  rintro ⟨L,V,q⟩
  choose E z using q
  exact ⟨E,(codebook E t).mpr ⟨L,V,z⟩⟩

theorem graft (r : Desk H W) (l : Law H A O) {n m : A → O → Tree H A O W}
    (h : H) (u : ∀ a o, label h (n a o)=label h (m a o)) :
    label h (.ask r l n)=label h (.ask r l m) := by
  have f (a : A) (o : O) := same_opt (u a o) free
  have e : cap r l n h=cap r l m h := by
    funext a
    change max 0 (risk r h-∑ o,l.q h a o*opt h (n a o) free) =
      max 0 (risk r h-∑ o,l.q h a o*opt h (m a o) free)
    simp only [f]
  have g : gate r l n h=gate r l m h := by
    funext a o
    rw [gate,gate,e,← right_potential,← right_potential (m a o),u]
  rw [label,label,e,g,show (fun a o => label h (n a o))=(fun a o => label h (m a o))
    from funext (fun a => funext (u a))]

omit [Fintype A] in
theorem graft_proofs (r : Desk H W) (l : Law H A O) {n m : A → O → Tree H A O W}
    (h : H) (u : ∀ a o B, cert h (n a o) B ↔ cert h (m a o) B) (V : Script A O W) :
    cert h (.ask r l n) V ↔ cert h (.ask r l m) V := by
  simp only [cert,u]

end Recovery

#print axioms Recovery.codebook
#print axioms Recovery.covering
#print axioms Recovery.graft
#print axioms Recovery.graft_proofs
