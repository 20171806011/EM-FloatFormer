import Revocation
noncomputable section
namespace Recovery

variable {H A O I G M : Type} [Fintype I] [Fintype O]


def sealed (b : ℕ) (f : H → I) : Tree H A O (ProofRule I) → Prop
  | .endAt r => ∀ h w, r.valid h w ↔ passes b (f h) w
  | .ask r _ n => (∀ h w, r.valid h w ↔ passes b (f h) w) ∧
    ∀ a o, sealed b f (n a o)

theorem seal_all {b : ℕ} {f : H → I} {t : Tree H A O (ProofRule I)}
    (p : sealed b f t) {h : H} {w : ProofRule I} (q : passes b (f h) w) :
    cert h t (fun _ => w) := by
  induction t with
  | endAt r => exact (p h w).mpr q
  | ask r l n ih => exact ⟨(p.1 h w).mpr q,fun a o => ih a o (p.2 a o)⟩

theorem seal_need {b : ℕ} {f : H → I} {t : Tree H A O (ProofRule I)}
    (p : sealed b f t) {h : H} {B : Script A O (ProofRule I)} (e : cert h t B) :
    passes b (f h) (B []) := by
  cases t with
  | endAt r => exact (p h _).mp e
  | ask r l n => exact (p.1 h _).mp e.1

variable [Fintype H] [DecidableEq I] [DecidableEq M]

def fits (b : ℕ) (f : H → I) (g : H → G) (E : H → M) :=
  (∀ h k, E h=E k → g h=g k) ∧ (∀ m, (omitted f E m).card ≤ b)

variable [Fintype A] [Nonempty I]

theorem aligned {b : ℕ} {f : H → I} {g : H → G}
    {t : Tree H A O (ProofRule I)} (p : sealed b f t)
    (u : ∀ h k, label h t=label k t ↔ g h=g k) (E : H → M) :
    works E t ↔ fits b f g E := by
  constructor
  · intro e
    refine ⟨fun h k q => (u h k).mp ((sound (e (E k))).1 h q k rfl),?_⟩
    intro m
    obtain ⟨B,d⟩ := (sound (e m)).2
    exact (fibre_rule f E m b).mp ⟨B [],fun h v => seal_need p (d h v)⟩
  rintro ⟨same,room⟩ m
  apply complete
  · exact fun h q k z => (u h k).mpr (same h k
      ((show E h=m from q).trans (show E k=m from z).symm))
  obtain ⟨w,q⟩ := (fibre_rule f E m b).mpr (room m)
  exact ⟨fun _ => w,fun h e => seal_all p (q h e)⟩

end Recovery

#print axioms Recovery.seal_all
#print axioms Recovery.seal_need
#print axioms Recovery.aligned
