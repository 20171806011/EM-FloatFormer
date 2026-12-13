import Wake
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O]


def attachEnd (f : Desk H W → Tree H A O W) : Tree H A O W → Tree H A O W
  | .endAt r => f r
  | .ask r l n => .ask r l (fun a o => attachEnd f (n a o))

def interior : Tree H A O W → Prop
  | .endAt r => ∀ h, 0 < risk r h
  | .ask r _ n => (∀ h, 0 < risk r h) ∧ ∀ a o, interior (n a o)

def raw (h k : H) : Tree H A O W → Prop
  | .endAt r => r.p h=r.p k
  | .ask r l n => r.p h=r.p k ∧ (∀ a o, l.q h a o=l.q k a o) ∧
    ∀ a o, raw h k (n a o)

theorem sure {t : Tree H A O W} (p : interior t) (h : H) :
    0 < risk (desk t) h := by
  cases t with
  | endAt r => exact p h
  | ask r l n => exact p.1 h

variable [Fintype A]

structure Extension (f : Desk H W → Tree H A O W) : Prop where
  keeps : ∀ r, desk (f r)=r
  exactFree : ∀ r h, opt h (f r) free=0
  neutral : ∀ r h k, r.p h=r.p k → label h (f r)=label k (f r)

variable {f : Desk H W → Tree H A O W} (e : Extension f)
include e

theorem entry (t : Tree H A O W) : desk (attachEnd f t)=desk t := by
  cases t with
  | endAt r => exact e.keeps r
  | ask r l n => rfl

variable [Nonempty A]

theorem resolved (t : Tree H A O W) (h : H) : opt h (attachEnd f t) free=0 := by
  induction t with
  | endAt r => exact e.exactFree r h
  | ask r l n ih => exact solvable r l _ h ih

theorem all_visible (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)
    (p : interior (.ask r l n)) (h : H) (a : A) (o : O) :
    gate r l (fun u v => attachEnd f (n u v)) h a o=l.q h a o := by
  apply active _ _ _ _ (fun u v => resolved e (n u v) h) (p.1 h)
  rw [entry e]
  exact sure (p.2 a o) h

theorem complete_after {t : Tree H A O W} (p : interior t) (h k : H) :
    label h (attachEnd f t)=label k (attachEnd f t) ↔ raw h k t := by
  induction t with
  | endAt r =>
    change label h (f r)=label k (f r) ↔ r.p h=r.p k
    refine ⟨fun u => ?_,e.neutral r h k⟩
    have z := congrArg predict u
    rw [right_forecast,right_forecast,e.keeps] at z
    exact z
  | ask r l n ih =>
    rw [attachEnd,raw]
    constructor
    · intro u
      rw [label,label] at u
      obtain ⟨a,_,b,c⟩ := Label.ask.inj u
      refine ⟨a,?_,fun i j => (ih i j (p.2 i j)).mp (congrFun (congrFun c i) j)⟩
      intro i j
      rw [← all_visible e r l n p h,← all_visible e r l n p k,b]
    rintro ⟨a,b,c⟩
    exact assemble _ _ _ a b (fun i j => (ih i j (p.2 i j)).mpr (c i j))

end Recovery

#print axioms Recovery.sure
#print axioms Recovery.entry
#print axioms Recovery.resolved
#print axioms Recovery.all_visible
#print axioms Recovery.complete_after
