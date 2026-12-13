import Pricing
noncomputable section
namespace Recovery

variable {H A O W : Type}


variable [Fintype O]

def cert (h : H) : Tree H A O W → Script A O W → Prop
  | .endAt r, B => r.valid h (B [])
  | .ask r _ n, B => r.valid h (B []) ∧ ∀ a o, cert h (n a o) (child B a o)

def verifiable (S : Set H) (t : Tree H A O W) :=
  ∃ B, ∀ h ∈ S, cert h t B

theorem individual_proof (t : Tree H A O W) (h : H) : ∃ B, cert h t B := by
  induction t with
  | endAt r =>
    obtain ⟨w,p⟩ := r.possible h
    exact ⟨fun _ => w,p⟩
  | ask r l n ih =>
    obtain ⟨w,p⟩ := r.possible h
    choose B b using ih
    exact ⟨stitch w B,p,b⟩

variable [Fintype A]

def uniform (S : Set H) (t : Tree H A O W) :=
  ∀ h ∈ S, ∀ k ∈ S, label h t=label k t

theorem sound {S : Set H} {t : Tree H A O W} (w : fullWin S t) :
    uniform S t ∧ verifiable S t := by
  induction t with
  | endAt r =>
    obtain ⟨d,c,q⟩ := common_report _ (whole_local w)
    refine ⟨?_,fun _ => c,fun h b => (q h b).2⟩
    intro h u k v
    exact congrArg Label.endAt ((q h u).1.symm.trans (q k v).1)
  | ask r l n ih =>
    obtain ⟨d,c,q⟩ := common_report _ (whole_local w)
    have children := fun a o => ih a o (w.2 a o)
    choose B z using fun a o => (children a o).2
    refine ⟨?_,stitch c B,fun h b => ⟨(q h b).2,fun a o => z a o h b⟩⟩
    intro h u k v
    have sub (a : A) (o : O) := (children a o).1 h u k v
    have p : r.p h=r.p k := (q h u).1.symm.trans (q k v).1
    have y : cap r l n h=cap r l n k := funext (fun a =>
      local_threshold _ _ _ w.1 u v free a)
    have x : gate r l n h=gate r l n k := funext (fun a => funext (fun o =>
      gate_needed _ _ _ w.1 u v a o (free_equal (sub a o))))
    rw [label,label,p,y,x,show (fun a o => label h (n a o))=(fun a o => label k (n a o))
      from funext (fun a => funext (sub a))]

theorem complete {S : Set H} {t : Tree H A O W}
    (u : uniform S t) (v : verifiable S t) : fullWin S t := by
  induction t with
  | endAt r =>
    obtain ⟨B,z⟩ := v
    by_cases s : S.Nonempty
    · obtain ⟨h,p⟩ := s
      exact leaf_policy r (r.p h) (B []) (fun k q => Label.endAt.inj (u h p k q)) z
    exact leaf_policy r 0 (B []) (fun h p => False.elim (s ⟨h,p⟩)) z
  | ask r l n ih =>
    obtain ⟨B,z⟩ := v
    have c (a : A) (o : O) : fullWin S (n a o) := by
      refine ih a o ?_ ⟨child B a o,fun h p => (z h p).2 a o⟩
      intro h p k q
      have f := (Label.ask.inj (u h p k q)).2.2.2
      exact congrFun (congrFun f a) o
    refine ⟨?_,c⟩
    have e : ∃ d, ∀ h ∈ S, d=r.p h := by
      by_cases s : S.Nonempty
      · obtain ⟨h,p⟩ := s
        exact ⟨r.p h,fun k q => (Label.ask.inj (u h p k q)).1⟩
      exact ⟨0,fun h p => False.elim (s ⟨h,p⟩)⟩
    obtain ⟨d,f⟩ := e
    exact branch_policy r l n d (B []) f (fun h p => (z h p).1)
      (fun a o => whole_local (c a o)) (same_move _ _ _ u)

theorem sharing (S : Set H) (t : Tree H A O W) :
    fullWin S t ↔ uniform S t ∧ verifiable S t :=
  ⟨sound,fun p => complete p.1 p.2⟩

theorem attainable (h : H) (t : Tree H A O W) (P : Tariff A O) :
    ∃ π, wins h t P π := by
  obtain ⟨B,p⟩ := individual_proof t h
  have e : fullWin {h} t := complete (by simp [uniform]) ⟨B,by simpa⟩
  obtain ⟨π,z⟩ := whole_local e P
  exact ⟨π,z h rfl⟩

end Recovery

#print axioms Recovery.individual_proof
#print axioms Recovery.sound
#print axioms Recovery.complete
#print axioms Recovery.sharing
#print axioms Recovery.attainable
