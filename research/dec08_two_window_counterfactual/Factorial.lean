import Lean

abbrev World := Bool × Bool
def worlds : List World := [(false,false),(false,true),(true,false),(true,true)]
def edges (x : World) : List World := [(!x.1,x.2),(x.1,!x.2)]
def joint (f : World → World) : Nat := (worlds.filter (fun x => f x == x)).length
def strict (f : World → World) : Nat :=
  (worlds.flatMap (fun x => (edges x).filter (fun y => f x == x && f y == y))).length
def firstOnly (b : Bool) (x : World) : World := (x.1,b)
def props (f : World → World) : Prop := joint f = 4 ∧ strict f = 8

theorem physical_passes : props id := by unfold props; decide
theorem proxy_factual (x : World) : (fun _ : World => x) x = x := rfl
theorem constant_proxy (x : World) : joint (fun _ => x) = 1 ∧ strict (fun _ => x) = 0 := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide
theorem keep_only_first (b : Bool) : joint (firstOnly b) = 2 ∧ strict (firstOnly b) = 2 := by
  cases b <;> decide
theorem sham_stability_not_joint (x : World) :
    (∀ _y : World, (fun _ : World => x) _y = x) ∧ joint (fun _ => x) < 4 := by
  exact ⟨fun _ => rfl, by rw [(constant_proxy x).1]; decide⟩

#print axioms physical_passes
#print axioms proxy_factual
#print axioms constant_proxy
#print axioms keep_only_first
#print axioms sham_stability_not_joint

theorem any_first_observer (f : Bool → World) : joint (fun x => f x.1) ≤ 2 := by
  cases h0 : f false with
  | mk a b =>
    cases h1 : f true with
    | mk c d =>
      have hx : (fun x : World => f x.1) = (fun x => if x.1 then (c,d) else (a,b)) := by
        funext x
        rcases x with ⟨p,q⟩
        cases p <;> simp [h0,h1]
      rw [hx]
      cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms any_first_observer
