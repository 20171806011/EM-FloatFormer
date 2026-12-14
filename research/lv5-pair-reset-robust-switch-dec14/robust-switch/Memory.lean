import Operational

/-!
After commitment to one deterministic finite name, the task is revealed.
The required advantage over a fair guess may depend on the law; the
controller is not told that law. No reads are needed on a known bit.
-/
namespace RobustSwitch

structure Task (H : Type) where
  target : H → Bool
  modes : Law → Prop
  want : Law → Rat
  cap : Rat
  cap0 : 0 ≤ cap
  top : ∀ q, modes q → want q ≤ 1/2

def Need {H : Type} (j : Task H) := ¬ Packed j.modes j.cap j.want

def Works {H J L : Type} (jobs : J → Task H) (encode : H → L) :=
  ∃ policy : L → J → Script, (∀ l i, (policy l i).ok) ∧
    ∀ h i q, (jobs i).modes q →
      Q q (policy (encode h) i) ((jobs i).target h) ≤ (jobs i).cap ∧
      (jobs i).want q ≤ U q (policy (encode h) i) ((jobs i).target h)

def keep {H J : Type} (jobs : J → Task H) (h : H) (i : {i : J // Need (jobs i)}) :=
  (jobs i.val).target h

def idle (b : Bool) : Script := ⟨0,0,orient b 1,fun _ => askD 0 0 0,fun _ => askD 0 0 0⟩

theorem idle_ok (b : Bool) : (idle b).ok := by
  have h := askD_ok (m:=0) (h:=0) (u:=0) (by decide) (by unfold Box; grind)
  refine ⟨?_,fun _ => h, fun _ => h⟩
  cases b <;> simp [idle,Box,orient] <;> grind

theorem idle_value (q : Law) (b : Bool) :
    Q q (idle b) b = 0 ∧ U q (idle b) b = 1/2 := by
  cases b <;> simp [Q,U,row,idle,Branch.paid,askD,orient,shown] <;> grind

theorem keeps_all {H J L : Type} (jobs : J → Task H) (enc : H → L)
    (h : Works jobs enc) (x y : H) (hxy : enc x = enc y) : keep jobs x = keep jobs y := by
  obtain ⟨p,hp,hw⟩ := h
  funext i
  apply Classical.byContradiction
  unfold keep
  intro ne
  apply i.property
  apply (flow_iff _ _ _).mp
  refine ⟨p (enc y) i.val,hp _ _,?_⟩
  intro q hq b
  have both : b = (jobs i.val).target x ∨ b = (jobs i.val).target y := by
    cases b <;> cases a : (jobs i.val).target x <;>
      cases c : (jobs i.val).target y <;> grind
  rcases both with a|a
  · rw [a,←hxy]
    exact hw x i.val q hq
  · rw [a]
    exact hw y i.val q hq

theorem realize_all {H J L : Type} (jobs : J → Task H) (enc : H → L)
    (h : ∀ x y, enc x = enc y → keep jobs x = keep jobs y) : Works jobs enc := by
  classical
  let ans : L → J → Bool := fun l i =>
    decide (∃ x, enc x = l ∧ (jobs i).target x = true)
  have soft (i : J) (k : ¬Need (jobs i)) :
      Online (jobs i).modes (jobs i).cap (jobs i).want := by
    apply (flow_iff _ _ _).mpr
    exact Classical.byContradiction k
  let p : L → J → Script := fun l i =>
    if k : Need (jobs i) then idle (ans l i) else Classical.choose (soft i k)
  refine ⟨p,?_,?_⟩
  · intro l i
    dsimp [p]
    split
    · exact idle_ok _
    · rename_i hn
      exact (Classical.choose_spec (soft i hn)).1
  · intro x i q hq
    dsimp [p]
    split
    · rename_i hn
      have ha : (∃ y, enc y = enc x ∧ (jobs i).target y = true) ↔ (jobs i).target x = true := by
        constructor
        · rintro ⟨y,hy,h1⟩
          have he : (jobs i).target y = (jobs i).target x := congrFun (h y x hy) ⟨i,hn⟩
          exact he.symm.trans h1
        · intro v
          exact ⟨x,rfl,v⟩
      have eq : ans (enc x) i = (jobs i).target x := by simp [ans,ha]
      rw [eq,(idle_value _ _).1,(idle_value _ _).2]
      exact ⟨(jobs i).cap0,(jobs i).top q hq⟩
    · rename_i hn
      exact (Classical.choose_spec (soft i hn)).2 q hq _

theorem exact_names {H J L : Type} (jobs : J → Task H) (enc : H → L) :
    Works jobs enc ↔ ∀ x y, enc x = enc y → keep jobs x = keep jobs y :=
  ⟨keeps_all jobs enc,realize_all jobs enc⟩

theorem least_profile {H J : Type} (jobs : J → Task H) :
    Works jobs (keep jobs) := realize_all jobs _ (fun _ _ h => h)

theorem full_ref {H J : Type} (jobs : J → Task H) : Works jobs (fun x => x) := by
  refine ⟨fun x i => idle ((jobs i).target x),fun _ _ => idle_ok _,?_⟩
  intro x i q hq
  rw [(idle_value _ _).1,(idle_value _ _).2]
  exact ⟨(jobs i).cap0,(jobs i).top q hq⟩

end RobustSwitch
