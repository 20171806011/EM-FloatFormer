import Std
namespace PilotThree

abbrev I := Fin 3
abbrev W := I → Bool
abbrev Out := I → Int

structure Shot where
  a : I → Nat
  neg : I → Bool

def cost (s : Shot) : Nat := s.a 0 + s.a 1 + s.a 2
def h (η : Nat) : Nat := 2*η+1
def fits (η : Nat) (x : Int) := -(η : Int) ≤ x ∧ x ≤ (η : Int)

def val (s : Shot) (w : W) (i : I) : Int :=
  if w i = s.neg i then -(s.a i : Int) else (s.a i : Int)
def obs (η : Nat) (s : Shot) (w : W) (y : Out) : Prop :=
  ∃ b : Int, ∀ i, fits η (y i-val s w i-b)
def flip (w : W) (i : I) : W := fun j => if j=i then !(w j) else w j

theorem indices (i : I) : i=0 ∨ i=1 ∨ i=2 := by
  have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hh with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem pair_cost (s : Shot) (i j : I) (ne : i ≠ j) : s.a i+s.a j ≤ cost s := by
  rcases indices i with hi | hi | hi <;> rcases indices j with hj | hj | hj <;>
    simp_all [cost] <;> omega

theorem three_cost (s : Shot) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    s.a i+s.a j+s.a k = cost s := by
  rcases indices i with hi | hi | hi <;> rcases indices j with hj | hj | hj <;>
    rcases indices k with hk | hk | hk <;> simp_all [cost] <;> omega

theorem amp_cost (s : Shot) (i : I) : s.a i ≤ cost s := by
  rcases indices i with hi | hi | hi <;> simp [cost,hi] <;> omega

theorem val_fits (s : Shot) (w : W) (i : I) : fits (s.a i) (val s w i) := by
  unfold val fits
  split <;> omega

theorem all_zero (η : Nat) (s : Shot) (hc : cost s < h η) (w : W) :
    obs η s w (fun _ => 0) := by
  have sep (i j : I) : val s w i - val s w j ≤ 2*(η : Int) := by
    by_cases eq : i=j
    · subst j; omega
    · have pc := pair_cost s i j eq
      have hr := (val_fits s w i).2
      have hl := (val_fits s w j).1
      unfold h at hc
      omega
  let m := max (val s w 0) (max (val s w 1) (val s w 2))
  refine ⟨(η : Int)-m,?_⟩
  intro i
  have lower : val s w i ≤ m := by
    rcases indices i with h | h | h <;> rw [h] <;> dsimp [m] <;> omega
  have z := sep 0 i
  have o := sep 1 i
  have t := sep 2 i
  unfold fits
  dsimp [m] at lower ⊢
  omega

theorem flip_ne (w : W) (i : I) : w ≠ flip w i := by
  intro eqq
  have e := congrFun eqq i
  cases hh : w i <;> simp [flip,hh] at e

theorem alias_flip (η : Nat) (s : Shot) (i : I) (w : W) (hc : s.a i < h η) :
    ∃ y, obs η s w y ∧ obs η s (flip w i) y := by
  let y : Out := fun j => if j=i then 0 else val s w j
  have ho : ∃ b : Int, fits η b ∧
      fits η (0-val s w i-b) ∧ fits η (0-val s (flip w i) i-(-b)) := by
    have hp := (val_fits s w i).2
    unfold h at hc
    by_cases e : w i = s.neg i
    · refine ⟨η,?_⟩
      have fn : (!w i) ≠ s.neg i := by rw [←e]; cases w i <;> decide
      simp [val,flip,e,fn,fits]
      omega
    · refine ⟨-(η : Int),?_⟩
      have fn : (!w i) = s.neg i := by cases hw : w i <;> cases hn : s.neg i <;> simp_all
      simp [val,flip,e,fn,fits]
      omega
  obtain ⟨b,bfit,e0,e1⟩ := ho
  refine ⟨y,⟨b,?_⟩,-b,?_⟩
  · intro j
    by_cases eq : j=i
    · simpa [y,eq] using e0
    · simp [y,eq,fits]
      obtain ⟨l,r⟩ := bfit
      omega
  · intro j
    by_cases eq : j=i
    · simpa [y,eq] using e1
    · simp [y,eq,flip,val,fits]
      obtain ⟨l,r⟩ := bfit
      omega

inductive Plan where
  | stop (w : W)
  | ask (s : Shot) (next : Out → Plan)

def good (η : Nat) : Plan → W → Nat → Prop
  | .stop out,w,_ => out=w
  | .ask s next,w,k => cost s ≤ k ∧ ∀ y, obs η s w y → good η (next y) w (k-cost s)

theorem pair_trap (η : Nat) (w : W) (i : I) (P : Plan) (k : Nat) (hk : k < h η) :
    ¬ (good η P w k ∧ good η P (flip w i) k) := by
  induction P generalizing k with
  | stop out => rintro ⟨h0,h1⟩; exact flip_ne w i (h0.symm.trans h1)
  | ask s next ih =>
    rintro ⟨⟨c,h0⟩,⟨_,h1⟩⟩
    have q := amp_cost s i
    obtain ⟨y,a0,a1⟩ := alias_flip η s i w (by omega)
    exact ih y _ (by omega) ⟨h0 y a0,h1 y a1⟩

/-- Two successive distinct-coordinate edges force strict cost of two single-bit thresholds. -/
theorem two_edge_trap (η : Nat) (w : W) (i j : I) (ij : i ≠ j) (P : Plan) (k : Nat)
    (hk : k < 2*h η) :
    ¬ (good η P w k ∧ good η P (flip w i) k ∧ good η P (flip (flip w i) j) k) := by
  induction P generalizing k with
  | stop out => rintro ⟨h0,h1,_⟩; exact flip_ne w i (h0.symm.trans h1)
  | ask s next ih =>
    rintro ⟨⟨c,h0⟩,⟨_,h1⟩,⟨_,h2⟩⟩
    by_cases weak : cost s < h η
    · apply ih (fun _ => 0) (k-cost s) (by omega)
      exact ⟨h0 _ (all_zero η s weak _),h1 _ (all_zero η s weak _),h2 _ (all_zero η s weak _)⟩
    · have left : k-cost s < h η := by omega
      by_cases iw : s.a i < h η
      · obtain ⟨y,a0,a1⟩ := alias_flip η s i w iw
        exact pair_trap η w i (next y) _ left ⟨h0 y a0,h1 y a1⟩
      · have pc := pair_cost s i j ij
        obtain ⟨y,a1,a2⟩ := alias_flip η s j (flip w i) (by omega)
        exact pair_trap η (flip w i) j (next y) _ left ⟨h1 y a1,h2 y a2⟩

def drop (η t : Nat) : Int := max 0 (2*(t : Int)-2*(η : Int))

theorem drop_bounds (η t : Nat) :
    0 ≤ drop η t ∧ 2*(t : Int)-drop η t ≤ 2*(η : Int) := by
  unfold drop
  omega

theorem drop_pair (η x y : Nat) (hx : x ≤ 2*η) (hy : y ≤ 2*η) (hs : x+y ≤ 3*η) :
    drop η x+drop η y ≤ 2*(η : Int) := by
  unfold drop
  omega

theorem center_three (η : Nat) (a b c : Int)
    (h1 : fits (2*η) (a-b)) (h2 : fits (2*η) (a-c)) (h3 : fits (2*η) (b-c)) :
    ∃ y : Int, fits η (y-a) ∧ fits η (y-b) ∧ fits η (y-c) := by
  refine ⟨max a (max b c) - (η : Int),?_⟩
  unfold fits at *
  omega

theorem three_world_collision (η : Nat) (s : Shot) (i j : I) (ij : i ≠ j)
    (hi : s.a i ≤ 2*η) (hj : s.a j ≤ 2*η) (hs : s.a i+s.a j ≤ 3*η) :
    ∃ y, obs η s s.neg y ∧ obs η s (flip s.neg i) y ∧ obs η s (flip (flip s.neg i) j) y := by
  let d := drop η (s.a i)
  let e := drop η (s.a j)
  obtain ⟨d0,d1⟩ := drop_bounds η (s.a i)
  obtain ⟨e0,e1⟩ := drop_bounds η (s.a j)
  have de := drop_pair η (s.a i) (s.a j) hi hj hs
  have point (k : I) :
      ∃ y : Int, fits η (y-val s s.neg k) ∧
        fits η (y-(val s (flip s.neg i) k-d)) ∧
        fits η (y-(val s (flip (flip s.neg i) j) k-d-e)) := by
    let a := val s s.neg k
    let b := val s (flip s.neg i) k-d
    let c := val s (flip (flip s.neg i) j) k-d-e
    apply center_three η a b c <;> unfold fits <;> dsimp [a,b,c,d,e]
    all_goals
      by_cases ik : k=i
      · subst k
        cases hsi : s.neg i <;> simp [val,flip,ij,hsi] <;> omega
      · by_cases jk : k=j
        · subst k
          cases hsj : s.neg j <;> simp [val,flip,ik,hsj] <;> omega
        · simp [val,flip,ik,jk]
          omega
  classical
  let y : Out := fun k => Classical.choose (point k)
  have hh (k : I) := Classical.choose_spec (point k)
  refine ⟨y,⟨0,?_⟩,⟨-d,?_⟩,-d-e,?_⟩
  · intro k
    simpa [y] using (hh k).1
  · intro k
    have h := (hh k).2.1
    unfold fits at h ⊢
    dsimp [y]
    omega
  · intro k
    have h := (hh k).2.2
    unfold fits at h ⊢
    dsimp [y]
    omega

theorem smaller_pair (η : Nat) (s : Shot) (hc : cost s < 2*h η) :
    ∃ i j : I, i≠j ∧ s.a i ≤ 2*η ∧ s.a j ≤ 2*η ∧ s.a i+s.a j ≤ 3*η := by
  have mk (i j k : I) (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (hi : s.a i ≤ s.a k) (hj : s.a j ≤ s.a k) :
      i≠j ∧ s.a i ≤ 2*η ∧ s.a j ≤ 2*η ∧ s.a i+s.a j ≤ 3*η := by
    have sum := three_cost s i j k ij ik jk
    unfold h at hc
    exact ⟨ij,by omega,by omega,by omega⟩
  by_cases h01 : s.a 0 ≤ s.a 1
  · by_cases h12 : s.a 1 ≤ s.a 2
    · exact ⟨0,1,mk 0 1 2 (by decide) (by decide) (by decide) (by omega) h12⟩
    · exact ⟨0,2,mk 0 2 1 (by decide) (by decide) (by decide) h01 (by omega)⟩
  · by_cases h02 : s.a 0 ≤ s.a 2
    · exact ⟨0,1,mk 0 1 2 (by decide) (by decide) (by decide) h02 (by omega)⟩
    · exact ⟨1,2,mk 1 2 0 (by decide) (by decide) (by decide) (by omega) (by omega)⟩

theorem some_small (η : Nat) (s : Shot) (hc : cost s < 3*h η) : ∃ i : I, s.a i < h η := by
  by_cases e0 : s.a 0 < h η
  · exact ⟨0,e0⟩
  by_cases e1 : s.a 1 < h η
  · exact ⟨1,e1⟩
  · exact ⟨2,by unfold cost at hc; omega⟩

theorem three_lower (η : Nat) (P : Plan) (k : Nat) (hk : k < 3*h η) :
    ¬ ∀ w, good η P w k := by
  induction P generalizing k with
  | stop out =>
    intro hw
    exact flip_ne out 0 (hw (flip out 0))
  | ask s next ih =>
    intro hw
    have c := (hw s.neg).1
    by_cases weak : cost s < h η
    · apply ih (fun _ => 0) (k-cost s) (by omega)
      intro w
      exact (hw w).2 _ (all_zero η s weak w)
    · by_cases mid : cost s < 2*h η
      · obtain ⟨i,j,ne,hi,hj,hs⟩ := smaller_pair η s mid
        obtain ⟨y,a0,a1,a2⟩ := three_world_collision η s i j ne hi hj hs
        exact two_edge_trap η s.neg i j ne (next y) _ (by omega)
          ⟨(hw s.neg).2 _ a0,(hw (flip s.neg i)).2 _ a1,(hw (flip (flip s.neg i) j)).2 _ a2⟩
      · obtain ⟨i,hi⟩ := some_small η s (by omega)
        obtain ⟨y,a0,a1⟩ := alias_flip η s i s.neg hi
        exact pair_trap η s.neg i (next y) _ (by omega)
          ⟨(hw s.neg).2 _ a0,(hw (flip s.neg i)).2 _ a1⟩

def axial (η : Nat) (i : I) : Shot :=
  ⟨fun j => if j=i then h η else 0,fun _ => false⟩

theorem axial_cost (η : Nat) (i : I) : cost (axial η i) = h η := by
  rcases indices i with hi | hi | hi <;> simp [cost,axial,hi] <;> decide +revert

theorem decode (η : Nat) (i j : I) (ij : i ≠ j) (w : W) (y : Out)
    (ho : obs η (axial η i) w y) : decide (0 < y i-y j) = w i := by
  obtain ⟨b,hr⟩ := ho
  have a := hr i
  have z := hr j
  have ji : j ≠ i := Ne.symm ij
  cases hw : w i <;>
    simp [fits,val,axial,h,hw,ji] at a z <;> simp [hw] <;> omega

def recovered (a b c : Bool) : W := fun i => if i=0 then a else if i=1 then b else c

def fixedThree (η : Nat) : Plan :=
  .ask (axial η 0) (fun y =>
    .ask (axial η 1) (fun z =>
      .ask (axial η 2) (fun u =>
        .stop (recovered (decide (0 < y 0 - y 1))
                         (decide (0 < z 1 - z 2))
                         (decide (0 < u 2 - u 0))))))

theorem three_upper (η : Nat) (w : W) (k : Nat) (hk : 3*h η ≤ k) :
    good η (fixedThree η) w k := by
  simp only [fixedThree,good,axial_cost]
  refine ⟨by omega,?_⟩
  intro y a
  refine ⟨by omega,?_⟩
  intro z b
  refine ⟨by omega,?_⟩
  intro u c
  rw [decode η 0 1 (by decide) w y a,decode η 1 2 (by decide) w z b,
      decode η 2 0 (by decide) w u c]
  funext i
  rcases indices i with hi | hi | hi <;> simp [recovered,hi] <;> decide +revert

theorem exact_three_integer_budget (η k : Nat) :
    (∃ P, ∀ w, good η P w k) ↔ 3*h η ≤ k := by
  constructor
  · rintro ⟨P,hP⟩
    apply Classical.byContradiction
    intro lower
    exact three_lower η P k (by omega) hP
  · intro upper
    exact ⟨fixedThree η,fun w => three_upper η w k upper⟩

end PilotThree

#print axioms PilotThree.indices
#print axioms PilotThree.pair_cost
#print axioms PilotThree.three_cost
#print axioms PilotThree.amp_cost
#print axioms PilotThree.val_fits
#print axioms PilotThree.all_zero
#print axioms PilotThree.flip_ne
#print axioms PilotThree.alias_flip
#print axioms PilotThree.pair_trap
#print axioms PilotThree.two_edge_trap
#print axioms PilotThree.drop_bounds
#print axioms PilotThree.drop_pair
#print axioms PilotThree.center_three
#print axioms PilotThree.three_world_collision
#print axioms PilotThree.smaller_pair
#print axioms PilotThree.some_small
#print axioms PilotThree.three_lower
#print axioms PilotThree.axial_cost
#print axioms PilotThree.decode
#print axioms PilotThree.three_upper
#print axioms PilotThree.exact_three_integer_budget
