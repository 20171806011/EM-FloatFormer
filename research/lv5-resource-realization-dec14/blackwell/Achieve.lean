import Channel
/-! One fixed simulator and a resource-level characterization. -/
namespace Reset
set_option maxHeartbeats 3000000

def marginal (d : Out) (i : Nat) := d i true + d i false
def valid (is : List Nat) (w a : V) :=
  sumR is w = 1 ∧ ∀ i ∈ is, 0 ≤ a i ∧ a i ≤ w i

def mass (is : List Nat) (rs : List Port) :=
  (rs.map (fun r => sumR is (marginal r.left))).sum

def legal (is : List Nat) (rs : List Port) :=
  mass is rs = 1 ∧ ∀ r ∈ rs,
    (∀ x, 0 ≤ r.encode x ∧ r.encode x ≤ 1) ∧
    sumR is (marginal r.left) = sumR is (marginal r.right) ∧
    (∀ i ∈ is, ∀ b, 0 ≤ r.left i b ∧ 0 ≤ r.right i b)

def atten (a : V) (ks : List Nat) : V := fun i => if i ∈ ks then a i else 0
def owner (ks : List Nat) (d i : Nat) := if i ∈ ks then i else d
def piece (w a : V) (ks : List Nat) (d j : Nat) (z : Bool) : Out :=
  fun i b => if owner ks d i = j then ideal w (atten a ks) (fun _ => z) i b else 0
def makePort (w a : V) (ks : List Nat) (d j : Nat) : Port :=
  ⟨fun x => if x j then 1 else 0,piece w a ks d j false,piece w a ks d j true⟩

theorem marginal_ideal (w a : V) (x : X) (i : Nat) :
    marginal (ideal w a x) i = w i := by
  simp [marginal,ideal]; grind

theorem piece_mass (w a : V) (ks : List Nat) (d j : Nat) (z : Bool) (i : Nat) :
    marginal (piece w a ks d j z) i = if owner ks d i = j then w i else 0 := by
  by_cases h : owner ks d i = j
  · unfold marginal piece
    simp only [h,ite_true]; exact marginal_ideal _ _ _ _
  · simp [marginal,piece,h,Rat.add_zero]

theorem piece_pos (w a : V) (ks : List Nat) (d j : Nat) (z : Bool)
    (i : Nat) (h : 0 ≤ a i ∧ a i ≤ w i) (b : Bool) :
    0 ≤ piece w a ks d j z i b := by
  simp only [piece,ideal,signed,atten]
  grind

theorem owner_value (w a : V) (ks : List Nat) (d j : Nat) (x : X) (i : Nat) (b : Bool) :
    (makePort w a ks d j).run x i b =
      if owner ks d i = j then ideal w (atten a ks) x i b else 0 := by
  have hz : (makePort w a ks d j).run x i b = piece w a ks d j (x j) i b := by
    simp only [Port.run,makePort]
    cases x j <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> grind
  rw [hz,piece]
  by_cases h : owner ks d i = j
  · simp only [h,ite_true]
    by_cases hk : i ∈ ks
    · have h' : i = j := by simpa [owner,hk] using h
      rw [← h']; rfl
    · simp [ideal,atten,signed,hk]
  · simp [h]

theorem implement (w a : V) (ks js : List Nat) (d : Nat) (hn : js.Nodup)
    (x : X) (i : Nat) (b : Bool) :
    sim (js.map (makePort w a ks d)) x i b =
      if owner ks d i ∈ js then ideal w (atten a ks) x i b else 0 := by
  induction js with
  | nil => simp [sim]
  | cons j js ih =>
    simp only [List.map_cons,sim,ih (List.nodup_cons.mp hn).2,owner_value,List.mem_cons]
    have h := (List.nodup_cons.mp hn).1
    by_cases he : owner ks d i = j
    · simp [he,h,Rat.add_zero]
    · simp [he,Rat.zero_add]

theorem mass_sim (is : List Nat) (rs : List Port) (x : X)
    (he : ∀ r ∈ rs, ∀ i ∈ is, marginal r.left i = marginal r.right i) :
    mass is rs = sumR is (marginal (sim rs x)) := by
  have xzero : sumR is (marginal (sim [] x)) = 0 := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [sumR,List.map_cons,List.sum_cons,marginal,sim,Rat.add_zero] at *
      grind
  induction rs with
  | nil => exact xzero.symm
  | cons r rs ih =>
    have hr := he r (by simp)
    have hm := ih (fun l h => he l (by simp [h]))
    change _ + mass is rs = _
    rw [hm]
    clear xzero he hm ih
    induction is with
    | nil => simp [sumR,Rat.add_zero]
    | cons i is ih =>
      have hi := hr i (by simp)
      have ih' := ih (fun k hk => hr k (by simp [hk]))
      have ho : marginal (sim (r::rs) x) i = marginal r.left i + marginal (sim rs x) i := by
        simp only [marginal,sim,Port.run] at hi ⊢; grind
      simp only [sumR,List.map_cons,List.sum_cons] at ih' ⊢
      rw [ho]; grind

theorem implementation (is ks : List Nat) (w a : V) (hv : valid is w a)
    (hk : ks.Nodup) (r : Nat) (hr : 0 < r) (hkr : ks.length ≤ r) :
    ∃ rs : List Port, legal is rs ∧ rs.length ≤ r ∧
      ∀ x, sim rs x = ideal w (atten a ks) x := by
  obtain ⟨js,d,hj,hjr,ho⟩ : ∃ (js : List Nat) (d : Nat),
      js.Nodup ∧ js.length ≤ r ∧ ∀ i, owner ks d i ∈ js := by
    cases ks with
    | nil => exact ⟨[0],0,by simp,by simp;omega,by simp [owner]⟩
    | cons j js =>
      refine ⟨j::js,j,hk,hkr,?_⟩
      intro i; unfold owner; split
      · assumption
      · simp
  let rs := js.map (makePort w a ks d)
  have he : ∀ x, sim rs x = ideal w (atten a ks) x := by
    intro x
    funext i b
    unfold rs
    rw [implement w a ks js d hj x i b,ite_eq_left (ho i)]
  have hm : ∀ l ∈ rs, ∀ i ∈ is, marginal l.left i = marginal l.right i := by
    intro l hl i _
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    simp [makePort,piece_mass]
  refine ⟨rs,⟨?_,?_⟩, by simpa [rs] using hjr,he⟩
  · rw [mass_sim is rs (fun _ => true) hm,he]
    have e : marginal (ideal w (atten a ks) (fun _ => true)) = w :=
      funext (marginal_ideal _ _ _)
    rw [e]; exact hv.1
  · intro l hl
    refine ⟨?_,?_,?_⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      intro x; simp only [makePort]; split <;> decide
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      have heq : marginal (piece w a ks d j false) =
          marginal (piece w a ks d j true) := by
        funext i; rw [piece_mass,piece_mass]
      simp only [makePort,heq]
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      intro i hi b
      exact ⟨piece_pos w a ks d j false i (hv.2 i hi) b,
        piece_pos w a ks d j true i (hv.2 i hi) b⟩

theorem residual_distance (is ks : List Nat) (w a : V) (x : X)
    (ha : ∀ i ∈ is, 0 ≤ a i) :
    l1 is (ideal w a x) (ideal w (atten a ks) x) = residual is ks a := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have rest := ih (fun j h => ha j (by simp [h]))
    have hp := ha i (by simp)
    simp only [l1,sumR,residual,List.map_cons,List.sum_cons] at rest ⊢
    rw [rest]
    congr 1
    by_cases h : i ∈ ks
    · simp [ideal,signed,atten,h,Rat.sub_self]; grind
    · have ab : ∀ y : Rat, y = a i/2 ∨ y = -(a i/2) → y.abs = a i/2 := by
        intro y hy
        rcases hy with h'|h'
        · rw [h',Rat.abs_of_nonneg (by grind)]
        · rw [h',Rat.abs_neg,Rat.abs_of_nonneg (by grind)]
      simp [ideal,signed,atten,h]
      cases x i <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
        rw [ab _ (by grind),ab _ (by grind)] <;> grind

theorem one_bit_frontier (is : List Nat) (w a : V) (r : Nat) (D : Rat)
    (hn : is.Nodup) (hv : valid is w a) (hr : 0 < r) :
    (∃ rs : List Port, legal is rs ∧ rs.length ≤ r ∧
      ∀ x, l1 is (ideal w a x) (sim rs x) ≤ D) ↔
    (∃ ks : List Nat, ks.Nodup ∧ ks ⊆ is ∧ ks.length ≤ r ∧ residual is ks a ≤ D) := by
  have ha : ∀ i ∈ is, 0 ≤ a i := fun i h => (hv.2 i h).1
  constructor
  · rintro ⟨rs,_,h,hh⟩
    obtain ⟨ks,hk,hs,hl,hD⟩ := universal_lower is w a rs hn ha D hh
    exact ⟨ks,hk,hs,Nat.le_trans hl h,hD⟩
  · rintro ⟨ks,hk,_,hl,hD⟩
    obtain ⟨rs,hr',hle,he⟩ := implementation is ks w a hv hk r hr hl
    refine ⟨rs,hr',hle,fun x => ?_⟩
    rw [he,residual_distance is ks w a x ha]; exact hD

end Reset
