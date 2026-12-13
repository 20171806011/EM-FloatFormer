import Common
namespace Sealed
open Finset
noncomputable section
variable {I U J S : Type} {P : Domain I} {e : Encoder I U}
  {D : Decoder I U} {L : ℕ}

def fitsAnswer (P : Domain I) (L : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, Fintype.card U≤L ∧ ∃ e : Encoder I U, ∃ D, answers P e D

def fitsAudit (P : Domain I) (L : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, Fintype.card U≤L ∧ ∃ e : Encoder I U, ∃ D, audited P e D

def freeOn (P : Domain I) (idx : J → I) :=
  ∀ y : J → Point, ∃ x, P x ∧ ∀ j, x (idx j)=y j

def forecasts (P : Domain I) (f : S → I → Bool) :=
  ∀ x, P x → ∃ s, ∀ i, (x i).1=f s i

def extract (i : I) : Encoder I Bool :=
  fun a => (a i (vertical false)).getD ((a i (vertical true)).getD false)

theorem extracts (θ : Bool) (x : Pattern I) (i : I) :
    extract i (logbook θ x)=θ := by
  cases c : (x i).1 <;> simp [extract,logbook,row,vertical_iff,c]

theorem answer_price [Nonempty I] (non : ∃ x, P x) :
    fitsAnswer P L ↔ 2≤L := by
  constructor
  · rintro ⟨U,fin,cap,e,D,g⟩
    obtain ⟨x,p⟩ := non
    obtain ⟨val,ok⟩ := answer_iff.mp ⟨D,g⟩
    have full : Function.Surjective val := fun θ => ⟨e (logbook θ x),ok θ x p⟩
    simpa using (Fintype.card_le_of_surjective val full).trans cap
  · intro cap
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨Bool,inferInstance,by simpa using cap,extract i,answer_iff.mpr ?_⟩
    exact ⟨id,fun θ x _ => extracts θ x i⟩

theorem two_addresses (s : Slot) :
    ∃ f : Bool → Point, ∀ p∈s.val, ∃ b, f b=p := by
  obtain ⟨x,y,_,e⟩ := card_eq_two.mp s.property
  refine ⟨fun b => if b then x else y,?_⟩
  intro p h
  rw [e] at h
  simp at h
  rcases h with rfl|rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

/-- A label and one binary choice per projected coordinate surject onto
all assignments of original points on the projection, *and* the shared bit. -/
theorem projection_bound [Fintype J] [Fintype U]
    (idx : J → I) (rich : freeOn P idx) (val : U → Bool) (book : U → I → Slot)
    (cover : covers P val book) : 2*2^Fintype.card J≤Fintype.card U := by
  classical
  choose unpack ok using two_addresses
  let f : U × (J → Bool) → Bool × (J → Point) := fun a =>
    (val a.1,fun j => unpack (book a.1 (idx j)) (a.2 j))
  have surj : Function.Surjective f := by
    rintro ⟨θ,y⟩
    obtain ⟨x,p,pin⟩ := rich y
    obtain ⟨u,a,b⟩ := cover θ x p
    choose key g using fun j => ok (book u (idx j)) (x (idx j)) (b (idx j))
    exact ⟨(u,key),Prod.ext a (funext fun j => (g j).trans (pin j))⟩
  have size := Fintype.card_le_of_surjective f surj
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Point,mul_pow,
    ←Nat.mul_assoc] at size
  exact Nat.le_of_mul_le_mul_right size (by exact Nat.pow_pos (by decide))

theorem lower [Nonempty I] [Fintype J] (idx : J → I) (rich : freeOn P idx)
    (g : fitsAudit P L) : 2*2^Fintype.card J≤L := by
  obtain ⟨V,fin,cap,e,D,a⟩ := g
  obtain ⟨val,book,h⟩ := from_audit a
  exact (projection_bound idx rich val book h).trans cap

theorem upper [Nonempty I] [Nonempty S] [Fintype S] (f : S → I → Bool)
    (g : forecasts P f) (cap : 2*Fintype.card S≤L) : fitsAudit P L := by
  let book (u : Bool × S) (i : I) := vertical (f u.2 i)
  have cover : covers P (Prod.fst : Bool × S → Bool) book := by
    intro θ x p
    obtain ⟨s,a⟩ := g x p
    exact ⟨(θ,s),rfl,fun i => (vertical_iff ..).mpr (a i)⟩
  exact ⟨Bool × S,inferInstance,by simpa using cap,to_audit _ _ cover⟩

def unrestricted (I : Type) : Domain I := fun _ => True

theorem unrestricted_price [Fintype I] [Nonempty I] :
    fitsAudit (unrestricted I) L ↔ 2*2^Fintype.card I≤L := by
  classical
  constructor
  · exact lower (id : I → I) (fun y => ⟨y,trivial,fun _ => rfl⟩)
  · intro cap
    exact upper (id : (I → Bool) → I → Bool)
      (fun x _ => ⟨fun i => (x i).1,fun _ => rfl⟩) (by simpa [Fintype.card_fun] using cap)

#print axioms extracts
#print axioms answer_price
#print axioms two_addresses
#print axioms projection_bound
#print axioms lower
#print axioms upper
#print axioms unrestricted_price
end
end Sealed
