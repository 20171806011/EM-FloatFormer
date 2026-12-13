import Transpose
noncomputable section
namespace Transcript

-- A dimension-d vertex is a length-d Boolean tuple. A family is
-- its characteristic function, with no downward-closure assumption.
def Vertex : ℕ → Type
  | 0 => Unit
  | d+1 => Bool × Vertex d

abbrev Family (d : ℕ) := Vertex d → Bool

def size : (d : ℕ) → Family d → ℕ
  | 0,S => if S () then 1 else 0
  | d+1,S => size d (fun v => S (false,v)) + size d (fun v => S (true,v))

def hamming : (d : ℕ) → Vertex d → Vertex d → ℕ
  | 0,_,_ => 0
  | d+1,v,w => hamming d v.2 w.2 + if v.1=w.1 then 0 else 1

def unite {d : ℕ} (S T : Family d) : Family d := fun v => S v || T v

def sectionAt {d : ℕ} (S : Family (d+1)) (b : Bool) : Family d := fun v => S (b,v)

def ball : (d : ℕ) → Family d → Family d
  | 0,S => S
  | d+1,S => fun v => unite (ball d (sectionAt S v.1)) (sectionAt S (!v.1)) v.2

def segment : (d : ℕ) → ℕ → Family d
  | 0,b => fun _ => decide (0<b)
  | d+1,b => fun v => if v.1 then segment d (high d b) v.2 else segment d (low d b) v.2

theorem hamming_zero (d : ℕ) (v w : Vertex d) : hamming d v w=0 ↔ v=w := by
  induction d with
  | zero =>
    change Unit at v w
    cases v; cases w; exact iff_of_true rfl rfl
  | succ d ih =>
    change Bool × Vertex d at v w
    obtain ⟨a,x⟩ := v
    obtain ⟨b,y⟩ := w
    change hamming d x y+(if a=b then 0 else 1)=0 ↔ @Eq (Bool × Vertex d) (a,x) (b,y)
    cases a <;> cases b <;> simp [ih]

theorem ball_spec (d : ℕ) (S : Family d) (v : Vertex d) :
    ball d S v=true ↔ ∃ w, S w=true ∧ hamming d v w ≤ 1 := by
  induction d with
  | zero =>
    constructor
    · exact fun e => ⟨v,e,by change (0:ℕ) ≤ 1; omega⟩
    rintro ⟨w,e,_⟩
    have q : v=w := by change Unit at v w; cases v; cases w; rfl
    rwa [q]
  | succ d ih =>
    change Bool × Vertex d at v
    obtain ⟨a,x⟩ := v
    change (ball d (sectionAt S a) x || S (!a,x))=true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (⟨y,m,k⟩|u)
      · exact ⟨(a,y),m,by simpa only [hamming,ite_true,Nat.add_zero] using k⟩
      exact ⟨(!a,x),u,by change hamming d x x+(if a= !a then 0 else 1) ≤ 1; rw [(hamming_zero d x x).mpr rfl]; split <;> omega⟩
    rintro ⟨w,g,b⟩
    change Bool × Vertex d at w
    obtain ⟨c,y⟩ := w
    by_cases h : a=c
    · subst c
      exact Or.inl ⟨y,g,by simpa only [hamming,ite_true,Nat.add_zero] using b⟩
    have z : hamming d x y=0 := by
      simp only [hamming,ite_eq_right h] at b
      omega
    have e : c= !a := by cases a <;> cases c <;> simp_all
    rw [← e,(hamming_zero d _ _).mp z]
    exact Or.inr g

theorem size_mono (d : ℕ) {S T : Family d} (a : ∀ v, S v=true → T v=true) :
    size d S ≤ size d T := by
  induction d with
  | zero =>
    rw [size,size]
    have t := a ()
    split <;> split <;> simp_all
  | succ d ih =>
    rw [size,size]
    exact Nat.add_le_add (ih (fun v => a (false,v))) (ih (fun v => a (true,v)))

theorem unite_size (d : ℕ) (S T : Family d) :
    max (size d S) (size d T) ≤ size d (unite S T) := by
  apply max_le
  · exact size_mono d fun v h => by simp [unite,h]
  exact size_mono d fun v h => by simp [unite,h]

theorem ball_size (d : ℕ) (S : Family (d+1)) :
    size (d+1) (ball (d+1) S)=
      size d (unite (ball d (sectionAt S false)) (sectionAt S true))+
      size d (unite (ball d (sectionAt S true)) (sectionAt S false)) := by
  rfl

theorem cube_lower (d : ℕ) (S : Family d) : near d (size d S) ≤ size d (ball d S) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [ball_size]
    let A := sectionAt S false
    let B := sectionAt S true
    have e : size (d+1) S=size d A+size d B := rfl
    rw [e]
    apply (near_le d _ _).trans
    apply Nat.add_le_add
    · exact (max_le_max (ih A) le_rfl).trans (unite_size _ _ _)
    exact (max_le_max (ih B) le_rfl).trans (unite_size _ _ _)

end Transcript
end

#print axioms Transcript.hamming_zero
#print axioms Transcript.ball_spec
#print axioms Transcript.size_mono
#print axioms Transcript.unite_size
#print axioms Transcript.ball_size
#print axioms Transcript.cube_lower
