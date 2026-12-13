import EBQCover
namespace EBQ

/-- Left: literal calibration bank. Right: full scored roots. -/
abbrev Recording (X I : Type) := Sum (I → Ans) X

structure Seal (X I M : Type) where
  encode : Recording X I → M
  read : M → I → Ans

variable {X I M : Type}

def faithful (s : Seal X I M) (p : Panel X I) (rows : I → List Line) : Prop :=
  (∀ y i, s.read (s.encode (.inl y)) i = y i) ∧
  (∀ x i, s.read (s.encode (.inr x)) i = answerAt p rows x i)

def fits (I M : Type) : Prop :=
  ∃ put : (I → Ans) → M, ∃ get : M → I → Ans, ∀ y, get (put y) = y

theorem necessary_store {s : Seal X I M} {p : Panel X I} {rows : I → List Line}
    (h : faithful s p rows) : fits I M :=
  ⟨fun y => s.encode (.inl y), s.read, fun y => funext (h.1 y)⟩

theorem injection {I M : Type} (h : fits I M) :
    ∃ put : (I → Ans) → M, Function.Injective put := by
  obtain ⟨put,get,hg⟩ := h
  exact ⟨put,fun x y hxy => (hg x).symm.trans ((congrArg get hxy).trans (hg y))⟩

theorem one_seal (p : Panel X I) (rows : I → List Line) (h : fits I M) :
    ∃ s : Seal X I M, faithful s p rows := by
  obtain ⟨put,get,hg⟩ := h
  let s : Seal X I M :=
    ⟨fun r => match r with
      | .inl y => put y
      | .inr x => put (answerAt p rows x), get⟩
  exact ⟨s, fun y i => congrFun (hg y) i, fun x i => congrFun (hg _) i⟩

theorem audit_criterion (p : Panel X I) (target : X → Prop) (M : Type) :
    (∃ s : Seal X I M, ∃ rows, feasible p rows ∧ faithful s p rows ∧
      ∀ x, target x → ∃ i, s.read (s.encode (.inr x)) i ≠ truth (p.position x i)) ↔
    (fits I M ∧ ∃ m, allowed p m ∧ ∀ x, target x → hit p m x) := by
  constructor
  · rintro ⟨s,rows,f,h,l⟩
    refine ⟨necessary_store h, (exact_cover p target).mp ⟨rows,f,?_⟩⟩
    intro x t
    obtain ⟨i,hi⟩ := l x t
    rw [h.2] at hi
    exact ⟨i,hi⟩
  · rintro ⟨size,c⟩
    obtain ⟨rows,f,l⟩ := (exact_cover p target).mpr c
    obtain ⟨s,h⟩ := one_seal p rows size
    refine ⟨s,rows,f,h,?_⟩
    intro x t
    obtain ⟨i,hi⟩ := l x t
    exact ⟨i,by rw [h.2]; exact hi⟩

def bits : Ans → Bool × Bool
  | .z => (false,false)
  | .o => (false,true)
  | .t => (true,false)
  | .u => (true,true)

def phase : Bool × Bool → Ans
  | (false,false) => .z
  | (false,true) => .o
  | (true,false) => .t
  | (true,true) => .u

theorem exact_two_bit_word (I : Type) : fits I (I → Bool × Bool) := by
  refine ⟨fun f i => bits (f i),fun b i => phase (b i),?_⟩
  intro f; funext i; change phase (bits (f i)) = f i
  cases f i <;> rfl

theorem bits_exhaust (p : Bool × Bool) : bits (phase p) = p := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

end EBQ

#print axioms EBQ.necessary_store
#print axioms EBQ.injection
#print axioms EBQ.one_seal
#print axioms EBQ.audit_criterion
#print axioms EBQ.exact_two_bit_word
#print axioms EBQ.bits_exhaust
