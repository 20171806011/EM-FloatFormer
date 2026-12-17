import Oracle

/-! Normal form is exact. Labels are real finite alphabets, not arbitrary
    functions of history, external storage, or a hidden copy of prior actions. -/
namespace RF4
open Width

inductive Third where | l | m | r

def Tag : Width → Type
  | w1 => Unit
  | w2 => Bool
  | w3 => Third
  | w4 => Digit

def Book.code (B : Book) : Tag B.width → Digit :=
  match B with
  | .one x => fun _ => x
  | .two x y => fun (b : Bool) => if b then y else x
  | .three x y z => fun t =>
      match (t : Third) with | .l => x | .m => y | .r => z
  | .all => fun x => x

def Book.encode (B : Book) (v : Digit) : Tag B.width :=
  match B with
  | .one _ => ()
  | .two x _ => decide (v≠x)
  | .three x y _ => (if v=x then Third.l else if v=y then Third.m else Third.r)
  | .all => v

theorem bookRoundtrip (B : Book) (x : Digit) (h : B.accept x = true) : B.code (B.encode x)=x := by
  revert h
  cases B with
  | one i => cases i <;> cases x <;> decide +kernel
  | two i j => cases i <;> cases j <;> cases x <;> decide +kernel
  | three i j k => cases i <;> cases j <;> cases k <;> cases x <;> decide +kernel
  | all => intro; rfl

def findBook (L : Width) (x y z : Digit) : Book :=
  (books.find? (fun B => decide (B.width=L) && B.accept x && B.accept y && B.accept z)).getD .all

theorem coverOne (x : Digit) : Book.one x ∈ books ∧ (Book.one x).accept x=true := by
  cases x <;> decide +kernel

theorem coverTwo (x y : Digit) :
    findBook w2 x y y ∈ books ∧ (findBook w2 x y y).width=w2 ∧
    (findBook w2 x y y).accept x=true ∧ (findBook w2 x y y).accept y=true := by
  cases x <;> cases y <;> decide +kernel

theorem coverThree (x y z : Digit) :
    findBook w3 x y z ∈ books ∧ (findBook w3 x y z).width=w3 ∧
    (findBook w3 x y z).accept x=true ∧ (findBook w3 x y z).accept y=true ∧
    (findBook w3 x y z).accept z=true := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem anyDecoder (L : Width) (f : Tag L → Digit) :
    ∃ B, B ∈ books ∧ B.width=L ∧ ∀ i, B.accept (f i)=true := by
  cases L
  · have h := coverOne (f ())
    exact ⟨_,h.1,rfl,fun _ => h.2⟩
  · have h := coverTwo (f false) (f true)
    refine ⟨_,h.1,h.2.1,?_⟩
    change ∀ i : Bool, _
    intro i; cases i
    · exact h.2.2.1
    · exact h.2.2.2
  · have h := coverThree (f Third.l) (f Third.m) (f Third.r)
    refine ⟨_,h.1,h.2.1,?_⟩
    change ∀ i : Third, _
    intro i; cases i
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · exact ⟨.all,by decide +kernel,rfl,fun _ => rfl⟩

theorem anyLabels (K : Width) (g : Tag K → Tail) (i j k n : Tag K) :
    holds K (g i) (g j) (g k) (g n) = true := by
  cases K
  · simp [holds]; exact ⟨rfl,rfl,rfl⟩
  · change Bool at i j k n
    cases i <;> cases j <;> cases k <;> cases n <;> simp [holds,twoGroups]
  · change Third at i j k n
    cases i <;> cases j <;> cases k <;> cases n <;> simp [holds]
  · rfl

def pickTwo (x y : Tail) : Tag w2 → Tail := fun (b : Bool) => if b then y else x
def pickThree (x y z : Tail) : Tag w3 → Tail := fun (b : Third) =>
    match b with | .l => x | .m => y | .r => z

def packed (K : Width) (u v w z : Tail) : Prop :=
  ∃ (g : Tag K → Tail) (i j k n : Tag K),
    g i=u ∧ g j=v ∧ g k=w ∧ g n=z ∧ ∀ m, g m=u ∨ g m=v ∨ g m=w ∨ g m=z

theorem packLabels {K : Width} {u v w z : Tail} (h : holds K u v w z = true) :
    packed K u v w z := by
  cases K
  · simp only [holds,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨fun _ => u,(),(),(),(),rfl,rfl,rfl,rfl,fun _ => Or.inl rfl⟩
  · simp only [holds,twoGroups,decide_eq_true_eq] at h
    rcases h with h|h|h|h|h|h|h
    · refine ⟨pickTwo u v,false,true,true,true,?_,?_,?_,?_,?_⟩
      all_goals first | (intro m; change Bool at m; cases m <;> simp [pickTwo]) | (simp [pickTwo] <;> grind)
    · refine ⟨pickTwo u v,false,true,false,false,?_,?_,?_,?_,?_⟩
      all_goals first | (intro m; change Bool at m; cases m <;> simp [pickTwo]) | (simp [pickTwo] <;> grind)
    · refine ⟨pickTwo u w,false,false,true,false,?_,?_,?_,?_,?_⟩
      all_goals first | (intro m; change Bool at m; cases m <;> simp [pickTwo]) | (simp [pickTwo] <;> grind)
    · refine ⟨pickTwo u z,false,false,false,true,?_,?_,?_,?_,?_⟩
      all_goals first | (intro m; change Bool at m; cases m <;> simp [pickTwo]) | (simp [pickTwo] <;> grind)
    · refine ⟨pickTwo u w,false,false,true,true,?_,?_,?_,?_,?_⟩
      all_goals first | (intro m; change Bool at m; cases m <;> simp [pickTwo]) | (simp [pickTwo] <;> grind)
    · refine ⟨pickTwo u v,false,true,false,true,?_,?_,?_,?_,?_⟩
      all_goals first | (intro m; change Bool at m; cases m <;> simp [pickTwo]) | (simp [pickTwo] <;> grind)
    · refine ⟨pickTwo u v,false,true,true,false,?_,?_,?_,?_,?_⟩
      all_goals first | (intro m; change Bool at m; cases m <;> simp [pickTwo]) | (simp [pickTwo] <;> grind)
  · simp only [holds,decide_eq_true_eq] at h
    rcases h with h|h|h|h|h|h
    · refine ⟨pickThree u w z,Third.l,Third.l,Third.m,Third.r,?_,?_,?_,?_,?_⟩
      all_goals first | (intro idx; change Third at idx; cases idx <;> simp [pickThree]) | (simp only [pickThree] <;> grind)
    · refine ⟨pickThree u v z,Third.l,Third.m,Third.l,Third.r,?_,?_,?_,?_,?_⟩
      all_goals first | (intro idx; change Third at idx; cases idx <;> simp [pickThree]) | (simp only [pickThree] <;> grind)
    · refine ⟨pickThree u v w,Third.l,Third.m,Third.r,Third.l,?_,?_,?_,?_,?_⟩
      all_goals first | (intro idx; change Third at idx; cases idx <;> simp [pickThree]) | (simp only [pickThree] <;> grind)
    · refine ⟨pickThree u v z,Third.l,Third.m,Third.m,Third.r,?_,?_,?_,?_,?_⟩
      all_goals first | (intro idx; change Third at idx; cases idx <;> simp [pickThree]) | (simp only [pickThree] <;> grind)
    · refine ⟨pickThree u v w,Third.l,Third.m,Third.r,Third.m,?_,?_,?_,?_,?_⟩
      all_goals first | (intro idx; change Third at idx; cases idx <;> simp [pickThree]) | (simp only [pickThree] <;> grind)
    · refine ⟨pickThree u v w,Third.l,Third.m,Third.r,Third.r,?_,?_,?_,?_,?_⟩
      all_goals first | (intro idx; change Third at idx; cases idx <;> simp [pickThree]) | (simp only [pickThree] <;> grind)
  · let g : Tag w4 → Tail := fun (x : Digit) =>
       match x with | .a => u | .b => v | .c => w | .d => z
    refine ⟨g,Digit.a,Digit.b,Digit.c,Digit.d,rfl,rfl,rfl,rfl,?_⟩
    intro m; change Digit at m; cases m <;> simp [g]

end RF4
