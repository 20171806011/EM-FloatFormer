import Std
set_option autoImplicit false
set_option linter.unusedVariables false
namespace AffineRadius

def X : Nat → Type
| 0 => Unit
| n+1 => Bool × X n

def zero : (n:Nat) → X n
| 0 => ()
| n+1 => (false, zero n)

def plus : {n:Nat} → X n → X n → X n
| 0, _, _ => ()
| _+1, (a,x), (b,y) => (a ^^ b, plus x y)

def parity : {n:Nat} → X n → X n → Bool
| 0, _, _ => false
| _+1, (a,q), (b,x) => (a && b) ^^ parity q x

def total : {n:Nat} → (X n → Int) → Int
| 0, f => f ()
| n+1, f => @total n (fun x => f (false,x)) + @total n (fun x => f (true,x))

def sgn (b:Bool) : Int := if b then -1 else 1

theorem plus_cancel {n:Nat} (q a:X n) : plus (plus q a) a = q := by
  induction n with
  | zero => cases q; rfl
  | succ n ih => rcases q with ⟨b,q⟩; rcases a with ⟨c,a⟩
                 cases b <;> cases c <;> simp [plus,ih]

theorem parity_add {n:Nat} (p q x:X n) : parity (plus p q) x = (parity p x ^^ parity q x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
     rcases p with ⟨a,p⟩; rcases q with ⟨b,q⟩; rcases x with ⟨c,x⟩
     simp only [parity,plus,ih]
     cases a <;> cases b <;> cases c <;> cases parity p x <;> cases parity q x <;> rfl

theorem tot_neg {n:Nat} (f:X n → Int) : total (fun x => -f x) = -total f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; rw [ih (fun x => f (false,x)),ih (fun x => f (true,x))]; omega

theorem tot_add {n:Nat} (f g:X n → Int) : total (fun x => f x + g x) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
     simp only [total]; rw [ih (fun x => f (false,x)) (fun x => g (false,x)),ih (fun x => f (true,x)) (fun x => g (true,x))]; omega

theorem tot_zero (n:Nat) : @total n (fun _ => 0) = 0 := by
   induction n <;> simp [total , *]

theorem tot_one (n:Nat) : @total n (fun _ => 1) = 2^n := by
   induction n <;> simp [total,Int.pow_succ , *] <;> omega

theorem tot_mono {n:Nat} (f g:X n → Int) (h:∀ x, f x ≤ g x) : total f ≤ total g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact Int.add_le_add (ih _ _ (fun x => h (false,x))) (ih _ _ (fun x => h (true,x)))

def co {n:Nat} (q:X n) (f:X n → Bool) := total (fun x => sgn (parity q x ^^ f x))

theorem co_false {n:Nat} (q:X n) (h:co q (fun _ => false) ≠ 0) : q=zero n := by
  induction n with
  | zero => cases q; rfl
  | succ n ih =>
    rcases q with ⟨b,q⟩; cases b with
    | false =>
      have hh : co q (fun _ => false) ≠ 0 := by
         intro hc; apply h; simpa [co,total,parity] using (show co q (fun _ => false) + co q (fun _ => false) = 0 by omega)
      simp [zero,ih q hh]
    | true =>
      exfalso; apply h
      unfold co; simp only [total, parity]
      have he : (fun x => sgn ((true && true ^^ parity q x) ^^ false)) =
                (fun x => -sgn ((true && false ^^ parity q x) ^^ false)) := by
          funext x; cases parity q x <;> rfl
      rw [he,tot_neg]; omega

theorem co_flip {n:Nat} (q:X n) (f:X n → Bool) :
  co q (fun x => !f x) = -co q f := by
  unfold co
  have h : (fun x => sgn (parity q x ^^ !f x)) = (fun x => -sgn (parity q x ^^ f x)) := by
    funext x; cases parity q x <;> cases f x <;> rfl
  rw [h,tot_neg]

inductive Tree (I:Type) where
| leaf (b:Bool)
| ask (i:I) (no yes:Tree I)
deriving Inhabited

def depth {I:Type} : Tree I → Nat
| .leaf _ => 0
| .ask _ l r => max (depth l) (depth r) + 1

def run {I:Type} : Tree I → (I→Bool) → Bool
| .leaf b, _ => b
| .ask i l r, bits => if bits i then run r bits else run l bits

def bank {n:Nat} {I:Type} (a:I→X n) (b:I→Bool) (x:X n) (i:I) := b i ^^ parity (a i) x

def subsum {n:Nat} {I:Type} (a:I→X n) : List I → X n
| [] => zero n
| i::js => plus (subsum a js) (a i)

theorem split_co {n:Nat} (q a:X n) (u v:X n→Bool) :
  co q (fun x => if parity a x then v x else u x) +
  co q (fun x => if parity a x then v x else u x) =
  (co q u + co q v) + (co (plus q a) u + - co (plus q a) v) := by
  unfold co
  rw [←tot_neg, ←tot_add, ←tot_add, ←tot_add, ←tot_add]
  congr 1
  funext x
  rw [parity_add]
  dsimp only
  cases parity q x <;> cases parity a x <;> cases u x <;> cases v x <;> decide

-- Any nonzero correlation with any adaptive reader implies a short XOR formula.
theorem bias_gives_short {n:Nat} {I:Type} (a:I→X n) (b:I→Bool) (t:Tree I) (q:X n)
    (h : co q (fun x => run t (bank a b x)) ≠ 0) :
    ∃ js:List I, js.length ≤ depth t ∧ subsum a js = q := by
  induction t generalizing q with
  | leaf c =>
     have hq : q=zero n := by
       cases c with
       | false => exact co_false q h
       | true =>
         apply co_false q; intro hz; apply h
         have hneg := co_flip q (fun _ => false); simpa [run,hz] using hneg
     exact ⟨[],Nat.le_refl _,hq.symm⟩
  | ask i l r il ir =>
     let u := fun x => run l (bank a b x)
     let v := fun x => run r (bank a b x)
     have dis : co q u ≠ 0 ∨ co q v ≠ 0 ∨ co (plus q (a i)) u ≠ 0 ∨ co (plus q (a i)) v ≠ 0 := by
       apply Classical.byContradiction; intro hn
       simp only [not_or,ne_eq,Classical.not_not] at hn
       rcases hn with ⟨h1,h2,h3,h4⟩
       apply h
       cases eb:b i with
       | false =>
          have hs := split_co q (a i) u v
          rw [h1,h2,h3,h4] at hs
          have he : (fun x => run (.ask i l r) (bank a b x)) =
                    (fun x => if parity (a i) x then v x else u x) := by
             funext x; simp [run,bank,eb,u,v]
          rw [he]; omega
       | true =>
          have hs := split_co q (a i) v u
          rw [h1,h2,h3,h4] at hs
          have he : (fun x => run (.ask i l r) (bank a b x)) =
                    (fun x => if parity (a i) x then u x else v x) := by
             funext x; cases hx:parity (a i) x <;> simp [run,bank,eb,hx,u,v]
          rw [he]; omega
     rcases dis with h1|h2|h3|h4
     · obtain ⟨js,he,hv⟩ := il _ h1; exact ⟨js,by simp [depth]; omega,hv⟩
     · obtain ⟨js,he,hv⟩ := ir _ h2; exact ⟨js,by simp [depth]; omega,hv⟩
     · obtain ⟨js,he,hv⟩ := il _ h3
       exact ⟨i::js,by simp [depth]; omega,by simp [subsum,hv,plus_cancel]⟩
     · obtain ⟨js,he,hv⟩ := ir _ h4
       exact ⟨i::js,by simp [depth]; omega,by simp [subsum,hv,plus_cancel]⟩

-- Unnormalized number of source words where two entire stored words coincide.
noncomputable def hits {n:Nat} {I:Type} (E B:X n→I→Bool) : Int := by
  classical exact total (fun x => if E x = B x then 1 else 0)

def Decodes {n:Nat} {I:Type} (E:X n→I→Bool) (d:Nat) := ∀ q:X n,
  ∃ t:Tree I, depth t ≤ d ∧ ∀ x, run t (E x) = parity q x

def Hole {n:Nat} {I:Type} (a:I→X n) (d:Nat) (q:X n) :=
  ∀ js:List I, js.length ≤ d → subsum a js ≠ q

theorem affine_agreement_cap {n:Nat} {I:Type} (E:X n→I→Bool) (d:Nat)
    (a:I→X n) (b:I→Bool) (q:X n) (hole:Hole a d q) (good:Decodes E d) :
    hits E (bank a b) + hits E (bank a b) ≤ 2^n := by
  classical
  obtain ⟨t,ht,he⟩ := good q
  let B := bank a b
  have null : co q (fun x => run t (B x)) = 0 := by
    apply Classical.byContradiction; intro h
    obtain ⟨js,hj,hv⟩ := bias_gives_short a b t q h
    exact hole js (Nat.le_trans hj ht) hv
  let k := fun x => if E x = B x then (1:Int) else 0
  let w := fun x => sgn (parity q x ^^ run t (B x))
  have pt : ∀ x, k x + k x ≤ w x + 1 := by
    intro x; by_cases hx:E x=B x
    · have h0:=he x; rw [hx] at h0; simp [k,w,hx,h0,sgn]
    · simp only [k,hx,if_false,Int.add_zero,w]
      cases parity q x <;> cases run t (B x) <;> decide
  have ht' := tot_mono _ _ pt
  rw [tot_add k k,tot_add w (fun _ => 1),tot_one] at ht'
  change total w=0 at null
  rw [null, Int.zero_add] at ht'
  exact ht'

-- Elementary Walsh completeness on signs: if both first-coordinate extensions
-- had zero coefficient then the nonzero slice coefficient would vanish.
theorem nonzero_coeff {n:Nat} (f:X n→Bool) : ∃ p:X n, co p f ≠ 0 := by
  induction n with
  | zero =>
    exact ⟨(),by cases h:f () <;> simp [co,total,sgn,parity,h]⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (fun x => f (false,x))
    let c := co p (fun x => f (false,x)); let e := co p (fun x => f (true,x))
    have ho : co (n:=n+1) (false,p) f = c+e := by
      simp [c,e,co,parity,total]
    have he : co (n:=n+1) (true,p) f = c+ -e := by
      unfold co; simp only [total,parity]
      have hu : (fun x => sgn (((true && true) ^^ parity p x) ^^ f (true,x))) =
                (fun x => -sgn (((true && false) ^^ parity p x) ^^ f (true,x))) := by
        funext x; cases parity p x <;> cases f (true,x) <;> rfl
      rw [hu,tot_neg]; simp [c,e,co]
    change c≠0 at hp
    by_cases h:c+e=0
    · exact ⟨(true,p),by omega⟩
    · exact ⟨(false,p),by omega⟩

theorem coeff_offset {n:Nat} (p:X n) (f:X n→Bool) :
    ∃ k:Bool, 0 < total (fun x => sgn ((k ^^ parity p x) ^^ f x)) ∨ co p f = 0 := by
  by_cases hz:co p f=0
  · exact ⟨false,Or.inr hz⟩
  by_cases hp:0<co p f
  · exact ⟨false,Or.inl (by simpa [co] using hp)⟩
  have he : (fun x => sgn ((true ^^ parity p x) ^^ f x)) =
            (fun x => -sgn (parity p x ^^ f x)) := by
    funext x; cases parity p x <;> cases f x <;> rfl
  exact ⟨true,Or.inl (by rw [he,tot_neg]; change 0 < -co p f; omega)⟩

def rankOne {n:Nat} {I:Type} (a:I→X n) (b v:I→Bool) (f:X n→Bool) (x:X n) (i:I) :=
   bank a b x i ^^ (v i && f x)

-- Combining any single nonlinear feature into arbitrary many slots fails to
-- cross any exact affine width/depth impossibility, even with adaptive trees.
theorem rankOne_no_gain {n:Nat} {I:Type} (d:Nat)
    (noCover : ∀ a:I→X n, ∃ q:X n, Hole a d q)
    (a:I→X n) (b v:I→Bool) (f:X n→Bool) : ¬Decodes (rankOne a b v f) d := by
  classical
  intro good
  obtain ⟨p,hp⟩ := nonzero_coeff f
  obtain ⟨k,hk|hz⟩ := coeff_offset p f
  · let A : I→X n := fun i => if v i then plus (a i) p else a i
    let B : I→Bool := fun i => b i ^^ (v i && k)
    let E := rankOne a b v f
    obtain ⟨q,hq⟩ := noCover A
    have cap := affine_agreement_cap E d A B q hq good
    have agree : ∀ x, f x = (k ^^ parity p x) → E x = bank A B x := by
      intro x hx; funext i; dsimp [E,rankOne,bank,A,B]
      cases hv:v i <;> simp [hv]
      rw [parity_add,hx]; cases b i <;> cases parity (a i) x <;> cases parity p x <;> cases k <;> rfl
    let m := fun x => if E x = bank A B x then (1:Int) else 0
    let w := fun x => sgn ((k ^^ parity p x) ^^ f x)
    have pt : ∀ x, w x + 1 ≤ m x + m x := by
      intro x; by_cases h:f x = (k ^^ parity p x)
      · have he:=agree x h; cases hk0:k <;> cases ha:parity p x <;> simp_all [m,w,sgn]
      · dsimp only [m,w]
        by_cases he:E x=bank A B x <;> simp only [he,if_true,if_false]
        all_goals cases h₁:k ^^ parity p x <;> cases h₂:f x <;> simp_all [sgn]
    have bound := tot_mono _ _ pt
    rw [tot_add w (fun _ => 1),tot_one,tot_add m m] at bound
    change total w > 0 at hk
    change total m + total m ≤ 2^n at cap
    omega
  · exact hp hz

-- No numerical premise: if the rank-one architecture works, some ordinary
-- linear dictionary at the identical dimension, width and depth covers all q.
theorem rankOne_implies_linear_cover {n:Nat} {I:Type} (d:Nat)
    (a:I→X n) (b v:I→Bool) (f:X n→Bool) (ok:Decodes (rankOne a b v f) d) :
    ∃ A:I→X n, ∀ q:X n, ∃ js:List I, js.length ≤ d ∧ subsum A js = q := by
  classical
  apply Classical.byContradiction; intro bad
  apply rankOne_no_gain d _ a b v f ok
  intro A
  apply Classical.byContradiction; intro hn
  apply bad; refine ⟨A,?_⟩; intro q
  apply Classical.byContradiction; intro h
  apply hn; refine ⟨q,?_⟩; intro js hj he; exact h ⟨js,hj,he⟩

theorem seven_ten_cap (E:X 7 → Fin 10 → Bool) (a:Fin 10→X 7) (b:Fin 10→Bool)
    (missing:∃ q:X 7, Hole a 3 q) (ok:Decodes E 3) : hits E (bank a b) ≤ 64 := by
  obtain ⟨q,hq⟩ := missing
  have h:=affine_agreement_cap E 3 a b q hq ok
  have hh:(2:Int)^7=128 := by decide
  rw [hh] at h; omega

#print axioms rankOne_implies_linear_cover
#print axioms seven_ten_cap
#print axioms bias_gives_short
#print axioms affine_agreement_cap
#print axioms nonzero_coeff
#print axioms rankOne_no_gain
end AffineRadius
