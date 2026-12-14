import Std

/-!
Two paid calls. All probabilities are rational. Signed response mass
means probability of outputting true minus probability of outputting
false, before conditioning on taking the branch.
-/
namespace RobustSwitch
set_option maxHeartbeats 2500000

structure Law where
  ee : Rat
  ec : Rat
  ef : Rat
  cc : Rat
  cf : Rat
  ff : Rat

def Law.e (q : Law) := q.ee + q.ec + q.ef
def Law.c (q : Law) := q.ec + q.cc + q.cf
def Law.f (q : Law) := q.ef + q.cf + q.ff
def Law.a (q : Law) := q.c + q.f
def Law.g (q : Law) := (q.c - q.f) / 2
def Law.A (q : Law) := (q.ec - q.ef) / 2
def Law.B (q : Law) := q.ff - q.cf
def Law.G (q : Law) := (q.cc - q.cf) / 2
def Law.H (q : Law) := q.ee + q.cc + q.ff
def Law.valid (q : Law) :=
  0 ≤ q.ee ∧ 0 ≤ q.ec ∧ 0 ≤ q.ef ∧ 0 ≤ q.cc ∧ 0 ≤ q.cf ∧ 0 ≤ q.ff ∧
  q.e + q.c + q.f = 1

theorem clean_id (q : Law) : q.G = q.g - q.A + q.B/2 := by
  unfold Law.G Law.g Law.c Law.f Law.A Law.B; grind

def Box (x m : Rat) := -m ≤ x ∧ x ≤ m

theorem box_pos {x m : Rat} (h : Box x m) : 0 ≤ m := by
  unfold Box at h; grind

theorem box_mono {x m n : Rat} (h : Box x m) (hm : m ≤ n) : Box x n := by
  unfold Box at *; grind

theorem box_add {x m y n : Rat} (h : Box x m) (h' : Box y n) : Box (x+y) (m+n) := by
  unfold Box at *; grind

theorem box_avg {x y m n : Rat} (h : Box x m) (h' : Box y n) :
    Box ((x+y)/2) ((m+n)/2) := by
  unfold Box at *; grind

theorem box_zero {m : Rat} (h : 0 ≤ m) : Box 0 m := by unfold Box; grind

theorem box_neg {x m : Rat} (h : Box x m) : Box (-x) m := by
  unfold Box at *; grind

inductive R where | lost | zero | one

def shown (b : Bool) : R := if b then .one else .zero

def orient (b : Bool) (r : Rat) := if b then r else -r

theorem orient_box {x m : Rat} (b : Bool) (h : Box x m) : Box (orient b x) m := by
  cases b
  · exact box_neg h
  · exact h

structure Branch where
  halt : Rat
  dat : Rat
  ref : Rat
  hvote : Rat
  dvote : R → Rat
  rvote : R → Rat

def Branch.paid (b : Branch) := b.dat + b.ref

def Branch.ok (b : Branch) (mass : Rat) :=
  b.halt + b.paid = mass ∧ Box b.hvote b.halt ∧
  (∀ r, Box (b.dvote r) b.dat) ∧ (∀ r, Box (b.rvote r) b.ref)

structure Script where
  d : Rat
  p : Rat
  skip : Rat
  data : R → Branch
  pilot : R → Branch

def Script.ok (s : Script) :=
  Box s.skip (1-s.d-s.p) ∧ (∀ r, (s.data r).ok s.d) ∧ (∀ r, (s.pilot r).ok s.p)

def row (l c f : Rat) (b : Bool) (k : Branch) :=
    ((l+c+f)*orient b k.hvote +
     l * orient b (k.dvote .lost + k.rvote .lost) +
     c * orient b (k.dvote (shown b) + k.rvote .zero) +
     f * orient b (k.dvote (shown (!b)) + k.rvote .one)) / 2

def U (q : Law) (s : Script) (b : Bool) :=
  orient b s.skip/2 +
  row q.ee q.ec q.ef b (s.data .lost) +
  row q.ec q.cc q.cf b (s.data (shown b)) +
  row q.ef q.cf q.ff b (s.data (shown (!b))) +
  row q.ee q.ec q.ef b (s.pilot .lost) +
  row q.ec q.cc q.cf b (s.pilot .zero) +
  row q.ef q.cf q.ff b (s.pilot .one)

def Q (q : Law) (s : Script) (b : Bool) :=
  s.d + s.p +
  q.e * (s.data .lost).paid +
  q.c * (s.data (shown b)).paid +
  q.f * (s.data (shown (!b))).paid +
  q.e * (s.pilot .lost).paid +
  q.c * (s.pilot .zero).paid +
  q.f * (s.pilot .one).paid

def blind (k : Branch) := (k.dvote .one - k.dvote .zero)/2

def visE (b : Bool) (k : Branch) := orient b (k.dvote .lost + k.rvote .lost)
def visC (b : Bool) (k : Branch) := orient b (k.dvote (shown b) + k.rvote .zero)
def visF (b : Bool) (k : Branch) := orient b (k.dvote (shown b) + k.rvote .one)

theorem blind_score (l c f : Rat) (k : Branch) :
    (row l c f false k + row l c f true k)/2 = (c-f)/2 * blind k := by
  simp [row,blind,orient,shown]; grind

theorem vis_score (q : Law) (b : Bool) (k : Branch) :
    row q.ec q.cc q.cf b k + row q.ef q.cf q.ff (!b) k =
      q.g * orient b k.hvote + q.A * visE b k + q.G * visC b k - q.B/2 * visF b k := by
  cases b <;> simp [row,orient,visE,visC,visF,shown,Law.g,Law.c,Law.f,Law.A,Law.G,Law.B] <;> grind

theorem branch_cost {k : Branch} {m : Rat} (h : k.ok m) :
    0 ≤ k.paid ∧ k.paid ≤ m ∧ k.halt = m-k.paid := by
  obtain ⟨hm,hh,hd,hr⟩ := h
  have := box_pos hh
  have := box_pos (hd .zero)
  have := box_pos (hr .zero)
  unfold Branch.paid at *; grind

theorem blind_box {k : Branch} {m : Rat} (h : k.ok m) :
    Box (blind k) k.paid := by
  have h0 := h.2.2.1 .zero
  have h1 := h.2.2.1 .one
  have := box_pos (h.2.2.2 .zero)
  unfold Box Branch.paid blind at *; grind

theorem vis_box {k : Branch} {m : Rat} (b : Bool) (h : k.ok m) :
    Box (orient b k.hvote) (m-k.paid) ∧
    Box (visE b k) k.paid ∧ Box (visC b k) k.paid ∧ Box (visF b k) k.paid := by
  obtain ⟨_,hh,hd,hr⟩ := h
  refine ⟨?_,orient_box b (box_add (hd _) (hr _)),orient_box b (box_add (hd _) (hr _)),
    orient_box b (box_add (hd _) (hr _))⟩
  exact orient_box b (box_mono hh (by grind))

/- Equivalence to a 15-coordinate signed flow, independent of the hidden law. -/
structure Flow where
  d : Rat
  p : Rat
  l : Rat
  r : Rat
  hE : Rat
  hC : Rat
  hF : Rat
  x : Rat
  t : Rat
  y : Rat
  z : Rat
  w : Rat
  uE : Rat
  uC : Rat
  uF : Rat

def Flow.ok (b : Flow) :=
  b.d + b.p ≤ 1 ∧ b.l ≤ b.d ∧ b.r ≤ b.d ∧
  b.hE ≤ b.p ∧ b.hC ≤ b.p ∧ b.hF ≤ b.p ∧
  Box b.x b.l ∧ Box b.t (b.d-b.r) ∧ Box b.y b.r ∧ Box b.z b.r ∧ Box b.w b.r ∧
  Box b.uE b.hE ∧ Box b.uC b.hC ∧ Box b.uF b.hF

def adv (q : Law) (b : Flow) :=
  q.g*b.t + q.A*(b.x+b.y+b.uE) + q.G*(b.z+b.uC) - q.B/2*(b.w+b.uF)

def cost (q : Law) (b : Flow) :=
  b.d + b.p + q.e*b.l + q.a*b.r + q.e*b.hE + q.c*b.hC + q.f*b.hF

def project (s : Script) : Flow :=
  let k := s.data .zero
  let j := s.data .one
  ⟨s.d,s.p,(s.data .lost).paid,(k.paid+j.paid)/2,
    (s.pilot .lost).paid,(s.pilot .zero).paid,(s.pilot .one).paid,
    blind (s.data .lost),(orient false k.hvote+orient true j.hvote)/2,
    (visE false k+visE true j)/2,(visC false k+visC true j)/2,
    (visF false k+visF true j)/2,
    blind (s.pilot .lost),blind (s.pilot .zero),blind (s.pilot .one)⟩

theorem project_ok {s : Script} (h : s.ok) : (project s).ok := by
  obtain ⟨hs,hd,hp⟩ := h
  have := box_pos hs
  have a := (branch_cost (hd .zero)).2.1
  have b := (branch_cost (hd .one)).2.1
  obtain ⟨h0,e0,c0,f0⟩ := vis_box false (hd .zero)
  obtain ⟨h1,e1,c1,f1⟩ := vis_box true (hd .one)
  refine ⟨by dsimp [project]; grind, (branch_cost (hd _)).2.1, by dsimp [project]; grind,
    (branch_cost (hp _)).2.1, (branch_cost (hp _)).2.1,(branch_cost (hp _)).2.1,
    blind_box (hd _),?_,box_avg e0 e1,box_avg c0 c1,box_avg f0 f1,
    blind_box (hp _),blind_box (hp _),blind_box (hp _)⟩
  have ht := box_avg h0 h1
  dsimp [project]
  exact box_mono ht (by grind)

theorem project_adv (q : Law) (s : Script) :
    adv q (project s) = (U q s false + U q s true)/2 := by
  have hE := blind_score q.ee q.ec q.ef (s.data .lost)
  have h1 := blind_score q.ee q.ec q.ef (s.pilot .lost)
  have h2 := blind_score q.ec q.cc q.cf (s.pilot .zero)
  have h3 := blind_score q.ef q.cf q.ff (s.pilot .one)
  have h4 := vis_score q false (s.data .zero)
  have h5 := vis_score q true (s.data .one)
  simp [adv, project, U, Law.A, Law.B, Law.G, shown, orient] at *
  grind

theorem project_cost (q : Law) (s : Script) :
    cost q (project s) = (Q q s false + Q q s true)/2 := by
  simp [project,cost,Q,shown,Law.a]; grind

def askD (m h u : Rat) : Branch :=
  ⟨m-h,h,0,0,fun r => match r with
    | .lost => 0
    | .zero => -u
    | .one => u, fun _ => 0⟩

def askR (m h t y z w : Rat) (b : Bool) : Branch :=
  ⟨m-h,0,h,orient b t,fun _ => 0,fun r => orient b (match r with
    | .lost => y
    | .zero => z
    | .one => w)⟩

def implement (b : Flow) : Script :=
  ⟨b.d,b.p,0,fun r => match r with
    | .lost => askD b.d b.l b.x
    | .zero => askR b.d b.r b.t b.y b.z b.w false
    | .one => askR b.d b.r b.t b.y b.z b.w true,
  fun r => match r with
    | .lost => askD b.p b.hE b.uE
    | .zero => askD b.p b.hC b.uC
    | .one => askD b.p b.hF b.uF⟩

theorem askD_ok {m h u : Rat} (a : h ≤ m) (b : Box u h) : (askD m h u).ok m := by
  refine ⟨by simp [askD,Branch.paid] <;> grind,box_zero (by dsimp [askD]; grind),?_,
    fun _ => box_zero (by simp [askD])⟩
  intro r
  cases r
  · exact box_zero (box_pos b)
  · exact box_neg b
  · exact b

theorem askR_ok {m h t y z w : Rat} (b : Bool) (ht : Box t (m-h))
    (hy : Box y h) (hz : Box z h) (hw : Box w h) :
    (askR m h t y z w b).ok m := by
  refine ⟨by simp [askR,Branch.paid] <;> grind,orient_box b ht,
    fun _ => box_zero (by simp [askR]),?_⟩
  intro r
  cases r
  · exact orient_box b hy
  · exact orient_box b hz
  · exact orient_box b hw

theorem implement_ok {b : Flow} (h : b.ok) : (implement b).ok := by
  obtain ⟨hs,hl,_,he,hc,hf,hx,ht,hy,hz,hw,hE,hC,hF⟩ := h
  refine ⟨box_zero (by dsimp [implement]; grind),?_,?_⟩
  · intro r
    cases r
    · exact askD_ok hl hx
    · exact askR_ok false ht hy hz hw
    · exact askR_ok true ht hy hz hw
  · intro r
    cases r
    · exact askD_ok he hE
    · exact askD_ok hc hC
    · exact askD_ok hf hF

theorem implement_adv (q : Law) (b : Flow) (t : Bool) :
    U q (implement b) t = adv q b := by
  cases t <;> simp [U,adv,implement,row,askD,askR,orient,shown,Law.g,Law.c,Law.f,Law.A,Law.G,Law.B]
    <;> grind

theorem implement_cost (q : Law) (b : Flow) (t : Bool) :
    Q q (implement b) t = cost q b := by
  cases t <;> simp [Q,cost,implement,Law.a,askD,askR,shown,Branch.paid] <;> grind

def Packed (K : Law → Prop) (c : Rat) (v : Law → Rat) :=
  ∃ b : Flow, b.ok ∧ ∀ q, K q → cost q b ≤ c ∧ v q ≤ adv q b

def Online (K : Law → Prop) (c : Rat) (v : Law → Rat) :=
  ∃ s : Script, s.ok ∧ ∀ q, K q → ∀ t, Q q s t ≤ c ∧ v q ≤ U q s t

theorem flow_iff (K : Law → Prop) (c : Rat) (v : Law → Rat) :
    Online K c v ↔ Packed K c v := by
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨project s, project_ok hs, ?_⟩
    intro q hq
    obtain ⟨c0,u0⟩ := h q hq false
    obtain ⟨c1,u1⟩ := h q hq true
    rw [project_adv,project_cost]
    grind
  · rintro ⟨b,hb,h⟩
    refine ⟨implement b,implement_ok hb,?_⟩
    intro q hq t
    rw [implement_adv,implement_cost]
    exact h q hq

theorem same_contrasts {q r : Law} (e : q.e = r.e) (c : q.c = r.c) (f : q.f = r.f)
    (a : q.A = r.A) (b : q.B = r.B) (u : Flow) :
    adv q u = adv r u ∧ cost q u = cost r u := by
  unfold adv cost
  rw [clean_id,clean_id]
  simp [Law.g,Law.a,e,c,f,a,b]

end RobustSwitch
