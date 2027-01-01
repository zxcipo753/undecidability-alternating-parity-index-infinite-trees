module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.KonigLemma
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section
section   namespace Index
def Often (P : ℕ → Prop) := ∀ n, ∃ m, n ≤ m ∧ P m
def Peak (u : ℕ → ℕ) (c : ℕ) :=
  (∃ n, ∀ m ≥ n, u m ≤ c) ∧ Often (fun m => u m = c)
def EvenP (c : ℕ) : Bool := decide (c % 2 = 0)
def Good (b : Bool) (u : ℕ → ℕ) := ∃ c, Peak u c ∧ EvenP c = b
abbrev Val (X : Type) := ℕ → X → Prop
structure Arena (X : Type) where
  step : X → Val X → Prop
  mono : ∀ x P Q, (∀ k y, P k y → Q k y) → step x P → step x Q
variable {X : Type} {b : Bool} {G : Arena X} {x : X}
def Move (G : Arena X) (b : Bool) (x : X) (P : Val X) :=
  if b then G.step x P else ¬ G.step x (fun k y => ¬ P k y)
structure Region (G : Arena X) (b : Bool) where
  dom : X → Prop
  edge : X → Val X
  play : ∀ x, dom x → Move G b x (edge x)
  stay : ∀ x k y, edge x k y → dom y
  parity : ∀ (p : ℕ → X) (c : ℕ → ℕ), (∀ i, edge (p i) (c i) (p (i+1))) → Good b c
def Win (G : Arena X) (b : Bool) (x : X) := ∃ R : Region G b, R.dom x
end Index   end   section   namespace Index
abbrev Addr := List Bool
abbrev Tree (A : Type) := Addr → A
structure Band where
  lo : ℕ
  width : ℕ
  both : 2 ≤ width
def up (J : Band) : Band := ⟨J.lo + 1,J.width,J.both⟩
abbrev Color (J : Band) := Fin J.width
def color (J : Band) (k : Color J) := J.lo + k.val
abbrev Atom (J : Band) (Q : Type) := Bool × Q × Color J
abbrev Pos (Q : Type) := Addr × Q
variable {J : Band} {Q A X Y : Type}
structure Test (J : Band) (A Q : Type) where
  delta : Q → A → (Atom J Q → Prop) → Prop
  mono : ∀ q s (P S : Atom J Q → Prop), (∀ i, P i → S i) → delta q s P → delta q s S
def exits (J : Band) (u : Addr) (P : Val (Pos Q)) (a : Atom J Q) :=
  P (color J a.2.2) (a.1::u,a.2.1)
def run (B : Test J A Q) (t : Tree A) : Arena (Pos Q) where
  step z P := B.delta z.2 (t z.1) (exits J z.1 P)
  mono _ _ _ h := B.mono _ _ _ _ (fun _ => h _ _)
def Accept (B : Test J A Q) (q : Q) (t : Tree A) := Win (run B t) true ([],q)
def Recognizes (J : Band) (L : Tree A → Prop) :=
  ∃ (Q : Type) (_ : Fintype Q) (B : Test J A Q) (q : Q), ∀ t, Accept B q t ↔ L t
end Index   end   section   namespace Index   open scoped Classical
variable {J : Band}
theorem base_lt (J : Band) : 0 < J.width :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) J.both
def base (J : Band) : Color J := ⟨0,base_lt J⟩
end Index   end   section   namespace Index
variable {J : Band}
theorem larger_both (J : Band) : 2 ≤ J.width + 1 :=
  Nat.le_succ_of_le J.both
def larger (J : Band) : Band := ⟨J.lo,J.width+1,larger_both J⟩
end Index   end   section   namespace Index   open scoped Classical
variable {A Q : Type} {J K : Band}
def Supports (B : Test J A Q) (l : List (Color J)) :=
  ∀ q a (P S : Atom J Q → Prop), (∀ x, x.2.2 ∈ l → P x → S x) → B.delta q a P → B.delta q a S
def AtMost (L : Tree A → Prop) (n : ℕ) :=
  ∃ (J : Band) (Q : Type) (_ : Fintype Q) (B : Test J A Q) (q : Q) (l : List (Color J)),
    l.Pairwise (· < ·) ∧ l.length ≤ n ∧ Supports B l ∧ ∀ t, Accept B q t ↔ L t
end Index   end   section   namespace Index
variable {A : Type}
def Minimum (L : Tree A → Prop) (n : ℕ) := AtMost L n ∧ ∀ m < n, ¬ AtMost L m
end Index   end   section   namespace Index
structure MachineRule (Q G : Type) where
  initial : Q
  zero : G
  rule : Q → G → Option (Q × G × Option Bool)
structure Config (Q G : Type) where
  control : Q
  head : ℕ
  tape : ℕ → G
variable {Q G : Type}
def initialConfig (M : MachineRule Q G) : Config Q G :=
  ⟨M.initial,0,fun _ => M.zero⟩
def moveHead (n : ℕ) : Option Bool → ℕ
  | none => n
  | some false => n-1
  | some true => n+1
def stepConfig (M : MachineRule Q G) (c : Config Q G) : Option (Config Q G) :=
  (M.rule c.control (c.tape c.head)).map (fun z =>
    ⟨z.1,moveHead c.head z.2.2,fun i => if i = c.head then z.2.1 else c.tape i⟩)
def computation (M : MachineRule Q G) : ℕ → Option (Config Q G) :=
  Nat.rec (some (initialConfig M)) (fun _ c => c.bind (stepConfig M))
def Halts (M : MachineRule Q G) := ∃ n, computation M n = none
end Index   end   section   namespace Index   open scoped Classical
variable {A V R : Type}
def extendEnv {X : Type} (e : V → X) (z : X) : Option V → X
  | none => z
  | some v => e v
end Index   end   section   namespace Index
variable {A Q V : Type}
structure Listing (Q : Type) where
  states : List Q
  all : ∀ q, q ∈ states
  eq : DecidableEq Q
def listUnit : Listing Unit := ⟨[()],fun _ => List.mem_cons_self,inferInstance⟩
end Index   end   section   namespace Index
variable {A Q V I : Type}
def assignments [DecidableEq I] : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i :: l => [false,true].flatMap (fun b =>
     (assignments l).map (fun f j => if j = i then b else f j))
theorem assignments_cover [DecidableEq I] (l : List I) (v : I → Bool) :
    ∃ w ∈ assignments l, ∀ z ∈ l, w z = v z := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons i l ih =>
    obtain ⟨f,m,e⟩ := ih
    refine ⟨fun j => if j = i then v i else f j,List.mem_flatMap.mpr
      ⟨v i,by cases v i <;> simp,List.mem_map.mpr ⟨f,m,rfl⟩⟩,?_⟩
    intro z h
    change (if z = i then v i else f z) = v z
    split
    next hz => rw [hz]
    next hz => exact e z ((List.mem_cons.mp h).resolve_left hz)
end Index   end   section   namespace Index
variable {J : Band} {Q A X : Type}
abbrev NPTA (J : Band) (A Q : Type) := Q → A → Color J → (Bool → Q) → Prop
def Down (p : ℕ → Addr) := ∀ i, ∃ d, p (i+1) = d :: p i
def NRun (D : NPTA J A Q) (q : Q) (t : Tree A) :=
  ∃ (s : Tree Q) (c : Tree (Color J)), s [] = q ∧
    (∀ u, D (s u) (t u) (c u) (fun d => s (d::u))) ∧
    ∀ p, Down p → Good true (fun i => color J (c (p i)))
end Index   end   section   namespace Index
variable {Q X Y : Type}
def listPair (x : Listing X) (y : Listing Y) : Listing (X × Y) := by
  letI := x.eq
  letI := y.eq
  exact ⟨x.states.flatMap (fun a => y.states.map (Prod.mk a)),fun z =>
    List.mem_flatMap.mpr ⟨z.1,x.all _,List.mem_map.mpr ⟨z.2,y.all _,rfl⟩⟩,inferInstance⟩
def listBool : Listing Bool := ⟨[false,true],by rintro (_|_) <;> simp,inferInstance⟩
def listFin (n : ℕ) : Listing (Fin n) := ⟨List.finRange n,List.mem_finRange,inferInstance⟩
@[instance_reducible] def enumerated (x : Listing X) : Fintype X :=
  letI := x.eq
  Fintype.ofList x.states x.all
def listBits (x : Listing X) : Listing (X → Bool) := by
  letI := x.eq
  letI := enumerated x
  refine ⟨assignments x.states,?_,inferInstance⟩
  intro v
  obtain ⟨w,m,e⟩ := assignments_cover x.states v
  exact (funext (fun i => e i (x.all i)) : w = v) ▸ m
end Index   end   section   namespace Index
variable {A Q : Type} {J : Band} {n : ℕ}
abbrev Matrix (J : Band) (A : Type) (n : ℕ) :=
  Fin n × A × (Atom J (Fin n) → Bool) → Bool
def matrixTest (rel : A → A → Bool) (m : Matrix J A n) : Test J A (Fin n) where
  delta q a P := ∃ b v, rel b a = true ∧ m (q,b,v) = true ∧ ∀ z, v z = true → P z
  mono _ _ _ _ h := fun ⟨b,v,r,y,w⟩ => ⟨b,v,r,y,fun z a => h z (w z a)⟩
end Index   end   section   namespace Index
variable {Q A : Type}
abbrev Rule (n : ℕ) := Fin n × Bool × Fin n × Fin n
structure InputCode where
  band : Band
  size : ℕ
  start : Fin size
  priority : List (Color band)
  rows : List (Rule size)
def inputColor (d : InputCode) (x : Fin d.size) :=
  d.priority[x.val]?.getD (base d.band)
def inputRules (d : InputCode) : NPTA d.band Bool (Fin d.size) :=
  fun x a c f => c = inputColor d x ∧ (x,a,f false,f true) ∈ d.rows
def inputLanguage (d : InputCode) : Tree Bool → Prop := NRun (inputRules d) d.start
def stateNumber (s : Listing Q) (q : Q) : Fin s.states.length :=
  letI := s.eq
  ⟨s.states.idxOf q,List.idxOf_lt_length_of_mem (s.all q)⟩
end Index   end   section   namespace Index
abbrev NumericInput := ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × Bool × ℕ × ℕ)
def boundedIndex (n : ℕ) (pos : 0 < n) (v : ℕ) : Fin n := ⟨v % n,Nat.mod_lt _ pos⟩
def loadRow (n : ℕ) (pos : 0 < n) (r : ℕ × Bool × ℕ × ℕ) : Rule n :=
  (boundedIndex n pos r.1,r.2.1,boundedIndex n pos r.2.2.1,boundedIndex n pos r.2.2.2)
theorem loadInput_pos {w : ℕ} (hw : 2 ≤ w) : 0 < w :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hw
def loadInput (r : NumericInput) : Option InputCode :=
  let (k,w,n,q,h,l) := r
  if v : 2 ≤ w ∧ 0 < n then
    some (InputCode.mk ⟨k,w,v.1⟩ n (boundedIndex n v.2 q)
      (h.map (boundedIndex w (loadInput_pos v.1)))
      (l.map (loadRow n v.2)))
  else none
def readInput (n : ℕ) : Option InputCode :=
  (Encodable.decode n : Option NumericInput).bind loadInput
def NumericalIndex (J : Band) (n : ℕ) :=
  ∃ d, readInput n = some d ∧ Recognizes J (inputLanguage d)
end Index   end   section   namespace Index   namespace Compile
variable {A X : Type}
structure FiniteTest (A : Type) where
  band : Band
  count : ℕ
  start : Fin count
  bits : Matrix band A count
def same (al : Listing A) (a b : A) :=
  letI := al.eq
  decide (a = b)
def language (al : Listing A) (d : FiniteTest A) :=
  Accept (matrixTest (same al) d.bits) d.start
def columnsList (al : Listing A) (J : Band) (n : ℕ) :=
  listPair (listFin n) (listPair al
    (listBits (listPair listBool (listPair (listFin n) (listFin J.width)))))
def fetch (s : Listing X) (l : List Bool) (x : X) :=
  l[(stateNumber s x).val]?.getD false
abbrev TapeCode := ℕ × ℕ × ℕ × ℕ × List Bool
def restore (al : Listing A) (r : TapeCode) : Option (FiniteTest A) :=
  let (k,w,n,q,l) := r
  if h : 2 ≤ w ∧ 0 < n then
    And.casesOn (motive := fun _ => Option (FiniteTest A)) h fun hw hn =>
      let J : Band := ⟨k,w,hw⟩
      some (FiniteTest.mk J n (boundedIndex _ hn q) (fetch (columnsList al J n) l))
  else none
def readNumber (al : Listing A) (n : ℕ) : Option (FiniteTest A) :=
  (Encodable.decode n : Option TapeCode).bind (restore al)
def meaningOf (al : Listing A) (n : ℕ) (t : Tree A) :=
  ∃ d, readNumber al n = some d ∧ language al d t
end Compile   end Index   end   section   namespace Index   namespace Effective
variable {A Q : Type}
def letterId (al : Listing A) (a : A) := (stateNumber al a).val
end Effective   end Index   end   section   namespace Index   namespace Effective   open Compile
abbrev Duo := ℕ × ℕ
end Effective   end Index   end   section   namespace Index   namespace Effective   open Compile
def AlternatingIndex (J : Band) (n : ℕ) := Recognizes J (meaningOf listBool n)
end Effective   end Index   end   section   namespace Index   namespace Effective   open Compile
def AtBand (K : Band) (j : ℕ) :=
  ∃ d, readNumber listBool j = some d ∧ d.band = K
end Effective   end Index   end   section   namespace Index   namespace Effective   namespace Uniform   open Compile   open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
def code {T : Type} [Primcodable T] (v : T) := Encodable.encode v
end Uniform   end Effective   end Index   end   section   namespace Index   namespace Effective   namespace Uniform   open Compile   open scoped Classical
set_option maxHeartbeats 1000000
variable {J K : Band}
def Complete (P : ℕ → Prop) :=
  REPred P ∧ (∀ p : ℕ → Prop, REPred p → p ≤₀ P) ∧ ¬ ComputablePred P
theorem main_theorem (width : 3 ≤ J.width) : Complete (NumericalIndex J) := by sorry
theorem first_interval : Complete (NumericalIndex ⟨0,3,by decide⟩) := by sorry
theorem alternating_complete (width : 3 ≤ J.width) : Complete (AlternatingIndex J) := by sorry
def WidthPromise (J : Band) (z : Duo) :=
  AtBand (larger J) z.1 ∧ AtBand (larger (up J)) z.2 ∧
  meaningOf listBool z.1 = meaningOf listBool z.2 ∧ ¬ AlternatingIndex (up J) z.1 ∧
  (Minimum (meaningOf listBool z.1) J.width ∨ Minimum (meaningOf listBool z.1) (J.width+1))
theorem width_undecidable (width : 3 ≤ J.width) :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z, WidthPromise J z →
      (D z ↔ Minimum (meaningOf listBool z.1) J.width) := by sorry
end Uniform   end Effective   end Index   end   section   namespace Index
structure Frame (D A X : Type) where
  label : X → A
  edge : D → X → X → Prop
inductive Mu (J : Band) (D A : Type) : Type → Type 1 where
  | atom {V : Type} (p : A → Bool) : Mu J D A V
  | var {V : Type} (v : V) : Mu J D A V
  | conj {V : Type} (p q : Mu J D A V) : Mu J D A V
  | disj {V : Type} (p q : Mu J D A V) : Mu J D A V
  | dia {V : Type} (d : D) (p : Mu J D A V) : Mu J D A V
  | box {V : Type} (d : D) (p : Mu J D A V) : Mu J D A V
  | bind {V : Type} (c : Color J) (p : Mu J D A (Option V)) : Mu J D A V
variable {J : Band} {D A V X Y : Type}
def Mu.free : {V : Type} → Mu J D A V → V → Prop
  | _, .atom _, _ => False
  | _, .var v, w => v = w
  | _, .conj p q, w | _, .disj p q, w => p.free w ∨ q.free w
  | _, .dia _ p, w | _, .box _ p, w => p.free w
  | _, .bind _ p, w => p.free (some w)
def Mu.ranked : {V : Type} → Mu J D A V → (V → Color J) → Prop
  | _, .atom _, _ | _, .var _, _ => True
  | _, .conj p q, r | _, .disj p q, r => p.ranked r ∧ q.ranked r
  | _, .dia _ p, r | _, .box _ p, r => p.ranked r
  | _, .bind c p, r =>
    (∀ v, p.free (some v) → c ≤ r v) ∧ p.ranked (extendEnv r c)
abbrev Preds (X : Type) := X → Prop
abbrev Valuation (V X : Type) := V → Preds X
noncomputable def muFix (b : Bool) (f : Preds X →o Preds X) : Preds X :=
  if b then f.gfp else f.lfp
def bindMap (f : Valuation (Option V) X →o Preds X) (e : Valuation V X) : Preds X →o Preds X :=
  ⟨fun z => f (extendEnv e z),fun _ _ h => f.monotone
    (by intro i; cases i; exact h; exact le_rfl)⟩
theorem fix_monotone (b : Bool) {f g : Preds X →o Preds X} (le : f ≤ g) :
    muFix b f ≤ muFix b g := by
  cases b
  · exact OrderHom.lfp.monotone le
  · exact OrderHom.gfp.monotone le
noncomputable def interp (M : Frame D A X) :
    {V : Type} → Mu J D A V → Valuation V X →o Preds X
  | _, .atom p => ⟨fun _ x => p (M.label x),fun _ _ _ => le_rfl⟩
  | _, .var v => ⟨fun e => e v,fun _ _ h => h v⟩
  | _, .conj p q => ⟨fun e x => interp M p e x ∧ interp M q e x,
    fun _ _ h x a => ⟨(interp M p).monotone h x a.1,(interp M q).monotone h x a.2⟩⟩
  | _, .disj p q => ⟨fun e x => interp M p e x ∨ interp M q e x,
    fun _ _ h x => Or.imp ((interp M p).monotone h x) ((interp M q).monotone h x)⟩
  | _, .dia d p => ⟨fun e x => ∃ y, M.edge d x y ∧ interp M p e y,
    fun _ _ h _ t => Exists.imp (fun y a => ⟨a.1,(interp M p).monotone h y a.2⟩) t⟩
  | _, .box d p => ⟨fun e x => ∀ y, M.edge d x y → interp M p e y,
    fun _ _ h _ a y t => (interp M p).monotone h y (a y t)⟩
  | _, .bind c p => ⟨fun e => muFix (EvenP (color J c)) (bindMap (interp M p) e),
    fun _ _ h => fix_monotone _ (fun _ => (interp M p).monotone
      (by intro i; cases i; exact le_rfl; exact h _))⟩
end Index   end   section   namespace Index   open scoped Classical
variable {A B X : Type}
def degreeTwo (M : Frame Unit B X) :=
  ∀ x, ∃ y z, ∀ w, M.edge () x w → w = y ∨ w = z
end Index   end   section   namespace Index
variable {J : Band} {A B D V X : Type}
def respects (R : A → A → Prop) (f : A → Bool) := ∀ a b, R a b → f a = true → f b = true
def Mu.positive (R : A → A → Prop) : {V : Type} → Mu J D A V → Prop
  | _, .atom p => respects R p
  | _, .var _ => True
  | _, .conj p q | _, .disj p q => p.positive R ∧ q.positive R
  | _, .dia _ p | _, .box _ p | _, .bind _ p => p.positive R
end Index   end   section   namespace Index
variable {A I X : Type} {J K : Band}
variable {p : Mu J Unit A Empty} {q : Mu K Unit A Empty}
def InClass (binary finiteOnly : Bool) (M : Frame Unit A X) :=
  (binary = true → degreeTwo M) ∧ (finiteOnly = true → Finite X)
def FrameEquivalent (binary finiteOnly : Bool) (p : Mu J Unit A Empty) (q : Mu K Unit A Empty) :=
  ∀ (X : Type) (M : Frame Unit A X), InClass binary finiteOnly M → ∀ x,
    interp M p Empty.elim x ↔ interp M q Empty.elim x
end Index   end   section   namespace Index
variable {J : Band} {A B V X : Type}
def FrameIncreasing (binary finiteOnly : Bool) (p : Mu J Unit Bool Empty) :=
  ∀ (X : Type) (M N : Frame Unit Bool X), InClass binary finiteOnly M → M.edge = N.edge →
    (∀ x, M.label x ≤ N.label x) → ∀ x, interp M p Empty.elim x → interp N p Empty.elim x
end Index   end   section   namespace Index   namespace Effective   namespace Uniform   open Compile   open scoped Classical
set_option maxHeartbeats 1000000
variable {A Q H : Type}
abbrev Move := ℕ × ℕ × Option Bool
abbrev Program := ℕ × ℕ × List (Duo × Option Move)
variable (s : Listing Q) (g : Listing H) (M : MachineRule Q H)
def operation (z : Q × H × Option Bool) : Move := (letterId s z.1,letterId g z.2.1,z.2.2)
def machine (s : Listing Q) (g : Listing H) (M : MachineRule Q H) : Program :=
  (letterId s M.initial,letterId g M.zero,((listPair s g).states.map fun z =>
    ((letterId s z.1,letterId g z.2),(M.rule z.1 z.2).map (operation s g))))
end Uniform   end Effective   end Index   end   section   namespace Index   namespace SyntaxCode   open Compile Effective Effective.Uniform   open scoped Classical
set_option maxHeartbeats 1200000
variable {J : Band} {A V : Type}
abbrev Entry := ℕ × List (ℕ × ℕ) × Bool × Bool
def node (j a b : ℕ) := Effective.Uniform.code (j,a,b)
def leaf (i : ℕ) (b : Bool) : Entry := (node 0 i 0,[],true,b)
def ref (i : ℕ) : Entry := (node 1 i 0,[(i,0)],true,true)
def fork (j : ℕ) (p q : Entry) : Entry :=
  (node j p.1 q.1,p.2.1 ++ q.2.1,p.2.2.1 && q.2.2.1,p.2.2.2 && q.2.2.2)
def unary (j : ℕ) (p : Entry) : Entry := (node j p.1 0,p.2)
def capture (c : ℕ) (p : Entry) : Entry :=
  (node 6 c p.1, (p.2.1.filter (fun a => !(decide (a.1 = 0)))).map
      (fun a => (a.1-1,bif decide (a.2 ≤ c) then c else a.2)),
    p.2.2.1 && p.2.1.all (fun a => !(decide (a.1 = 0)) || decide (a.2 ≤ c)),p.2.2.2)
def names (e : V → ℕ) (x : Option V) : ℕ :=
  Option.casesOn x 0 (fun v => e v + 1)
variable (al : Listing A) (R : A → A → Prop)
noncomputable def literal (p : A → Bool) := leaf (letterId (listBits al) p) (decide (respects R p))
noncomputable def write : {V : Type} → (V → ℕ) → Mu J Unit A V → Entry
  | _, _, .atom p => literal al R p
  | _, e, .var v => ref (e v)
  | _, e, .conj p q => fork 2 (write e p) (write e q)
  | _, e, .disj p q => fork 3 (write e p) (write e q)
  | _, e, .dia _ p => unary 4 (write e p)
  | _, e, .box _ p => unary 5 (write e p)
  | _, e, .bind c p => capture c.val (write (names e) p)
end SyntaxCode   end Index   end   section   namespace Index   namespace SyntaxCode   open Compile Effective Effective.Uniform   open scoped Classical
set_option maxHeartbeats 1200000
variable {J : Band} {A V : Type}
variable (al : Listing A) (R : A → A → Prop)
noncomputable def number (p : Mu J Unit A Empty) := (write al R Empty.elim p).1
end SyntaxCode   end Index   end   section   namespace Index   namespace SyntaxCode   open Compile Effective Effective.Uniform   open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}
variable (al : Listing A) (R : A → A → Prop)
def Expressible (binary fin : Bool) (K : Band) (positiveOnly : Bool)
    (p : Mu J Unit A Empty) :=
  ∃ q : Mu K Unit A Empty, q.ranked Empty.elim ∧ (positiveOnly = true → q.positive R) ∧
    FrameEquivalent binary fin q p
def Problem (binary fin : Bool) (J K : Band) (positiveOnly : Bool) (k : ℕ) :=
  ∃ p : Mu J Unit A Empty, number al R p = k ∧ p.ranked Empty.elim ∧
    Expressible R binary fin K positiveOnly p
end SyntaxCode   end Index   end   section   namespace Index   namespace SyntaxCode   open Compile Effective Effective.Uniform   open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band}
def MonotoneInput (binary fin : Bool) (J : Band) (k : ℕ) :=
  ∃ p : Mu J Unit Bool Empty,
    number listBool (· ≤ ·) p = k ∧ p.ranked Empty.elim ∧ FrameIncreasing binary fin p
def PositiveProblem (binary fin : Bool) (J : Band) (k : ℕ) :=
  MonotoneInput binary fin J k ∧ Problem listBool (· ≤ ·) binary fin J J true k
end SyntaxCode   end Index   end   section   namespace Index   namespace SyntaxCode   open Compile Effective Effective.Uniform   open scoped Classical
set_option maxHeartbeats 450000
variable {J K : Band} {A V X I : Type}
def coordinates (J : Band) := (J.lo,J.width-2)
variable (al : Listing A) (R : A → A → Prop)
noncomputable def coded (p : Mu J Unit A Empty) :=
  Effective.Uniform.code (coordinates J,number al R p)
def GeneralIndex (binary fin : Bool) (K : Band) (i : ℕ) :=
  ∃ (J : Band) (p : Mu J Unit A Empty), coded al R p = i ∧ p.ranked Empty.elim ∧
    Expressible R binary fin K false p
end SyntaxCode   end Index   end   section   namespace Index   namespace SyntaxCode   open Compile Effective Effective.Uniform   open scoped Classical
set_option maxHeartbeats 3000000
variable {J : Band}
theorem modal_index_all (width : 3 ≤ J.width) (binary fin : Bool) :
    Complete (GeneralIndex listUnit Eq binary fin J) := by sorry
theorem positive_all (width : 3 ≤ J.width) (binary fin : Bool) :
    Complete (PositiveProblem binary fin J) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
      ∀ k, MonotoneInput binary fin J k → (D k ↔ Problem listBool (· ≤ ·) binary fin J J true k) := by sorry
end SyntaxCode   end Index   end   section   namespace Index   namespace SyntaxCode   open scoped Classical
set_option maxHeartbeats 1500000
variable {J K : Band} {A V : Type}
abbrev Depths (V : Type) := V → Bool × ℕ
def extendDepth (v : Bool × ℕ) (b : Bool) := if v.1 = b then v.2 else v.2 + 1
def endsHere (d : Depths V) (b : Bool) (p : Mu J Unit A (Option V)) (k : ℕ) :=
  k = 1 ∨ ∃ v, p.free (some v) ∧ k = extendDepth (d v) b
def Blocks (n : ℕ) : {V : Type} → Depths V → Mu J Unit A V → Prop
  | _,_,.atom _ | _,_,.var _ => True
  | _,d,.conj p q | _,d,.disj p q => Blocks n d p ∧ Blocks n d q
  | _,d,.dia _ p | _,d,.box _ p => Blocks n d p
  | _,d,.bind c p =>
    let b := EvenP (color J c)
    ∃ k, endsHere d b p k ∧ (∀ j, endsHere d b p j → j ≤ k) ∧ k ≤ n ∧
      Blocks n (extendEnv d (b,k)) p
end SyntaxCode   end Index   end   section   namespace Index   namespace OrderedGraph   open scoped Classical
set_option maxHeartbeats 1500000
variable {J K G : Band} {X A I Q Z : Type}
open SyntaxCode Effective Effective.Uniform Compile
def InBand (binary : Bool) (K : Band) (positiveOnly fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ q : Mu K Unit Bool Empty, q.ranked Empty.elim ∧
    (positiveOnly = true → q.positive (· ≤ ·)) ∧ FrameEquivalent binary fin q p
def MinimumWidth (binary : Bool) (k : ℕ) (positiveOnly fin : Bool) (p : Mu J Unit Bool Empty) :=
  (∃ K, K.width = k ∧ InBand binary K positiveOnly fin p) ∧
    ∀ K, K.width < k → ¬ InBand binary K positiveOnly fin p
def AtDepth (binary : Bool) (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ (I : Band) (q : Mu I Unit Bool Empty), Blocks n Empty.elim q ∧
    (b = true → q.positive (· ≤ ·)) ∧ FrameEquivalent binary fin q p
def MinimumBlocks (binary : Bool) (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  AtDepth binary n b fin p ∧ ∀ m < n, ¬ AtDepth binary m b fin p
end OrderedGraph   end Index   end   section   namespace Index   namespace OrderedGraph   open SyntaxCode Effective Effective.Uniform   open scoped Classical
set_option maxHeartbeats 1800000
variable {J G : Band} {binary fin : Bool} {n k : ℕ}
def FrameCosts (binary fin : Bool) (n k : ℕ) (a : Mu J Unit Bool Empty) :=
  MinimumWidth binary n false fin a ∧ MinimumBlocks binary n false fin a ∧
  MinimumWidth binary k true fin a ∧ MinimumBlocks binary k true fin a
def CostPair (J G : Band) (binary fin : Bool) (k : ℕ) (z : Duo) :=
  ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
    number listBool (· ≤ ·) a = z.1 ∧ number listBool (· ≤ ·) b = z.2 ∧
    a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧
    FrameEquivalent binary fin b a ∧ FrameIncreasing binary fin a ∧ FrameIncreasing binary fin b ∧
    FrameCosts binary fin J.width k a ∧ FrameCosts binary fin J.width k b
theorem costframes_undecidable (width : 3 ≤ J.width) (lt : J.width < G.width)
    (binary fin : Bool) :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z,
      (CostPair J G binary fin J.width z ∨ CostPair J G binary fin G.width z) →
      (D z ↔ CostPair J G binary fin J.width z) := by sorry
theorem costframes (width : 3 ≤ J.width) (lt : J.width < G.width) (binary : Bool) :
    (∃ f : ℕ → Duo, Computable f ∧ ∀ (S T : Type) (s : Listing S) (t : Listing T)
      (M : MachineRule S T),
      let z := f (Effective.Uniform.code (machine s t M))
      ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
        number listBool (· ≤ ·) a = z.1 ∧ number listBool (· ≤ ·) b = z.2 ∧
        a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ ∀ fin,
          FrameEquivalent binary fin b a ∧ FrameIncreasing binary fin a ∧ FrameIncreasing binary fin b ∧
          (Halts M ↔ InBand binary J true fin a) ∧
          FrameCosts binary fin J.width (if Halts M then J.width else G.width) a ∧
          FrameCosts binary fin J.width (if Halts M then J.width else G.width) b) ∧
    ∀ fin, ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z,
      (CostPair J G binary fin J.width z ∨ CostPair J G binary fin G.width z) →
      (D z ↔ CostPair J G binary fin J.width z) := by sorry
end OrderedGraph   end Index   end
