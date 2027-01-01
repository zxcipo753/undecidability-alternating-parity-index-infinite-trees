module
public import Index.Scalar
public import Index.Scan
@[expose] public section
namespace Index
open scoped Classical
variable {A Q V I : Type} {J : Band}

abbrev Port (J : Band) (Q : Type) := Color J × Q
def readName (e : Env V) : Option V → Nodes := extendEnv e (fun _ => False)

noncomputable def active (B : Test J A Q) (t : Tree A) (S : Finset (Port J Q))
    (names : Port J Q → Option V) (e : Env V) : Arena (Pos Q) where
  step x P := B.delta x.2 (t x.1) (fun z =>
    let a := (z.2.2,z.2.1)
    if a ∈ S then exits J x.1 P z else readName e (names a) (z.1::x.1))
  mono _ _ _ h := B.mono _ _ _ _ (by intro z; dsimp only; split; exact h _ _; exact id)

theorem active_bound (B : Test J A Q) (t : Tree A) (S : Finset (Port J Q))
    (names : Port J Q → Option V) (e : Env V) {n : ℕ}
    (h : ∀ a ∈ S, color J a.1 < n) : Bounded (active B t S names e) n := by
  intro x P Z m
  apply B.mono
  intro z
  dsimp only
  split
  next p => exact m _ (h _ p) _
  next => exact id

def modalFold (b : Bool) (x y : Modal J A V) :=
  Modal.fork b (fun i => if i then x else y)

def modalList (b : Bool) (f : I → Modal J A V) : List I → Modal J A V
  | [] => .test (fun _ => !b)
  | i::l => modalFold b (f i) (modalList b f l)

theorem list_numbered (b : Bool) (f : I → Modal J A V) (r : V → Color J) (l : List I)
    (h : ∀ i, numbered r (f i)) : numbered r (modalList b f l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    intro v
    cases v
    · exact ih
    · exact h i

theorem modal_some (t : Tree A) (e : Env V) (u : Addr) (f : I → Modal J A V) (l : List I) :
    meaning t (modalList true f l) e u ↔ ∃ i ∈ l, meaning t (f i) e u := by
  induction l with
  | nil => simp [modalList,meaning]
  | cons i l ih =>
    change (∃ j : Bool, meaning t (if j then f i else modalList true f l) e u) ↔ _
    simp [ih,or_comm]

theorem modal_all (t : Tree A) (e : Env V) (u : Addr) (f : I → Modal J A V) (l : List I) :
    meaning t (modalList false f l) e u ↔ ∀ i ∈ l, meaning t (f i) e u := by
  induction l with
  | nil => simp [modalList,meaning]
  | cons i l ih =>
    change (∀ j : Bool, meaning t (if j then f i else modalList false f l) e u) ↔ _
    simp [ih,and_comm]

def variableAt (A : Type) (J : Band) : Option V → Modal J A V
  | none => .test (fun _ => false)
  | some v => .ref v

def modalAtom (A : Type) (names : Port J Q → Option V) (z : Atom J Q) : Modal J A V :=
  .next z.1 (variableAt A J (names (z.2.2,z.2.1)))

theorem modal_atom (t : Tree A) (e : Env V) (u : Addr) (names : Port J Q → Option V)
    (z : Atom J Q) : meaning t (modalAtom A names z) e u ↔
      readName e (names (z.2.2,z.2.1)) (z.1::u) := by
  unfold modalAtom
  cases names (z.2.2,z.2.1)
  · exact iff_of_false Bool.false_ne_true id
  · rfl

variable [Fintype A] [Fintype Q]

noncomputable def stepFormula (B : Test J A Q) (names : Port J Q → Option V) (q : Q) :
    Modal J A V :=
  modalList true (fun a : A => modalFold false (.test (fun v => decide (v = a)))
    (modalList true (fun W : Atom J Q → Prop =>
      modalList false (modalAtom A names) ((Finset.univ.filter W).toList))
      (Finset.univ.filter (B.delta q a)).toList)) Finset.univ.toList

theorem step_numbered (B : Test J A Q) (names : Port J Q → Option V)
    (r : V → Color J) (q : Q) : numbered r (stepFormula B names q) := by
  apply list_numbered
  intro a i
  cases i
  · apply list_numbered
    intro W
    apply list_numbered
    intro z
    unfold modalAtom
    cases names (z.2.2,z.2.1) <;> trivial
  · trivial

theorem step_meaning (B : Test J A Q) (names : Port J Q → Option V)
    (q : Q) (t : Tree A) (e : Env V) (u : Addr) :
    meaning t (stepFormula B names q) e u ↔ Win (active B t ∅ names e) true (u,q) := by
  rw [one_step (active_bound B t ∅ names e (n := 0) (by simp))]
  unfold stepFormula
  rw [modal_some]
  let val := fun z : Atom J Q => readName e (names (z.2.2,z.2.1)) (z.1::u)
  have eq : ∀ a (x : Modal J A V), meaning t (modalFold false (.test (fun v => decide (v = a))) x) e u ↔
      t u = a ∧ meaning t x e u := by
    intro a x
    change (∀ i : Bool, meaning t (if i then .test (fun v => decide (v = a)) else x) e u) ↔ _
    rw [Bool.forall_bool]
    change (meaning t x e u ∧ decide (t u = a) = true) ↔ _
    simp [and_comm]
  simp only [eq,modal_some,modal_all,modal_atom,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and,exists_eq_left',active,Finset.notMem_empty,ite_false]
  exact ⟨fun ⟨_,h,m⟩ => B.mono _ _ _ _ m h,fun h => ⟨val,h,fun _ => id⟩⟩

end Index
