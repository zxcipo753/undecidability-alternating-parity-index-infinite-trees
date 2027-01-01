module
public import Index.ToModal
@[expose] public section
namespace Index
open scoped Classical
variable {A Q V : Type} {J : Band}

-- A state's rank bounds every priority on a path reaching it. In particular
-- a state reading a parameter of rank c cannot have seen a larger color.
structure OpenGame (J : Band) (A Q V : Type) where
  rank : Q → Color J
  step : Q → A → (V → Prop) → (Atom J Q → Prop) → Prop
  mono : ∀ q a (x y : V → Prop) (P T : Atom J Q → Prop), (∀ v, x v → y v) →
    (∀ z, rank q ≤ rank z.2.1 → z.2.2 ≤ rank z.2.1 → P z → T z) →
    step q a x P → step q a y T

def Scoped (D : OpenGame J A Q V) (r : V → Color J) (L : V → Prop) :=
  ∀ q a (x y : V → Prop) P, (∀ v, L v → D.rank q ≤ r v → x v → y v) →
    D.step q a x P → D.step q a y P

def gameTest (D : OpenGame J A Q V) : Test J (A × (V → Prop)) Q where
  delta q a := D.step q a.1 a.2
  mono _ _ _ _ h := D.mono _ _ _ _ _ _ (fun _ => id) (fun z _ _ => h z)

def labelled (t : Tree A) (e : Env V) : Tree (A × (V → Prop)) :=
  fun u => (t u,fun v => e v u)

def openRun (D : OpenGame J A Q V) (t : Tree A) (e : Env V) := run (gameTest D) (labelled t e)
def succeeds (D : OpenGame J A Q V) (q : Q) (t : Tree A) (e : Env V) : Nodes :=
  fun u => Win (openRun D t e) true (u,q)

theorem open_bound (D : OpenGame J A Q V) (t : Tree A) (e : Env V) :
    Bounded (openRun D t e) (J.lo+J.width) := run_bound _ _

def sideStep (D : OpenGame J A Q V) (b : Bool) (q : Q) (a : A)
    (x : V → Prop) (P : Atom J Q → Prop) :=
  if b then D.step q a x P else ¬ D.step q a (fun v => ¬ x v) (fun z => ¬ P z)

def answers (b : Bool) (e : Env V) (u : Addr) : V → Prop := fun v => Outcome b (e v) u

theorem side_move (D : OpenGame J A Q V) (t : Tree A) (e : Env V) (b : Bool)
    (u : Addr) (q : Q) (P : Val (Pos Q)) :
    Move (openRun D t e) b (u,q) P ↔ sideStep D b q (t u) (answers b e u) (exits J u P) := by
  cases b
  · simp only [Move,openRun,run,gameTest,labelled,sideStep,answers,Outcome,Bool.false_eq_true,
      ite_false,not_not,exits]
    rfl
  · rfl

theorem side_mono {D : OpenGame J A Q V} {b : Bool} {q : Q} {a : A}
    {x y : V → Prop} {P T : Atom J Q → Prop} (m : ∀ v, x v → y v)
    (h : ∀ z, D.rank q ≤ D.rank z.2.1 → z.2.2 ≤ D.rank z.2.1 → P z → T z) :
    sideStep D b q a x P → sideStep D b q a y T := by
  cases b
  · exact fun l w => l (D.mono _ _ _ _ _ _
      (fun v n p => n (m v p)) (fun z i j n p => n (h z i j p)) w)
  · exact D.mono _ _ _ _ _ _ m h

theorem side_scoped {D : OpenGame J A Q V} {b : Bool} {q : Q} {a : A} {r : V → Color J}
    {L : V → Prop} {x y : V → Prop} {P : Atom J Q → Prop} (ok : Scoped D r L)
    (m : ∀ v, L v → D.rank q ≤ r v → x v → y v) :
    sideStep D b q a x P → sideStep D b q a y P := by
  cases b
  · exact fun l w => l (ok _ _ _ _ _ (fun v i j n p => n (m v i j p)) w)
  · exact ok _ _ _ _ _ m

def boost (c : Color J) (z : Atom J Q) : Atom J Q := (z.1,z.2.1,max c z.2.2)

-- On a return at the current node, inline one initial transition.
-- A second immediate return closes a local loop of priority c.
def tie (D : OpenGame J A Q (Option V)) (s : Q) (c : Color J) {r : V → Color J} {L : Option V → Prop}
    (ok : Scoped D (extendEnv r c) L) : OpenGame J A Q V where
  rank q := max c (D.rank q)
  step q a x P :=
    D.step q a (extendEnv x (D.step s a (extendEnv x (EvenP (color J c) = true)) (P ∘ boost c))) P
  mono q a x y P T m h := by
    intro w
    refine D.mono _ _ _ _ _ _ (fun _ => id)
      (fun z i j => h z (max_le_max le_rfl i) (j.trans (le_max_right _ _))) (ok _ _ _ _ _ ?_ w)
    rintro (_|v) _ low
    · apply D.mono
      · rintro (_|i)
        · exact id
        · exact m i
      · intro z _ j
        apply h (boost c z)
        · exact max_le (le_max_left _ _) (low.trans (le_max_left _ _))
        · exact max_le_max le_rfl j
    · exact m v

variable {D : OpenGame J A Q (Option V)} {c : Color J} {r : V → Color J}
    {L : Option V → Prop} (s : Q) (ok : Scoped D (extendEnv r c) L)

theorem tie_scoped (bound : ∀ v, L (some v) → c ≤ r v) :
    Scoped (tie D s c ok) r (fun v => L (some v)) := by
  intro q a x y P m
  apply ok
  rintro (_|v) l h
  · apply ok
    rintro (_|v) l' _
    · exact id
    · exact m v l' (max_le (bound v l') (h.trans (bound v l')))
  · exact m v l (max_le (bound v l) h)

theorem tie_side (b : Bool) (q : Q) (a : A) (x : V → Prop) (P : Atom J Q → Prop) :
    sideStep (tie D s c ok) b q a x P ↔
      sideStep D b q a
        (extendEnv x (sideStep D b s a (extendEnv x (EvenP (color J c) = b)) (P ∘ boost c))) P := by
  cases b
  · have eq : (fun v => ¬ extendEnv x (EvenP (color J c) = false) v) =
        extendEnv (fun v => ¬ x v) (EvenP (color J c) = true) := by
      funext v
      cases v <;> simp [extendEnv]
    simp only [sideStep,tie,Bool.false_eq_true,ite_false,eq,Function.comp_def]
    apply not_congr
    apply iff_of_eq
    apply congrArg (fun z => D.step q a z (fun j => ¬ P j))
    funext v
    cases v <;> simp [extendEnv]
  · rfl

theorem side_extend (b : Bool) (e : Env V) (u : Addr) (U : Nodes) :
    answers b (extendEnv e U) u = extendEnv (answers b e u) (Outcome b U u) := by
  funext v
  cases v <;> rfl

end Index
