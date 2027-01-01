module
public import Index.FixedPoints
public import Index.Diagonal
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A V R : Type}

-- The most recent binder is none. Each surrounding name acquires one
-- some constructor, so the copies used in substitution remain disjoint.
inductive Modal (J : Band) (A : Type) : Type → Type 1 where
  | test {V : Type} (p : A → Bool) : Modal J A V
  | ref {V : Type} (v : V) : Modal J A V
  | fork {V : Type} (b : Bool) (f : Bool → Modal J A V) : Modal J A V
  | next {V : Type} (d : Bool) (x : Modal J A V) : Modal J A V
  | bind {V : Type} (c : Color J) (x : Modal J A (Option V)) : Modal J A V

def extendEnv {X : Type} (e : V → X) (z : X) : Option V → X
  | none => z
  | some v => e v

def uses : {V : Type} → Modal J A V → V → Prop
  | _, .test _, _ => False
  | _, .ref v, w => v = w
  | _, .fork _ f, w => ∃ i, uses (f i) w
  | _, .next _ x, w => uses x w
  | _, .bind _ x, w => uses x (some w)

def numbered : {V : Type} → (V → Color J) → Modal J A V → Prop
  | _, _, .test _ => True
  | _, _, .ref _ => True
  | _, r, .fork _ f => ∀ i, numbered r (f i)
  | _, r, .next _ x => numbered r x
  | _, r, .bind c x =>
    (∀ v, uses x (some v) → c ≤ r v) ∧ numbered (extendEnv r c) x

abbrev Nodes := Addr → Prop
abbrev Env (V : Type) := V → Nodes

noncomputable def fixed (b : Bool) (f : Nodes →o Nodes) : Nodes :=
  if b then f.gfp else f.lfp

theorem fixed_mono (b : Bool) {f g : Nodes →o Nodes} (h : f ≤ g) : fixed b f ≤ fixed b g := by
  cases b
  · exact OrderHom.lfp.monotone h
  · exact OrderHom.gfp.monotone h

def bindBody (f : Env (Option V) →o Nodes) (e : Env V) : Nodes →o Nodes where
  toFun x := f (extendEnv e x)
  monotone' _ _ h := f.monotone (by intro v; cases v; exact h; exact le_rfl)

noncomputable def meaning (t : Tree A) : {V : Type} → Modal J A V → Env V →o Nodes
  | _, .test p => ⟨fun _ u => p (t u),fun _ _ _ => le_rfl⟩
  | _, .ref v => ⟨fun e => e v,fun _ _ h => h v⟩
  | _, .fork b f => ⟨fun e u => chooseAt b (fun i => meaning t (f i) e u),
      fun _ _ h u => choice_mono (fun i => (meaning t (f i)).monotone h u)⟩
  | _, .next d x => ⟨fun e u => meaning t x e (d::u),
      fun _ _ h u => (meaning t x).monotone h (d::u)⟩
  | _, .bind c x => ⟨fun e => fixed (EvenP (color J c)) (bindBody (meaning t x) e),
      fun _ _ h => fixed_mono _ (fun _ => (meaning t x).monotone
        (by intro i; cases i; exact le_rfl; exact h _))⟩

def ClosedLanguage (J : Band) (L : Tree A → Prop) :=
  ∃ x : Modal J A Empty, numbered Empty.elim x ∧ ∀ t, meaning t x Empty.elim [] ↔ L t

def renameVar {V R : Type} (f : V → R) : Modal J A V → Modal J A R
  | .test p => .test p
  | .ref v => .ref (f v)
  | .fork b x => .fork b (fun i => renameVar f (x i))
  | .next d x => .next d (renameVar f x)
  | .bind c x => .bind c (renameVar (Option.map f) x)

theorem bind_congr {f : Env (Option V) →o Nodes} {g : Env (Option R) →o Nodes} {e : Env V} {z : Env R}
    (b : Bool) (h : ∀ w, f (extendEnv e w) = g (extendEnv z w)) :
    fixed b (bindBody f e) = fixed b (bindBody g z) :=
  congrArg (fixed b) (OrderHom.ext _ _ (funext h))

theorem rename_meaning (t : Tree A) (x : Modal J A V) (f : V → R) (e : Env R) :
    meaning t (renameVar f x) e = meaning t x (e ∘ f) := by
  induction x generalizing R with
  | test => rfl
  | ref => rfl
  | fork b x ih => simp only [renameVar,meaning,OrderHom.coe_mk,ih]; rfl
  | next d x ih => simp only [renameVar,meaning,OrderHom.coe_mk,ih]; rfl
  | bind c x ih =>
    simp only [renameVar,meaning]
    apply bind_congr
    intro w
    rw [ih]
    congr 1
    funext i
    cases i <;> rfl

def raised (f : V → Modal J A R) : Option V → Modal J A (Option R)
  | none => .ref none
  | some v => renameVar some (f v)

def replaceVar {V R : Type} (f : V → Modal J A R) : Modal J A V → Modal J A R
  | .test p => .test p
  | .ref v => f v
  | .fork b x => .fork b (fun i => replaceVar f (x i))
  | .next d x => .next d (replaceVar f x)
  | .bind c x => .bind c (replaceVar (raised f) x)

theorem replace_meaning (t : Tree A) (x : Modal J A V) (f : V → Modal J A R) (e : Env R) :
    meaning t (replaceVar f x) e = meaning t x (fun v => meaning t (f v) e) := by
  induction x generalizing R with
  | test => rfl
  | ref => rfl
  | fork b x ih => simp only [replaceVar,meaning,OrderHom.coe_mk,ih]; rfl
  | next d x ih => simp only [replaceVar,meaning,OrderHom.coe_mk,ih]; rfl
  | bind c x ih =>
    simp only [replaceVar,meaning]
    apply bind_congr
    intro w
    rw [ih]
    congr 1
    funext i
    cases i with
    | none => rfl
    | some i => exact rename_meaning t (f i) some (extendEnv e w)

end Index
