module
public import Index.Masked
@[expose] public section
namespace Index
variable {J : Band} {A B V Q : Type}

def Modal.ordered (R : A → A → Prop) : {V : Type} → Modal J A V → Prop
  | _, .test f => respects R f
  | _, .ref _ => True
  | _, .next _ p | _, .bind _ p => p.ordered R
  | _, .fork _ p => ∀ d, (p d).ordered R

theorem unroll_order (R : B → B → Prop) (p : Mu J Unit B V) (h : p.positive R) :
    (unrollMu p).ordered (varyBit R) := by
  induction p with
  | atom => exact fun _ _ r => h _ _ r.2
  | var => trivial
  | conj _ _ i j | disj _ _ i j =>
    intro b
    cases b
    · exact i h.1
    · exact j h.2
  | dia _ _ i | box _ _ i =>
    intro b
    cases b
    · intro a a' m
      simp only [m.1]
      exact id
    · exact fun _ => i h
  | bind _ _ i => exact i h

def OpenGame.ordered (D : OpenGame J A Q V) (R : A → A → Prop) :=
  ∀ q a b, R a b → ∀ e P, D.step q a e P → D.step q b e P

variable (R : A → A → Prop)

theorem tie_order (D : OpenGame J A Q (Option V)) (s : Q) (c : Color J) {r : V → Color J}
    {L : Option V → Prop} (ok : Scoped D (extendEnv r c) L) (h : D.ordered R) :
    (tie D s c ok).ordered R := by
  intro q a b m e P w
  refine D.mono _ _ _ _ _ _ ?_ (fun _ _ _ => id) (h q a b m _ _ w)
  rintro (_|v)
  · exact h s a b m _ _
  · exact id

theorem compile_order (p : Modal J A V) (r : V → Color J) (n : numbered r p)
    (h : p.ordered R) : (compileModal p r n).machine.ordered R := by
  induction p with
  | test => exact fun _ _ _ m _ _ => h _ _ m
  | ref => exact fun _ _ _ _ _ _ => id
  | next d p i =>
    rintro (_|q) a b m e P
    · exact id
    · exact i r n h q a b m e _
  | fork b f i =>
    rintro (_|⟨d,q⟩) a a' m e P
    · exact choice_mono (fun j => i j r (n j) (h j) _ a a' m e _)
    · exact i d r (n d) (h d) q a a' m e _
  | bind c p i =>
    let f := compileModal p (extendEnv r c) n.2
    exact tie_order R f.machine f.start c f.bounds (i _ n.2 h)

theorem from_ordered (p : Modal J A Empty) (n : numbered Empty.elim p) (h : p.ordered R) :
    OrderedLanguage R J (fun t => meaning t p Empty.elim []) := by
  let a := compileModal p Empty.elim n
  exact ⟨_,a.finite,closeGame a.machine,a.start,
    fun q x y m P => compile_order R p _ n h q x y m Empty.elim P,compiled_modal a⟩

end Index
