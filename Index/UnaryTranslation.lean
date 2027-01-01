module
public import Index.WordCeiling
@[expose] public section
namespace Index
namespace LinearFrame
open scoped Classical
open PrefixTopology SerialProof
set_option maxHeartbeats 1200000
variable {J : Band} {A Q X V : Type}

abbrev Symbol (A : Type) := SlotLetter Unit A
def grows (R : A → A → Prop) (a b : Symbol A) := R a.1 b.1 ∧ a.2 = b.2

def hasNext (M : Frame Unit A X) (x : X) := ∃ y, M.edge () x y

def Step (M : Frame Unit A X) (f : X → X) :=
  (∀ x y, M.edge () x y → y = f x) ∧ ∀ x, ¬ hasNext M x → f x = x

theorem step_exists {M : Frame Unit A X} (h : Slots Unit M) : ∃ f, Step M f := by
  obtain ⟨g,h⟩ := h
  refine ⟨fun x => if hasNext M x then g x () else x,?_,fun _ z => ite_eq_right z⟩
  intro x y a
  obtain ⟨⟨⟩,e⟩ := h x y a
  dsimp only
  rw [ite_eq_left (show hasNext M x from ⟨_,a⟩)]
  exact e

noncomputable def flagged (M : Frame Unit A X) (f : X → X) : Frame Bool (Symbol A) X :=
  ⟨fun x => (M.label x,fun _ => decide (hasNext M x)),fun _ x y => y = f x⟩

def lastNode : Mu J Unit A V := .box () (.atom (fun _ => false))

def stutter : {V : Type} → Mu J Bool (Symbol A) V → Mu J Unit A V
  | _,.atom h => .disj (.conj (.dia () (.atom (fun _ => true))) (.atom (fun x => h (x,fun _ => true))))
      (.conj lastNode (.atom (fun x => h (x,fun _ => false))))
  | _,.var v => .var v
  | _,.conj p q => .conj (stutter p) (stutter q)
  | _,.disj p q => .disj (stutter p) (stutter q)
  | _,.dia _ p | _,.box _ p => .disj (.dia () (stutter p)) (.conj lastNode (stutter p))
  | _,.bind c p => .bind c (stutter p)

theorem stutter_free (p : Mu J Bool (Symbol A) V) (v : V) :
    (stutter p).free v ↔ p.free v := by
  induction p <;> simp_all [stutter,Mu.free,lastNode]

theorem stutter_rank (p : Mu J Bool (Symbol A) V) (r : V → Color J) (n : p.ranked r) :
    (stutter p).ranked r := by
  induction p with
  | atom => exact ⟨⟨trivial,trivial⟩,trivial,trivial⟩
  | var => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i _ n.1,j _ n.2⟩
  | dia _ _ i | box _ _ i => exact ⟨i _ n,trivial,i _ n⟩
  | bind _ _ i => exact ⟨fun _ l => n.1 _ ((stutter_free _ _).mp l),i _ n.2⟩

theorem stutter_order (p : Mu J Bool (Symbol A) V) {R : A → A → Prop}
    (m : p.positive (grows R)) : (stutter p).positive R := by
  induction p with
  | atom h =>
    exact ⟨⟨fun _ _ _ => id,fun a b e => m (a,fun _ => true) (b,fun _ => true) ⟨e,rfl⟩⟩,
      fun _ _ _ => id,fun a b e => m (a,fun _ => false) (b,fun _ => false) ⟨e,rfl⟩⟩
  | var => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i m.1,j m.2⟩
  | dia _ _ i | box _ _ i => exact ⟨i m,fun _ _ _ => id,i m⟩
  | bind _ _ i => exact i m

variable {M : Frame Unit A X} {f : X → X}

theorem last_node (M : Frame Unit A X) (e : Valuation V X) (x : X) :
    interp M (lastNode : Mu J Unit A V) e x ↔ ¬ hasNext M x := by
  simp [lastNode,interp,hasNext]

theorem stutter_next (h : Step M f) (p : Mu J Unit A V) (e : Valuation V X) (x : X) :
    interp M (.disj (.dia () p) (.conj lastNode p)) e x ↔ interp M p e (f x) := by
  change ((∃ y, M.edge () x y ∧ interp M p e y) ∨
    (interp M (lastNode : Mu J Unit A V) e x ∧ interp M p e x)) ↔ _
  rw [last_node]
  constructor
  · rintro (⟨y,b,w⟩|⟨b,w⟩)
    · rwa [← h.1 _ _ b]
    · rwa [h.2 _ b]
  · intro w
    by_cases b : hasNext M x
    · obtain ⟨y,u⟩ := b
      exact .inl ⟨y,u,by rwa [h.1 _ _ u]⟩
    exact .inr ⟨b,by rwa [← h.2 _ b]⟩

theorem stutter_exact (h : Step M f) (p : Mu J Bool (Symbol A) V) :
    interp M (stutter p) = interp (flagged M f) p := by
  induction p with
  | atom l =>
    apply OrderHom.ext
    funext e x
    apply propext
    change ((∃ y, M.edge () x y ∧ true = true) ∧ l (M.label x,fun _ => true) = true ∨
        interp M (lastNode : Mu J Unit A _) e x ∧ l (M.label x,fun _ => false) = true) ↔
        l (M.label x,fun _ => decide (hasNext M x)) = true
    rw [last_node]
    simp only [and_true]
    by_cases a : hasNext M x <;> simp [a,← show hasNext M x = (∃ y, M.edge () x y) from rfl]
  | var => rfl
  | conj _ _ i j | disj _ _ i j =>
    apply OrderHom.ext
    funext e x
    simp only [stutter,interp,OrderHom.coe_mk,i,j]
    rfl
  | dia _ _ i | box _ _ i =>
    apply OrderHom.ext
    funext e x
    apply propext
    rw [stutter,stutter_next h,i]
    simp [interp,flagged]
  | bind _ _ i =>
    apply OrderHom.ext
    funext e
    simp only [stutter,interp,OrderHom.coe_mk,i]
    rfl

end LinearFrame
end Index
