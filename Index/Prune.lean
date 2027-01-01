module
public import Index.FrameCompiler
public import Index.BinaryFrames
@[expose] public section
namespace Index

variable {A X Q V I : Type} {J K : Band} {r : V → Color J} {L : V → Prop}

def Retained (M N : Frame Unit A X) (f : X → I → X) :=
  ∀ x i, M.edge () x (f x i) → N.edge () x (f x i)

theorem retain_player (D : Instructions A Q r L) (M : Frame Unit A X)
    (e : Valuation V X) (b : Bool) :
    ∃ f : X → Q → X, ∀ N, Pruning M N → Retained M N f →
      ∀ z, Win (playFrame D M e) b z → Win (playFrame D N e) b z := by
  obtain ⟨R,h⟩ := uniform (playFrame D M e) b
  let P := fun x q => if b then R.edge (x,q) else fun k y => ¬ R.edge (x,q) k y
  choose f keep using fun x q => D.keep M x q (fun i => e i x) (P x q)
  refine ⟨f,fun N sub ok z w => ⟨⟨R.dom,R.edge,?_,R.stay,R.parity⟩,h z w⟩⟩
  rintro ⟨x,q⟩ d
  have equiv := keep x q N sub (ok x q)
  have old := R.play (x,q) d
  unfold P at equiv
  cases b
  · exact mt equiv.mpr old
  · exact equiv.mp old

variable {p : Mu J Unit A Empty} {q : Mu K Unit A Empty}

def Slots (I : Type) (M : Frame Unit A X) :=
  ∃ f : X → I → X, ∀ x y, M.edge () x y → ∃ i, y = f x i

def Controls (p : Mu J Unit A Empty) (h : p.ranked Empty.elim) :=
  (frameCode p Empty.elim h).State

def controlList (p : Mu J Unit A Empty) (h : p.ranked Empty.elim) : Listing (Controls p h) :=
  (frameCode p Empty.elim h).all

theorem keep_formula (n : p.ranked Empty.elim) (M : Frame Unit A X) (b : Bool) :
    ∃ f : X → Controls p n → X, ∀ N, Pruning M N → Retained M N f →
      ∀ x, Outcome b (interp M p Empty.elim) x → Outcome b (interp N p Empty.elim) x := by
  let a := frameCode p Empty.elim n
  obtain ⟨f,ok⟩ := retain_player a.game M Empty.elim b
  refine ⟨f,fun N sub all x => ?_⟩
  rw [← a.sound M,← a.sound N,frame_outcome,frame_outcome]
  exact ok N sub all _

theorem prune_implication (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim)
    (M : Frame Unit A X) (x : X) (yes : interp M p Empty.elim x) (no : ¬ interp M q Empty.elim x) :
    ∃ N : Frame Unit A X, Pruning M N ∧ Slots (Controls p np ⊕ Controls q nq) N ∧
      interp N p Empty.elim x ∧ ¬ interp N q Empty.elim x := by
  obtain ⟨f,h⟩ := keep_formula np M true
  obtain ⟨g,k⟩ := keep_formula nq M false
  let u := fun y => Sum.elim (f y) (g y)
  let N : Frame Unit A X := ⟨M.label,fun _ y z => M.edge () y z ∧ ∃ i, z = u y i⟩
  have sub : Pruning M N := ⟨rfl,fun _ _ e => e.1⟩
  exact ⟨N,sub,⟨u,fun _ _ e => e.2⟩,
    h N sub (fun _ i t => ⟨t,.inl i,rfl⟩) x yes,
    k N sub (fun _ i t => ⟨t,.inr i,rfl⟩) x no⟩

theorem slots_two (M : Frame Unit A X) : Slots Bool M ↔ degreeTwo M := by
  constructor
  · rintro ⟨f,h⟩ x
    refine ⟨f x false,f x true,fun y e => ?_⟩
    obtain ⟨(_|_),rfl⟩ := h x y e
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    choose f g e using h
    refine ⟨fun x i => if i then g x else f x,fun x y z => ?_⟩
    rcases e x y z with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

end Index
