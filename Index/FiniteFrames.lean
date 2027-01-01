module
public import Index.SlotFormula
public import Index.SerialOrder
@[expose] public section
namespace Index

variable {A I X : Type} {J K : Band}
variable {p : Mu J Unit A Empty} {q : Mu K Unit A Empty}

def InClass (binary finiteOnly : Bool) (M : Frame Unit A X) :=
  (binary = true → degreeTwo M) ∧ (finiteOnly = true → Finite X)

def FrameImplies (binary finiteOnly : Bool) (p : Mu J Unit A Empty) (q : Mu K Unit A Empty) :=
  ∀ (X : Type) (M : Frame Unit A X), InClass binary finiteOnly M → ∀ x,
    interp M p Empty.elim x → interp M q Empty.elim x

def FrameEquivalent (binary finiteOnly : Bool) (p : Mu J Unit A Empty) (q : Mu K Unit A Empty) :=
  ∀ (X : Type) (M : Frame Unit A X), InClass binary finiteOnly M → ∀ x,
    interp M p Empty.elim x ↔ interp M q Empty.elim x

def SlotImplies (l : Listing I) (p : Mu J Unit A Empty) (q : Mu K Unit A Empty) :=
  ∀ t, interp (slotTree l t) p Empty.elim [] → interp (slotTree l t) q Empty.elim []

theorem slot_implies (l : Listing I) (h : SlotImplies l p q)
    (M : Frame Unit A X) (s : Slots I M) (x : X) :
    interp M p Empty.elim x → interp M q Empty.elim x := by
  obtain ⟨t,R,a,r⟩ := model_tree l M x s
  exact fun v => (bisim_closed a q r).mp (h t ((bisim_closed a p r).mpr v))

theorem finite_slot_failure (l : Listing I) (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim)
    (no : ¬ SlotImplies l p q) :
    ∃ (Y : Type) (_ : Fintype Y) (M : Frame Unit A Y) (x : Y), Slots I M ∧
      interp M p Empty.elim x ∧ ¬ interp M q Empty.elim x := by
  unfold SlotImplies at no
  push Not at no
  let d := conjoin (slotPresentation l p np) (negatePresentation (slotPresentation l q nq))
  obtain ⟨Y,f,t,⟨x,g,a,rfl⟩,yes,bad⟩ := regular_tree (presentable.mp ⟨d⟩) no
  have b := slot_fold l x g a
  exact ⟨Y,f,slotGraph l g a,x,graph_slots _ _ _,
    (bisim_closed b p (x := []) (y := x) rfl).mp yes,
    fun v => bad ((bisim_closed b q (x := []) (y := x) rfl).mpr v)⟩

def frameSlots (binary : Bool) (p : Mu J Unit A Empty) (q : Mu K Unit A Empty)
    (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim) :
    Sigma fun I : Type => Listing I :=
  if binary then ⟨Bool,listBool⟩
  else ⟨_,listSum (controlList p np) (controlList q nq)⟩

theorem frame_implication (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim)
    (binary finiteOnly : Bool) :
    SlotImplies (frameSlots binary p q np nq).2 p q ↔ FrameImplies binary finiteOnly p q := by
  constructor
  · intro h Y M c y v
    cases binary
    · by_contra no
      obtain ⟨N,_,s,a,b⟩ := prune_implication np nq M y v no
      exact b (slot_implies _ h N s y a)
    · exact slot_implies listBool h M ((slots_two M).mpr (c.1 rfl)) y v
  · intro h
    by_contra no
    obtain ⟨Y,f,M,x,s,a,b⟩ := finite_slot_failure _ np nq no
    apply b (h Y M ⟨?_,fun _ => inferInstance⟩ x a)
    rintro rfl
    exact (slots_two M).mp s

def decideImplies (al : Listing A) (binary : Bool) (p : Mu J Unit A Empty) (q : Mu K Unit A Empty)
    (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim) :=
  let l := (frameSlots binary p q np nq).2
  included (listPair al (listBits l)) (slotPresentation l p np) (slotPresentation l q nq)

theorem decides_implication (al : Listing A) (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim)
    (binary finiteOnly : Bool) :
    decideImplies al binary p q np nq = true ↔ FrameImplies binary finiteOnly p q :=
  (included_exact _ _ _).trans (frame_implication np nq binary finiteOnly)

def decideEquivalent (al : Listing A) (binary : Bool) (p : Mu J Unit A Empty)
    (q : Mu K Unit A Empty) (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim) :=
  decideImplies al binary p q np nq && decideImplies al binary q p nq np

theorem decides_equivalence (al : Listing A) (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim)
    (binary finiteOnly : Bool) :
    decideEquivalent al binary p q np nq = true ↔ FrameEquivalent binary finiteOnly p q := by
  rw [decideEquivalent,Bool.and_eq_true,decides_implication al np nq binary finiteOnly,
    decides_implication al nq np binary finiteOnly]
  exact ⟨fun h Y M c x => ⟨h.1 Y M c x,h.2 Y M c x⟩,
    fun h => ⟨fun Y M c x => (h Y M c x).mp,fun Y M c x => (h Y M c x).mpr⟩⟩

theorem finite_distinction (al : Listing A) (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim)
    (binary : Bool) (M : Frame Unit A X) (x : X) (bd : binary = true → degreeTwo M)
    (h : ¬ (interp M p Empty.elim x ↔ interp M q Empty.elim x)) :
    ∃ (Y : Type) (_ : Fintype Y) (N : Frame Unit A Y) (y : Y), (binary = true → degreeTwo N) ∧
      ¬ (interp N p Empty.elim y ↔ interp N q Empty.elim y) := by
  classical
  by_contra no
  have a : FrameEquivalent binary true p q := by
    intro Y N s y
    have : Finite Y := s.2 rfl
    let _ := Fintype.ofFinite Y
    exact Classical.byContradiction (fun z => no ⟨Y,inferInstance,N,y,s.1,z⟩)
  exact h (((decides_equivalence al np nq binary false).mp
    ((decides_equivalence al np nq binary true).mpr a)) X M ⟨bd,by simp⟩ x)

theorem ordinary_finite_obstruction {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) (no : ¬ Halts M) :
    ∃ p : Mu (larger J) Unit Unit Empty, p.ranked Empty.elim ∧
      ∀ K : Band, K.width ≤ J.width → ∀ q : Mu K Unit Unit Empty, q.ranked Empty.elim →
        ∃ (Y : Type) (_ : Fintype Y) (N : Frame Unit Unit Y) (x : Y), degreeTwo N ∧
          ¬ (interp N q Empty.elim x ↔ interp N p Empty.elim x) := by
  obtain ⟨p,h,t⟩ := ordinary_obstruction width M no
  refine ⟨p,h,fun I le q n => ?_⟩
  obtain ⟨Y,F,x,d,b⟩ := t I le q n
  obtain ⟨Z,f,N,y,a,z⟩ := finite_distinction listUnit n h true F x (fun _ => d) b
  exact ⟨Z,f,N,y,a rfl,z⟩

theorem positive_finite_obstruction {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) (no : ¬ Halts M) :
    ∃ p : Mu J Unit Bool Empty, p.ranked Empty.elim ∧ UpwardBits (bitView p) ∧
      ∀ q : Mu J Unit Bool Empty, q.ranked Empty.elim → q.positive (· ≤ ·) →
        ∃ (Y : Type) (_ : Fintype Y) (N : Frame Unit Bool Y) (x : Y), degreeTwo N ∧
          ¬ (interp N q Empty.elim x ↔ interp N p Empty.elim x) := by
  obtain ⟨p,h,m,t⟩ := positive_obstruction width M no
  refine ⟨p,h,m,fun q n pos => ?_⟩
  obtain ⟨Y,F,x,d,b⟩ := t q n pos
  obtain ⟨Z,f,N,y,a,z⟩ := finite_distinction listBool n h true F x (fun _ => d) b
  exact ⟨Z,f,N,y,a rfl,z⟩

end Index
