module
public import Index.Alternation
@[expose] public section
namespace Index

variable {A Q S : Type} {J K : Band} {B : Test J A Q} {C : Test K A S}
variable {L N : Tree A → Prop}

structure Presentation (L : Tree A → Prop) where
  band : Band
  State : Type
  states : Listing State
  test : Test band A State
  table : BoolTable test
  start : State
  spec : ∀ t, Accept test start t ↔ L t

def present (st : Listing Q) (b : BoolTable B) (q : Q) : Presentation (Accept B q) :=
  ⟨J,Q,st,B,b,q,fun _ => Iff.rfl⟩

theorem presentable : Nonempty (Presentation L) ↔ Regular L := by
  classical
  constructor
  · rintro ⟨a⟩
    exact ⟨a.band,a.State,enumerated a.states,a.test,a.start,a.spec⟩
  · rintro ⟨D,R,f,T,q,e⟩
    exact ⟨D,R,⟨Finset.univ.toList,by simp,inferInstance⟩,T,
      ⟨fun x a w => decide (T.delta x a (fun z => w z = true)),fun _ _ _ => decide_eq_true_iff⟩,q,e⟩

def negativeTable (b : BoolTable B) : BoolTable (dualTest B) where
  read q a w := !b.read q a (fun z => !(w z))
  spec q a w := by simp [dualTest,← Bool.not_eq_true,b.spec]

theorem negative_exact (B : Test J A Q) (q : Q) (t : Tree A) :
    Accept (dualTest B) q t ↔ ¬ Accept B q t :=
  ⟨fun v w => excludes v (dual_move w),
    fun no => dual_move ((determined (run_bound B t) ([],q)).resolve_left no)⟩

def negatePresentation (x : Presentation L) : Presentation (fun t => ¬ L t) :=
  ⟨up x.band,x.State,x.states,dualTest x.test,negativeTable x.table,x.start,
    fun t => (negative_exact _ _ t).trans (not_congr (x.spec t))⟩

def unionBand (J K : Band) : Band :=
  ⟨0,J.lo+J.width+(K.lo+K.width),by have := J.both; omega⟩

def toLeft (J K : Band) (i : Color J) : Color (unionBand J K) :=
  ⟨color J i,by unfold color unionBand; dsimp; omega⟩

def toRight (J K : Band) (i : Color K) : Color (unionBand J K) :=
  ⟨color K i,by unfold color unionBand; dsimp; omega⟩

def meetTest (B : Test J A Q) (C : Test K A S) : Test (unionBand J K) A (Q ⊕ S) where
  delta x a P := match x with
    | .inl q => B.delta q a (fun z => P (z.1,.inl z.2.1,toLeft J K z.2.2))
    | .inr s => C.delta s a (fun z => P (z.1,.inr z.2.1,toRight J K z.2.2))
  mono x a _ _ m := by
    cases x
    · exact B.mono _ _ _ _ (fun _ => m _)
    · exact C.mono _ _ _ _ (fun _ => m _)

def meetRoot (q : Q) (s : S) : Positive (Q ⊕ S) :=
  ⟨fun P => P (.inl q) ∧ P (.inr s),fun _ _ m a => ⟨m _ a.1,m _ a.2⟩⟩

theorem meet_exact (B : Test J A Q) (C : Test K A S) (q : Q) (s : S) (t : Tree A) :
    Accept (rootTest (meetTest B C) (meetRoot q s)) none t ↔ Accept B q t ∧ Accept C s t := by
  rw [root_exact]
  change (Accept (meetTest B C) (.inl q) t ∧ Accept (meetTest B C) (.inr s) t) ↔ _
  apply and_congr
  · exact embed (run_bound B t) (H := run (meetTest B C) t) (fun v => (v.1,.inl v.2))
      (by rintro ⟨u,x⟩ ⟨v,y⟩; simp)
      (by intro v P; simp [run,meetTest,exits,color,toLeft,unionBand]; rfl) ([],q)
  · exact embed (run_bound C t) (H := run (meetTest B C) t) (fun v => (v.1,.inr v.2))
      (by rintro ⟨u,x⟩ ⟨v,y⟩; simp)
      (by intro v P; simp [run,meetTest,exits,color,toRight,unionBand]; rfl) ([],s)

def listSum (x : Listing Q) (y : Listing S) : Listing (Q ⊕ S) := by
  letI := x.eq
  letI := y.eq
  exact ⟨x.states.map Sum.inl ++ y.states.map Sum.inr,
    by rintro (a|b) <;> simp [x.all,y.all],inferInstance⟩

def meetTable (b : BoolTable B) (c : BoolTable C) (q : Q) (s : S) :
    BoolTable (rootTest (meetTest B C) (meetRoot q s)) where
  read r a w :=
    let left := fun i => b.read i a (fun z => w (z.1,some (.inl z.2.1),toLeft J K z.2.2))
    let right := fun i => c.read i a (fun z => w (z.1,some (.inr z.2.1),toRight J K z.2.2))
    match r with
    | none => left q && right s
    | some (.inl i) => left i
    | some (.inr i) => right i
  spec := by
    rintro (_|(_|_)) a w <;> simp only [rootTest,meetTest,meetRoot,Bool.and_eq_true,b.spec,c.spec]

def conjoin (x : Presentation L) (y : Presentation N) : Presentation (fun t => L t ∧ N t) :=
  ⟨_,_,listOption (listSum x.states y.states),_,meetTable x.table y.table x.start y.start,none,
    fun t => (meet_exact _ _ _ _ t).trans (and_congr (x.spec t) (y.spec t))⟩

def hasTree (al : Listing A) (x : Presentation L) :=
  altNonempty al x.states x.table x.start

theorem has_tree (al : Listing A) (x : Presentation L) : hasTree al x = true ↔ ∃ t, L t :=
  (alt_nonempty_exact al _ _ _).trans (exists_congr x.spec)

def included (al : Listing A) (x : Presentation L) (y : Presentation N) :=
  !hasTree al (conjoin x (negatePresentation y))

theorem included_exact (al : Listing A) (x : Presentation L) (y : Presentation N) :
    included al x y = true ↔ ∀ t, L t → N t := by
  simp [included,← Bool.not_eq_true,has_tree]

def sameLanguage (al : Listing A) (x : Presentation L) (y : Presentation N) :=
  included al x y && included al y x

theorem same_language (al : Listing A) (x : Presentation L) (y : Presentation N) :
    sameLanguage al x y = true ↔ ∀ t, L t ↔ N t := by
  simp only [sameLanguage,Bool.and_eq_true,included_exact]
  exact ⟨fun h t => ⟨h.1 t,h.2 t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

end Index
