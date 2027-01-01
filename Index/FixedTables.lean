module
public import Index.DecisionSearch
public import Index.Bridge
@[expose] public section
namespace Index
variable {A Q I : Type} {J : Band} {L N : Tree A → Prop}

structure FixedTable (J : Band) (L : Tree A → Prop) where
  State : Type
  states : Listing State
  test : Test J A State
  table : BoolTable test
  start : State
  spec : ∀ t, Accept test start t ↔ L t

def forgetBand (x : FixedTable J L) : Presentation L :=
  ⟨J,x.State,x.states,x.test,x.table,x.start,x.spec⟩

theorem fixed_language (x : FixedTable J L) : Recognizes J L :=
  ⟨x.State,enumerated x.states,x.test,x.start,x.spec⟩

theorem fixed_available (h : Recognizes J L) : Nonempty (FixedTable J L) := by
  classical
  obtain ⟨S,f,B,q,r⟩ := h
  exact ⟨S,⟨Finset.univ.toList,by simp,inferInstance⟩,B,
    ⟨fun i a w => decide (B.delta i a (fun z => w z = true)),fun _ _ _ => decide_eq_true_iff⟩,q,r⟩

def fixedChange (x : FixedTable J L) (e : ∀ t, L t ↔ N t) : FixedTable J N :=
  ⟨_,x.states,x.test,x.table,x.start,fun t => (x.spec t).trans (e t)⟩

def rootPair {S : Bool → Type} (b : Bool) (q : ∀ i, S i) : Positive (Sigma S) where
  fn v := chooseAt b (fun i => v ⟨i,q i⟩)
  mono _ _ m := choice_mono (fun _ => m _)

def joinTable {S : Bool → Type} {D : ∀ i, Test J A (S i)} (b : Bool) (q : ∀ i, S i)
    (c : ∀ i, BoolTable (D i)) : BoolTable (combine D (rootPair b q)) where
  read z a w :=
    let read := fun i y => (c i).read y a (fun x => w (x.1,some ⟨i,x.2.1⟩,x.2.2))
    match z with
    | none => if b then read false (q false) || read true (q true)
        else read false (q false) && read true (q true)
    | some y => read y.1 y.2
  spec := by
    rintro (_|y) a w
    · cases b <;> simp [combine,rootPair,chooseAt,familyStep,(c _).spec]
    · exact (c y.1).spec _ _ _

def fixedJoin (b : Bool) {P : Bool → Tree A → Prop} (x : ∀ i, FixedTable J (P i)) :
    FixedTable J (fun t => chooseAt b (fun i => P i t)) := by
  let D := fun i => (x i).test
  let q := fun i => (x i).start
  refine ⟨_,listBranch (fun i => (x i).states),combine D (rootPair b q),
    joinTable b q (fun i => (x i).table),none,fun t => ?_⟩
  rw [combine_exact]
  change chooseAt b (fun i => Accept (x i).test (x i).start t) ↔ _
  simp only [(x _).spec]

def fixedPair (b : Bool) (x : FixedTable J L) (y : FixedTable J N) :
    FixedTable J (fun t => chooseAt b (fun i => if i then N t else L t)) :=
  fixedJoin (P := fun i t => if i then N t else L t) b (fun i => by cases i; exact x; exact y)

def fixedAnd (x : FixedTable J L) (y : FixedTable J N) : FixedTable J (fun t => L t ∧ N t) :=
  fixedChange (fixedPair false x y) (by intro t; simp [chooseAt])

def fixedOr (x : FixedTable J L) (y : FixedTable J N) : FixedTable J (fun t => L t ∨ N t) :=
  fixedChange (fixedPair true x y) (by intro t; simp [chooseAt])

def fixedNext (x : FixedTable J L) (d : Bool) : FixedTable J (fun t => L (subtree t [d])) := by
  let C := nextTest x.test x.start d
  refine ⟨_,listOption x.states,C,⟨fun z a w => match z with
    | none => w (d,some x.start,base J)
    | some q => x.table.read q a (fun y => w (y.1,some y.2.1,y.2.2)),?_⟩,none,fun t => ?_⟩
  · rintro (_|q) a w
    · rfl
    · exact x.table.spec _ _ _
  · unfold Accept
    rw [one_step (run_bound _ _)]
    change Win (run C t) true ([d],some x.start) ↔ _
    rw [subtree_exact,← x.spec]
    exact embed (run_bound x.test _) (fun z => (z.1,some z.2))
      (by rintro ⟨u,r⟩ ⟨v,s⟩; simp) (fun _ _ => Iff.rfl) ([],x.start)

def fixedGame (J : Band) : FixedTable J (fun t : Board J => W t) := by
  refine ⟨_,listUnit,direct J,⟨fun _ a w => if a.1 then w (false,(),a.2) || w (true,(),a.2)
    else w (false,(),a.2) && w (true,(),a.2),?_⟩,(),fun t => ?_⟩
  · rintro _ ⟨(_|_),k⟩ w <;> simp [direct,chooseAt]
  · exact embed (board_bound t) (fun u => (u,()))
      (fun _ _ h => congrArg Prod.fst h) (fun _ _ => Iff.rfl) []

def fixedProbe [DecidableEq I] (J : Band) (i : I) :
    (l : List I) → FixedTable J (fun t : Board J => W (probe i l t))
  | [] => fixedGame J
  | j::l => if e : i = j then
      fixedChange (fixedNext (fixedGame J) false) (by intro t; simp [probe,e])
    else fixedChange (fixedNext (fixedProbe J i l) true) (by intro t; simp [probe,e])

def listDependent {S : I → Type} (il : Listing I) (x : ∀ i, Listing (S i)) :
    Listing (Sigma S) := by
  letI := il.eq
  letI : ∀ i, DecidableEq (S i) := fun i => (x i).eq
  exact ⟨il.states.flatMap (fun i => (x i).states.map (Sigma.mk i)),fun z =>
    List.mem_flatMap.mpr ⟨z.1,il.all _,List.mem_map.mpr ⟨z.2,(x z.1).all _,rfl⟩⟩,inferInstance⟩

structure SignalTable (B : Test J (Signals A I) Q) where
  read : Q → A → (I → Bool) → (Atom J Q → Bool) → Bool
  spec : ∀ q a h w, read q a h w = true ↔ B.delta q (a,fun i => h i = true) (fun z => w z = true)

variable {B : Test J (Signals A I) Q} {S : I → Type}
    {C : ∀ i, Test J A (S i)} {K : I → Tree A → Prop}

def expandTable (m : MonotoneInput B) (c : SignalTable B) (z : ∀ i, S i)
    (d : ∀ i, BoolTable (C i)) : BoolTable (expand B C z) where
  read s a w := match s with
    | .inl q => c.read q a (fun i => w (true,.inr (.inr ⟨i,z i⟩),base J))
        (fun y => w (false,.inr (.inl (y.1,y.2.1)),y.2.2))
    | .inr (.inl (i,q)) => w (i,.inl q,base J)
    | .inr (.inr x) =>
      (d x.1).read x.2 a (fun y => w (y.1,.inr (.inr ⟨x.1,y.2.1⟩),y.2.2))
  spec := by
    rintro (q|⟨i,q⟩|x) a w
    · rw [c.spec]
      exact ⟨fun h => ⟨_,fun _ => id,h⟩,fun ⟨r,g,h⟩ => m _ _ r _ _ g h⟩
    · rfl
    · exact (d x.1).spec _ _ _

def fixedExpand (il : Listing I) (st : Listing Q) (m : MonotoneInput B) (c : SignalTable B)
    (q : Q) (x : ∀ i, FixedTable J (K i)) :
    FixedTable J (fun t => Accept B q (sample K t)) := by
  let D := fun i => (x i).test
  let z := fun i => (x i).start
  refine ⟨_,listSum st (listSum (listPair listBool st) (listDependent il (fun i => (x i).states))),
    expand B D z,expandTable m c z (fun i => (x i).table),.inl q,fun t => ⟨?_,?_⟩⟩
  · exact fun p => (determined (run_bound B (sample K t)) ([],q)).resolve_right
      (expand_excludes (b := true) m (fun i => (x i).spec) p)
  · exact fun h => (determined (run_bound (expand B D z) t) ([],.inl q)).resolve_right
      (fun p => expand_excludes (b := false) m (fun i => (x i).spec) p h)

end Index
