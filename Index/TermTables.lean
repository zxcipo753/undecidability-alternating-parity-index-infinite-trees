module
public import Index.MachinePromise
@[expose] public section
namespace Index
namespace Compile
variable {J K : Band} {G Q : Type} {B : Test K (Letter J) Q}

def grammarTable (a : Pair K true) (p : Q) (b : BoolTable B) :
    BoolTable (grammar a B p) := by
  refine ⟨fun r x w => match r with
    | .inl false => decide (w (true,padQ,a.low) = true ∧
      ((x = (tags J).leaf ∧ w (false,.inr (.inr p),a.low) = true) ∨
       (x = (tags J).neg ∧ w (false,topQ,a.high) = true) ∨
       ∃ i, x = (tags J).game i ∧ w (false,gameQ,a.low) = true))
    | .inl true => w (true,topQ,a.high) && w (false,midQ,a.low)
    | .inr (.inl false) => decide (x = pad J ∧ ∀ i, w (i,gameQ,a.low) = true)
    | .inr (.inl true) => decide (x = pad J ∧ ∀ i, w (i,padQ,a.low) = true)
    | .inr (.inr q) => b.read q x (fun z => w (z.1,.inr (.inr z.2.1),z.2.2)),?_⟩
  rintro ((_ | _) | ((_ | _) | q)) x w <;> simp only [grammar,decide_eq_true_eq,Bool.and_eq_true,b.spec]

def formsCode (width : 3 ≤ K.width) {D : Board J → Prop} (x : FixedTable K D) :
    FixedTable K (Forms J D) := by
  let a := evenPair K width
  refine ⟨_,listSum listBool (listSum listBool x.states),grammar a x.test x.start,
    grammarTable a x.start x.table,topQ,fun _ =>
      ⟨grammar_elim x.spec (high_sign a (even_adjacent width)),?_⟩⟩
  rintro ⟨t,rfl⟩
  exact grammar_intro a _ _ x.spec t

def supportCode (J : Band) (G : Type) [Listable G] (R : DFA G) (i : Bool) :
    FixedTable J (fun t : Board J => ∃ x : List G, FitsSpine i x t ∧ Hits R x) := by
  letI := (listing G).eq
  letI := enumerated (listing G)
  let d := fun x : G => fixedProbe J (.inl (i,x) : Sym G) (places (Sym G))
  let C := fun a => (d a).test
  let p := fun a => (d a).start
  let T := lowerTest R.reader C p
  refine ⟨_,listSum R.listing (listDependent (listing G) (fun a => (d a).states)),T,
    ⟨fun r s w => match r with
      | .inl u => if s.1 then decide (∃ a, w (true,.inr ⟨a,p a⟩,base J) = true ∧
          w (false,.inl (R.next u a),sink J false) = true) else R.final u
      | .inr y => (d y.1).table.read y.2 s (fun z => w (z.1,.inr ⟨y.1,z.2.1⟩,z.2.2)),?_⟩,
    .inl R.start,fun t => ?_⟩
  · rintro (u|y) s w
    · cases h : s.1 <;> simp [T,lowerTest,h,DFA.reader]
    · exact (d y.1).table.spec _ _ _
  · exact search_all R.reader C p i (fun a => (d a).spec) R.start t

def gameRow (J : Band) (b : Bool) : BoolTable (fixedUnit J b) := by
  refine ⟨fun _ s w => if s.1.1 = b then w (s.2,(),s.1.2)
    else if s.1.1 then w (false,(),s.1.2) || w (true,(),s.1.2)
         else w (false,(),s.1.2) && w (true,(),s.1.2),?_⟩
  rintro q ⟨⟨(_|_),c⟩,d⟩ w <;> cases b <;> simp [fixedUnit,chooseAt]

def mapRow {A : Type} {T : Test J A Q} (b : BoolTable T) (f : Color J → Color K) :
    BoolTable (widen T f) :=
  ⟨fun q a w => b.read q a (fun z => w (z.1,z.2.1,f z.2.2)),fun _ _ _ => b.spec _ _ _⟩

abbrev room (J : Band) := larger (larger J)
def twice (J : Band) (c : Color (up (up J))) : Color (room J) :=
  bump (larger J) (bump (up J) c)

def unitTest (J : Band) (k : Bool × Bool) : Test (room J) (Marked J) Unit :=
  if k.2 then widen (fixedUnit J k.1) (fun c => keep (larger J) (bump J c))
  else widen (dualTest (fixedUnit J k.1)) (twice J)

def unitRow (J : Band) (k : Bool × Bool) : BoolTable (unitTest J k) := by
  unfold unitTest
  split
  · exact mapRow (gameRow _ _) _
  · exact mapRow (negativeTable (gameRow _ _)) _

theorem unit_exact (k : Bool × Bool) (g : Board (up J)) (d : Tree Bool) :
    Accept (unitTest J k) () (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true) := by
  unfold unitTest
  split
  · next v =>
      rw [v,← fixed_unit_exact,Accept,widen_run _ _ (by intro c; simp [color,larger,keep,bump,up]; omega)]
      simp [Accept]
  · next v =>
      rw [Accept,widen_run _ _ (by intro c; simp [color,larger,twice,bump,up]; omega)]
      exact (negative_exact _ _ _).trans (by simp [v,fixed_unit_exact])

def evalListing {X : Bool → Type} (s : ∀ i, Listing (X i)) :
    Listing (EvalState X (fun _ => Unit)) :=
  let g := listDependent (listing (Bool × Bool)) (S := fun _ => Unit) (fun _ => listUnit)
  listSum listBool (listSum (listDependent listBool s) (listSum g (listPair listBool g)))

def evalTable {X : Bool → Type} {U : ∀ i, Test (room J) (Letter J) (X i)}
    (s : ∀ i, BoolTable (U i)) (p : ∀ i, X i) :
    BoolTable (evalTest U p (unitTest J) (fun _ => ())) := by
  refine ⟨fun r a w => match r with
    | .inl v =>
      let b := EvenP (color J a.2)
      if a.1 then w (false,evalState X ⟨(b,v),()⟩,base (room J))
      else if b then w (false,.inl (!v),base (room J))
      else w (false,.inr (.inl ⟨v,p v⟩),base (room J))
    | .inr (.inl x) =>
      (s x.1).read x.2 a (fun z => w (z.1,.inr (.inl ⟨x.1,z.2.1⟩),z.2.2))
    | .inr (.inr (.inl y)) =>
      decide (∃ i, w (true,.inl i,base (room J)) = true ∧ (unitRow J y.1).read y.2 (a,i)
        (fun z => w (false,.inr (.inr (.inr (z.1,⟨y.1,z.2.1⟩))),z.2.2)) = true)
    | .inr (.inr (.inr (d,y))) => w (d,evalState X y,base (room J)),?_⟩
  rintro (v | (x | (y | ⟨d,y⟩))) a w
  · simp only [evalTest]; split_ifs <;> rfl
  · exact (s x.1).spec _ _ _
  · simp only [decide_eq_true_eq,(unitRow _ _).spec,evalTest]
  · rfl

variable [Listable Q] [Listable G]

def leafCode (J : Band) (M : MachineRule Q G) (i : Bool) : FixedTable (room J)
    (fun x => (Positives J M x → i = true) ∧ (Negatives J M x → i = false)) := by
  cases i
  · exact fixedChange (raiseNot (startCode J M)) (by intro x; simp)
  · exact fixedChange (raiseNot (errorCode J M)) (by intro x; simp)

def signedCode (J : Band) (M : MachineRule Q G) (i : Bool) :
    Presentation (forcedTerms M (tags J) i) := by
  let x := leafCode J M
  let U := fun b => (x b).test
  let p := fun b => (x b).start
  let T := evalTest U p (unitTest J) (fun _ => ())
  let f := present (evalListing (fun b => (x b).states)) (evalTable (fun b => (x b).table) p)
    (.inl (!i))
  let d := formsCode (K := larger J) (Nat.succ_le_succ J.both) (domainCode J M)
  refine rephrase (conjoin (forgetBand d) (negatePresentation f)) ?_
  have eq := possible_exact U p (unitTest J) (D := Domain J M) (valid_promise J M).2.1
    (fun b => (x b).spec) unit_exact
  intro t
  change (Forms J (Domain J M) t ∧ ¬ Accept T (.inl (!i)) t) ↔ _
  constructor
  · rintro ⟨⟨z,rfl⟩,n⟩
    refine ⟨z,fun j v => ?_,rfl⟩
    by_contra bad
    have h : j = !i := by cases j <;> cases i <;> first | rfl | contradiction
    exact n ((eq z _).mpr (h ▸ v))
  · rintro ⟨z,w,rfl⟩
    refine ⟨⟨z,rfl⟩,fun a => ?_⟩
    have bad := w _ ((eq z _).mp a)
    cases i <;> contradiction

def prescribed (J : Band) (M : MachineRule Q G) := Forms J (enlargedLeaf J M)

def coverCode (width : 3 ≤ J.width) (M : MachineRule Q G) :
    FixedTable J (prescribed J M) :=
  formsCode width (fixedChange (fixedOr (supportCode J (Glyph Q G) (readerFor (plan_vertex Q G)) false)
    (supportCode J (Glyph Q G) (readerFor (plan_vertex Q G)) true))
      (by intro t; simp only [enlargedLeaf,Above,Bool.exists_bool,reader_for]))

end Compile
end Index
