module
public import Index.ModalOps
@[expose] public section
namespace Index
variable {J : Band} {A Q V : Type} {X : Bool → Type}

def Evaluator (D : OpenGame J A Q V) :=
  ∀ q a x P, DecidablePred x → DecidablePred P → Decidable (D.step q a x P)

def evalShift {D : OpenGame J A Q V} (ev : Evaluator D) (q : Q) (d : Bool) :
    Evaluator (shiftOpen D q d) := by
  intro i a x P ox op
  cases i with
  | none => exact op (d,some q,base J)
  | some j => exact ev j a x _ ox (fun z => op (z.1,some z.2.1,z.2.2))

def evalFork {D : ∀ i, OpenGame J A (X i) V} (ev : ∀ i, Evaluator (D i))
    (q : ∀ i, X i) (b : Bool) : Evaluator (forkOpen D q b) := by
  intro i a x P ox op
  let runAt := fun i y => (D i).step y a x (fun z => P (z.1,some ⟨i,z.2.1⟩,z.2.2))
  let dec : ∀ i y, Decidable (runAt i y) :=
    fun i y => ev i y a x _ ox (fun z => op (z.1,some ⟨i,z.2.1⟩,z.2.2))
  cases i with
  | none =>
    letI : DecidablePred (fun i => runAt i (q i)) := fun i => dec i _
    change Decidable (chooseAt b (fun i => runAt i (q i)))
    unfold chooseAt
    exact inferInstance
  | some y => exact dec y.1 y.2

@[instance_reducible] def evalExtend {x : V → Prop} {p : Prop} (ox : DecidablePred x) (op : Decidable p) :
    DecidablePred (extendEnv x p) := fun i => match i with
    | none => op
    | some v => ox v

def evalTie {D : OpenGame J A Q (Option V)} {c : Color J} {r : V → Color J}
    {L : Option V → Prop} (s : Q) (ok : Scoped D (extendEnv r c) L) (ev : Evaluator D) :
    Evaluator (tie D s c ok) :=
  fun q a _ P ox op => ev q a _ P (evalExtend ox
    (ev s a _ (P ∘ boost c) (evalExtend ox (inferInstanceAs (Decidable (EvenP (color J c) = true))))
      (fun z => op (boost c z)))) op

structure Listing (Q : Type) where
  states : List Q
  all : ∀ q, q ∈ states
  eq : DecidableEq Q

def listUnit : Listing Unit := ⟨[()],fun _ => List.mem_cons_self,inferInstance⟩

def listOption (a : Listing Q) : Listing (Option Q) :=
  letI := a.eq
  ⟨none :: a.states.map some,by rintro (_|x) <;> simp [a.all],inferInstance⟩

def listBranch (a : ∀ i, Listing (X i)) : Listing (SumQ X) := by
  letI : ∀ i, DecidableEq (X i) := fun i => (a i).eq
  apply listOption
  refine ⟨[false,true].flatMap (fun i => (a i).states.map (Sigma.mk i)),?_,inferInstance⟩
  rintro ⟨i,z⟩
  exact List.mem_flatMap.mpr ⟨i,by cases i <;> simp,List.mem_map.mpr ⟨z,(a i).all z,rfl⟩⟩

end Index
