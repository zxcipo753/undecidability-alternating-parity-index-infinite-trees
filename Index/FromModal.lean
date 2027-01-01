module
public import Index.Evaluator
@[expose] public section
namespace Index
variable {A V : Type} {J : Band}

structure Implementation (r : V → Color J) (x : Modal J A V) where
  State : Type
  finite : Fintype State
  listing : Listing State
  machine : OpenGame J A State V
  start : State
  compute : Evaluator machine
  bounds : Scoped machine r (uses x)
  correct : ∀ t e, succeeds machine start t e = meaning t x e

def letterOpen (J : Band) (V : Type) (P : A → Bool) : OpenGame J A Unit V where
  rank _ := base J
  step _ a _ _ := P a
  mono _ _ _ _ _ _ _ _ := id

def refOpen (J : Band) (A : Type) (v : V) : OpenGame J A Unit V where
  rank _ := base J
  step _ _ x _ := x v
  mono _ _ _ _ _ _ m _ := m _

-- Structural compilation only emits descending moves. For an unguarded
-- binder the transition handles the local return before descending.
def compileModal {V : Type} (x : Modal J A V) (r : V → Color J) (n : numbered r x) :
    Implementation r x :=
  match x with
  | .test P => by
    refine ⟨Unit,inferInstance,listUnit,letterOpen J _ P,(),
      fun _ a _ _ _ _ => inferInstanceAs (Decidable (P a = true)),fun _ _ _ _ _ _ => id,?_⟩
    intro t e
    funext u
    exact propext (one_step (open_bound _ _ _) (u,()))
  | .ref v => by
    refine ⟨Unit,inferInstance,listUnit,refOpen J _ v,(),fun _ _ _ _ ox _ => ox v,
      fun _ _ _ _ _ m => m v rfl (base_le _),?_⟩
    intro t e
    funext u
    exact propext (one_step (open_bound _ _ _) (u,()))
  | .next d x => by
    let a := compileModal x r n
    letI := a.finite
    refine ⟨Option a.State,inferInstance,listOption a.listing,shiftOpen a.machine a.start d,none,
      evalShift a.compute a.start d,
      shift_scoped a.bounds _ _,?_⟩
    intro t e
    funext u
    exact (propext (shift_semantics _ _ _ t e u)).trans (congrFun (a.correct t e) (d::u))
  | .fork b f => by
    let a := fun i => compileModal (f i) r (n i)
    letI : ∀ i, Fintype (a i).State := fun i => (a i).finite
    let D := fun i => (a i).machine
    let q := fun i => (a i).start
    refine ⟨SumQ (fun i => (a i).State),inferInstance,listBranch (fun i => (a i).listing),
      forkOpen D q b,none,evalFork (D := D) (fun i => (a i).compute) q b,
      fork_scoped (L := fun i => uses (f i)) (fun i => (a i).bounds) _ _,?_⟩
    intro t e
    funext u
    rw [propext (fork_semantics D q b t e u)]
    change chooseAt b _ = chooseAt b (fun i => meaning t (f i) e u)
    exact congrArg (chooseAt b) (funext (fun i => congrFun ((a i).correct t e) u))
  | .bind c x => by
    let a := compileModal x (extendEnv r c) n.2
    refine ⟨a.State,a.finite,a.listing,tie a.machine a.start c a.bounds,a.start,
      evalTie a.start a.bounds a.compute,
      tie_scoped a.start a.bounds n.1,?_⟩
    intro t e
    exact tie_correct a.start a.bounds t e (bindBody (meaning t x) e)
      (fun w => (a.correct t (extendEnv e w)).symm)

def closeGame {Q : Type} (D : OpenGame J A Q Empty) : Test J A Q :=
  pull (gameTest D) (fun a => (a,Empty.elim))

structure BoolTable {Q : Type} (B : Test J A Q) where
  read : Q → A → (Atom J Q → Bool) → Bool
  spec : ∀ q a w, read q a w = true ↔ B.delta q a (fun z => w z = true)

def outputTable {x : Modal J A Empty} (a : Implementation Empty.elim x) :
    BoolTable (closeGame a.machine) where
  read q b w := @decide _ (a.compute q b Empty.elim (fun z => w z = true)
    (fun i => i.elim) (fun z => inferInstanceAs (Decidable (w z = true))))
  spec q b w := @decide_eq_true_iff _ (a.compute q b Empty.elim (fun z => w z = true)
    (fun i => i.elim) (fun z => inferInstanceAs (Decidable (w z = true))))

theorem compiled_modal {x : Modal J A Empty} (a : Implementation Empty.elim x) (t : Tree A) :
    Accept (closeGame a.machine) a.start t ↔ meaning t x Empty.elim [] := by
  have eq : run (closeGame a.machine) t = openRun a.machine t Empty.elim := by
    unfold openRun closeGame run
    congr 1
    funext z P
    have f : (fun v : Empty => (Empty.elim v : Nodes) z.1) = Empty.elim :=
      funext (fun v => v.elim)
    simp only [pull,labelled,f]
  unfold Accept
  rw [eq]
  exact Iff.of_eq (congrFun (a.correct t Empty.elim) [])

theorem from_modal {L : Tree A → Prop} (h : ClosedLanguage J L) : Recognizes J L := by
  obtain ⟨x,n,e⟩ := h
  let a := compileModal x Empty.elim n
  exact ⟨_,a.finite,closeGame a.machine,a.start,fun t => (compiled_modal a t).trans (e t)⟩

theorem modal_iff [Fintype A] (J : Band) (L : Tree A → Prop) :
    ClosedLanguage J L ↔ Recognizes J L :=
  ⟨from_modal,to_modal⟩

end Index
