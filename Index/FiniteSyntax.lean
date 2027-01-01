module
public import Index.FromModal
@[expose] public section
namespace Index
variable {A Q V I : Type} {J : Band}

def assignments [DecidableEq I] : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i :: l => [false,true].flatMap (fun b =>
     (assignments l).map (fun f j => if j = i then b else f j))

theorem assignments_cover [DecidableEq I] (l : List I) (v : I → Bool) :
    ∃ w ∈ assignments l, ∀ z ∈ l, w z = v z := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons i l ih =>
    obtain ⟨f,m,e⟩ := ih
    refine ⟨fun j => if j = i then v i else f j,List.mem_flatMap.mpr
      ⟨v i,by cases v i <;> simp,List.mem_map.mpr ⟨f,m,rfl⟩⟩,?_⟩
    intro z h
    change (if z = i then v i else f z) = v z
    split
    next hz => rw [hz]
    next hz => exact e z ((List.mem_cons.mp h).resolve_left hz)

def columns (J : Band) (s : Listing Q) : List (Port J Q) :=
  (List.finRange J.width).flatMap (fun c => s.states.map (Prod.mk c))

theorem mem_columns (s : Listing Q) (z : Port J Q) : z ∈ columns J s :=
  List.mem_flatMap.mpr ⟨z.1,List.mem_finRange _,List.mem_map.mpr ⟨z.2,s.all _,rfl⟩⟩

def atomList (J : Band) (s : Listing Q) : List (Atom J Q) :=
  [false,true].flatMap (fun d => (columns J s).map (fun z => (d,z.2,z.1)))

theorem mem_atoms (s : Listing Q) (z : Atom J Q) : z ∈ atomList J s :=
  List.mem_flatMap.mpr ⟨z.1,by cases z.1 <;> simp,
    List.mem_map.mpr ⟨(z.2.2,z.2.1),mem_columns s _,rfl⟩⟩

variable {B : Test J A Q} [DecidableEq A] [DecidableEq Q]

def finiteStep (code : BoolTable B) (al : Listing A) (st : Listing Q)
    (names : Port J Q → Option V) (q : Q) : Modal J A V :=
  modalList true (fun a : A => modalFold false (.test (fun v => decide (v = a)))
    (modalList true (fun w : Atom J Q → Bool =>
      modalList false (modalAtom A names) ((atomList J st).filter w))
      ((assignments (atomList J st)).filter (code.read q a)))) al.states

theorem finite_numbered (code : BoolTable B) (al : Listing A) (st : Listing Q)
    (names : Port J Q → Option V) (r : V → Color J) (q : Q) :
    numbered r (finiteStep code al st names q) := by
  apply list_numbered
  intro a i
  cases i
  · apply list_numbered
    intro w
    apply list_numbered
    intro z
    unfold modalAtom
    cases names (z.2.2,z.2.1) <;> trivial
  · trivial

theorem finite_meaning (code : BoolTable B) (al : Listing A) (st : Listing Q)
    (names : Port J Q → Option V) (q : Q) (t : Tree A) (e : Env V) (u : Addr) :
    meaning t (finiteStep code al st names q) e u ↔ Win (active B t ∅ names e) true (u,q) := by
  rw [one_step (active_bound B t ∅ names e (n := 0) (by simp))]
  unfold finiteStep
  rw [modal_some]
  have eq : ∀ a (x : Modal J A V), meaning t (modalFold false (.test (fun v => decide (v = a))) x) e u ↔
      t u = a ∧ meaning t x e u := by
    intro a x
    change (∀ i : Bool, meaning t (if i then .test (fun v => decide (v = a)) else x) e u) ↔ _
    rw [Bool.forall_bool]
    change (meaning t x e u ∧ decide (t u = a) = true) ↔ _
    simp [and_comm]
  simp only [eq,modal_some,modal_all,modal_atom,List.mem_filter,al.all,mem_atoms,true_and,
    exists_eq_left',active,Finset.notMem_empty,ite_false,code.spec]
  constructor
  · rintro ⟨w,⟨_,m⟩,k⟩
    exact B.mono _ _ _ _ k m
  · intro h
    classical
    let val := fun z : Atom J Q => readName e (names (z.2.2,z.2.1)) (z.1::u)
    obtain ⟨w,p,y⟩ := assignments_cover (atomList J st) (fun z => decide (val z))
    have link : ∀ z, w z = true ↔ val z := by
      intro z
      rw [y z (mem_atoms st z)]
      exact decide_eq_true_iff
    exact ⟨w,⟨p,B.mono _ _ _ _ (fun z => (link z).mpr) h⟩,fun z => (link z).mp⟩

end Index
