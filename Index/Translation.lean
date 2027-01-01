module
public import Index.FiniteSyntax
@[expose] public section
namespace Index
variable {A Q V : Type} {J : Band} {B : Test J A Q}

def earlier (a b : Port J Q) : Bool := decide (b.1 ≤ a.1)

theorem descending (l : List (Port J Q)) :
    (l.mergeSort earlier).Pairwise (fun a b => b.1 ≤ a.1) := by
  have tr : ∀ a b c : Port J Q, earlier a b = true → earlier b c = true → earlier a c = true := by
    simp only [earlier,decide_eq_true_eq]
    exact fun _ _ _ ab bc => bc.trans ab
  have tot : ∀ a b : Port J Q, (earlier a b || earlier b a) = true := by
    simp only [earlier,Bool.or_eq_true,decide_eq_true_eq]
    exact fun a b => le_total b.1 a.1
  simpa only [earlier,decide_eq_true_eq] using List.pairwise_mergeSort tr tot l

open scoped Classical in
theorem erase_column {a : Port J Q} {l : List (Port J Q)} (p : a ∉ l) :
    ∀ eq de : DecidableEq (Port J Q),
      @Finset.erase _ de (@List.toFinset _ eq (a :: l)) a = @List.toFinset _ eq l := by
  intro eq de
  rw [Subsingleton.elim de eq]
  let _ := eq
  rw [List.toFinset_cons]
  exact Finset.erase_insert (by simpa using p)

variable [DecidableEq Q]

def insertName (a : Port J Q) (names : Port J Q → Option V) (z : Port J Q) : Option (Option V) :=
  if z = a then some none else (names z).map some

theorem insert_eq (a : Port J Q) (names : Port J Q → Option V) :
    insertName a names = addPort a names := by
  funext z
  by_cases h : z = a <;> simp [insertName,addPort,h]

variable [DecidableEq A]

def lowerModal (code : BoolTable B) (al : Listing A) (st : Listing Q) {V : Type} :
    List (Port J Q) → (Port J Q → Option V) → Q → Modal J A V
  | [], names => finiteStep code al st names
  | a :: l, names =>
    let F := lowerModal code al st l (insertName a names)
    fun q => replaceVar (plug (.bind a.1 (F a.2))) (F q)

theorem lower_correct (code : BoolTable B) (al : Listing A) (st : Listing Q)
    (l : List (Port J Q)) (unique : l.Nodup) (order : l.Pairwise (fun a b => b.1 ≤ a.1))
    (r : V → Color J) (names : Port J Q → Option V) (bound : ∀ z ∈ l, ∀ v, z.1 ≤ r v) :
    (∀ q, numbered r (lowerModal code al st l names q)) ∧
    ∀ q t e u, meaning t (lowerModal code al st l names q) e u ↔
      Win (active B t l.toFinset names e) true (u,q) := by
  induction l generalizing V with
  | nil => exact ⟨finite_numbered code al st names r,finite_meaning code al st names⟩
  | cons a l ih =>
    obtain ⟨p,d⟩ := List.nodup_cons.mp unique
    obtain ⟨high,o⟩ := List.pairwise_cons.mp order
    have m : a ∈ (a :: l).toFinset := by simp
    have hi : ∀ z ∈ (a :: l).toFinset, z.1 ≤ a.1 := by
      intro z h
      rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl|k
      · exact le_rfl
      · exact high z k
    have small : ∀ z ∈ l, ∀ v, z.1 ≤ extendEnv r a.1 v := by
      rintro z h (_|v)
      · exact high z h
      · exact bound z (List.mem_cons_of_mem _ h) v
    obtain ⟨n,e⟩ := ih d o (extendEnv r a.1) (insertName a names) small
    apply modal_reduce B (a::l).toFinset a m hi r names (bound a List.mem_cons_self)
      (lowerModal code al st l (insertName a names)) n
    rw [erase_column p,← insert_eq]
    exact e

def toFormula (code : BoolTable B) (al : Listing A) (st : Listing Q) (q : Q) : Modal J A Empty :=
  lowerModal code al st ((columns J st).mergeSort earlier).dedup (fun _ => none) q

theorem formula_correct (code : BoolTable B) (al : Listing A) (st : Listing Q) (q : Q) :
    numbered Empty.elim (toFormula code al st q) ∧
    ∀ t, meaning t (toFormula code al st q) Empty.elim [] ↔ Accept B q t := by
  let l := (columns J st).mergeSort earlier
  let names : Port J Q → Option Empty := fun _ => none
  have h := lower_correct code al st l.dedup (List.nodup_dedup _)
    ((descending _).sublist (List.dedup_sublist l)) Empty.elim names (fun _ _ v => v.elim)
  refine ⟨h.1 q,fun t => (h.2 q t Empty.elim []).trans ?_⟩
  have eq : active B t l.dedup.toFinset names Empty.elim = run B t := by
    unfold active run
    congr 1
    funext x P
    simp [l,List.mem_mergeSort,mem_columns]
  rw [eq]
  rfl

omit [DecidableEq A] in
theorem automaton_correct (x : Modal J A Empty) (n : numbered Empty.elim x) :
    let a := compileModal x Empty.elim n
    (∀ q a' w, (outputTable a).read q a' w = true ↔
      (closeGame a.machine).delta q a' (fun z => w z = true)) ∧
    (∀ q, q ∈ a.listing.states) ∧
    ∀ t, Accept (closeGame a.machine) a.start t ↔ meaning t x Empty.elim [] := by
  let a := compileModal x Empty.elim n
  exact ⟨(outputTable a).spec,a.listing.all,compiled_modal a⟩

end Index
