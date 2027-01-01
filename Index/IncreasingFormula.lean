module
public import Index.FramePull
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {Q V W I : Type}

-- Expand a positive binary transition using the upward closure of
-- each accepted letter. Equality to false is never needed.
theorem order_list (b : Bool) (f : I → Modal J Bool V) (l : List I)
    (h : ∀ i, (f i).ordered (· ≤ ·)) : (modalList b f l).ordered (· ≤ ·) := by
  induction l with
  | nil => exact fun _ _ _ => id
  | cons i l j =>
    intro d
    cases d
    · exact j
    · exact h _

theorem order_rename (p : Modal J Bool V) (f : V → W) (h : p.ordered (· ≤ ·)) :
    (renameVar f p).ordered (· ≤ ·) := by
  induction p generalizing W with
  | test => exact h
  | ref => trivial
  | next _ _ i => exact i f h
  | bind _ _ i => exact i _ h
  | fork _ _ i => exact fun j => i j f (h j)

theorem order_replace (p : Modal J Bool V) (f : V → Modal J Bool W) (h : p.ordered (· ≤ ·))
    (k : ∀ v, (f v).ordered (· ≤ ·)) : (replaceVar f p).ordered (· ≤ ·) := by
  induction p generalizing W with
  | test => exact h
  | ref => exact k _
  | next _ _ i => exact i f h k
  | fork _ _ i => exact fun j => i j f (h j) k
  | bind _ _ i =>
    apply i (raised f) h
    rintro (_|v)
    · trivial
    · exact order_rename _ _ (k v)

variable [Fintype Q] (B : Test J Bool Q)

noncomputable def rising (names : Port J Q → Option V) (q : Q) : Modal J Bool V :=
  modalList true (fun a : Bool => modalFold false (.test (fun v => decide (a ≤ v)))
    (modalList true (fun W : Atom J Q → Prop =>
      modalList false (modalAtom Bool names) ((Finset.univ.filter W).toList))
      (Finset.univ.filter (B.delta q a)).toList)) Finset.univ.toList

theorem rising_ranks (names : Port J Q → Option V) (r : V → Color J) (q : Q) :
    numbered r (rising B names q) := by
  apply list_numbered
  intro a i
  cases i
  · apply list_numbered
    intro W
    apply list_numbered
    intro z
    unfold modalAtom
    cases names (z.2.2,z.2.1) <;> trivial
  · trivial

theorem rising_order (names : Port J Q → Option V) (q : Q) :
    (rising B names q).ordered (· ≤ ·) := by
  apply order_list
  intro a i
  cases i
  · apply order_list
    intro W
    apply order_list
    intro z
    unfold modalAtom
    cases names (z.2.2,z.2.1)
    · exact fun _ _ _ => id
    · trivial
  · exact fun _ _ le h => decide_eq_true ((of_decide_eq_true h).trans le)

theorem rising_exact (m : OrderedTest (· ≤ ·) B) (names : Port J Q → Option V)
    (q : Q) (t : Tree Bool) (e : Env V) (u : Addr) :
    meaning t (rising B names q) e u ↔ Win (active B t ∅ names e) true (u,q) := by
  rw [one_step (active_bound B t ∅ names e (n := 0) (by simp))]
  unfold rising
  rw [modal_some]
  let val := fun z : Atom J Q => readName e (names (z.2.2,z.2.1)) (z.1::u)
  have eq : ∀ a (x : Modal J Bool V), meaning t (modalFold false (.test (fun v => decide (a ≤ v))) x) e u ↔
      a ≤ t u ∧ meaning t x e u := by
    intro a x
    change (∀ i : Bool, meaning t (if i then .test (fun v => decide (a ≤ v)) else x) e u) ↔ _
    rw [Bool.forall_bool]
    change (meaning t x e u ∧ decide (a ≤ t u) = true) ↔ _
    simp [and_comm]
  simp only [eq,modal_some,modal_all,modal_atom,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and,active,Finset.notMem_empty,ite_false]
  exact ⟨fun ⟨a,l,_,h,k⟩ => m _ a _ l val (B.mono _ _ _ _ k h),
    fun h => ⟨t u,le_rfl,val,h,fun _ => id⟩⟩

theorem build_rising (pos : OrderedTest (· ≤ ·) B)
    (S : Finset (Port J Q)) (r : V → Color J) (names : Port J Q → Option V)
    (bound : ∀ z ∈ S, ∀ v, z.1 ≤ r v) :
    ∃ H : Q → Modal J Bool V, (∀ q, (H q).ordered (· ≤ ·)) ∧ (∀ q, numbered r (H q)) ∧
      ∀ q t e u, meaning t (H q) e u ↔ Win (active B t S names e) true (u,q) := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨rising B names,rising_order B names,rising_ranks B names r,rising_exact B pos names⟩
    obtain ⟨a,m,hi⟩ := largest_port S h
    have l : ∀ z ∈ S.erase a, ∀ v, z.1 ≤ extendEnv r a.1 v := by
      intro z p v
      have k := (Finset.mem_erase.mp p).2
      cases v
      · exact hi z k
      · exact bound z k _
    obtain ⟨F,o,n,e⟩ := ih (S.erase a) (Finset.erase_ssubset m) (extendEnv r a.1)
      (addPort a names) l
    refine ⟨fun q => replaceVar (plug (Modal.bind a.1 (F a.2))) (F q),
      ?_,modal_reduce B S a m hi r names (bound a m) F n e⟩
    intro q
    apply order_replace _ _ (o q)
    rintro (_|v)
    · exact o a.2
    · trivial

theorem positive_modal {H : Tree Bool → Prop} (h : PositiveLetter J H) :
    ∃ p : Modal J Bool Empty, numbered Empty.elim p ∧ p.ordered (· ≤ ·) ∧
      ∀ t, meaning t p Empty.elim [] ↔ H t := by
  obtain ⟨Q,fin,D,q,m,k⟩ := h
  have pos : OrderedTest (· ≤ ·) D := by
    rintro z (_|_) (_|_) e
    · exact fun _ => id
    · exact m z
    · exact False.elim ((by decide : ¬ (true ≤ false)) e)
    · exact fun _ => id
  let names : Port J Q → Option Empty := fun _ => none
  obtain ⟨F,o,n,e⟩ := build_rising D pos Finset.univ Empty.elim names (fun _ _ v => v.elim)
  refine ⟨F q,n q,o q,fun t => (e q t Empty.elim []).trans ?_⟩
  have eq : active D t Finset.univ names Empty.elim = run D t := by
    unfold active run
    congr 1
    funext x P
    simp
  rw [eq]
  exact k t

end Index
