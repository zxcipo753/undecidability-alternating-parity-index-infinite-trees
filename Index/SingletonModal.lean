module
public import Index.SingletonDecision
public import Index.IncreasingFormula
@[expose] public section
namespace Index
namespace PrefixTopology
open scoped Classical
variable {J : Band} {V W Q I A : Type}
set_option maxHeartbeats 1200000

def OnlyBase : {V : Type} → Modal J A V → Prop
  | _, .test _ | _, .ref _ => True
  | _, .fork _ f => ∀ i, OnlyBase (f i)
  | _, .next _ p => OnlyBase p
  | _, .bind c p => c = base J ∧ OnlyBase p

theorem base_compiler (p : Modal J A V) (r : V → Color J) (n : numbered r p)
    (h : OnlyBase p) : ∀ q, (compileModal p r n).machine.rank q = base J := by
  induction p with
  | test | ref => exact fun _ => rfl
  | next d p i =>
    rintro (_|q)
    · rfl
    · exact i r n h q
  | fork b f i =>
    rintro (_|⟨d,q⟩)
    · rfl
    · exact i d r (n d) (h d) q
  | bind c p i =>
    intro q
    change max c ((compileModal p (extendEnv r c) n.2).machine.rank q) = _
    exact (congrArg₂ max h.1 (i _ n.2 h.2 q)).trans (max_self _)

theorem base_support (p : Modal J A Empty) (n : numbered Empty.elim p)
    (h : OnlyBase p) : Supports (closeGame (compileModal p Empty.elim n).machine) [base J] := by
  intro q a P S m
  apply (compileModal p Empty.elim n).machine.mono _ _ _ _ _ _ (fun _ => id)
  intro w _ l
  apply m
  rw [base_compiler _ _ _ h] at l
  exact List.mem_singleton.mpr (le_antisymm l (base_le _))

theorem base_rename (p : Modal J A V) (f : V → W) (h : OnlyBase p) :
    OnlyBase (renameVar f p) := by
  induction p generalizing W with
  | test | ref => trivial
  | next _ _ i => exact i f h
  | bind _ _ i => exact ⟨h.1,i _ h.2⟩
  | fork _ _ i => exact fun j => i j f (h j)


theorem base_replace (p : Modal J A V) (f : V → Modal J A W) (h : OnlyBase p)
    (k : ∀ v, OnlyBase (f v)) : OnlyBase (replaceVar f p) := by
  induction p generalizing W with
  | test => trivial
  | ref => exact k _
  | next _ _ i => exact i f h k
  | fork _ _ i => exact fun j => i j f (h j) k
  | bind _ _ i =>
    refine ⟨h.1,i (raised f) h.2 ?_⟩
    rintro (_|v)
    · trivial
    · exact base_rename _ _ (k v)

theorem base_list (b : Bool) (f : I → Modal J A V) (l : List I)
    (h : ∀ i, OnlyBase (f i)) : OnlyBase (modalList b f l) := by
  induction l with
  | nil => trivial
  | cons i l j =>
    intro d
    cases d
    · exact j
    · exact h _

variable [Fintype Q] (B : Test J Bool Q)

theorem base_rising (names : Port J Q → Option V) (q : Q) : OnlyBase (rising B names q) := by
  apply base_list
  intro a i
  cases i
  · apply base_list
    intro W
    apply base_list
    intro z
    unfold modalAtom
    cases names (z.2.2,z.2.1) <;> trivial
  · trivial


theorem base_step (names : Port J Q → Option V) (q : Q) : OnlyBase (stepFormula B names q) := by
  apply base_list
  intro a i
  cases i
  · apply base_list
    intro W
    apply base_list
    intro z
    unfold modalAtom
    cases names (z.2.2,z.2.1) <;> trivial
  · trivial

theorem base_build (b : Bool) (pos : b = true → OrderedTest (· ≤ ·) B)
    (S : Finset (Port J Q)) (r : V → Color J) (names : Port J Q → Option V)
    (small : ∀ z ∈ S, z.1 = base J) :
    ∃ H : Q → Modal J Bool V, (∀ q, OnlyBase (H q)) ∧
      (b = true → ∀ q, (H q).ordered (· ≤ ·)) ∧ (∀ q, numbered r (H q)) ∧
      ∀ q t e u, meaning t (H q) e u ↔ Win (active B t S names e) true (u,q) := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      cases b
      · exact ⟨stepFormula B names,base_step B names,by simp,step_numbered B names r,step_meaning B names⟩
      · exact ⟨rising B names,base_rising B names,fun _ => rising_order B names,
          rising_ranks B names r,rising_exact B (pos rfl) names⟩
    obtain ⟨a,m,hi⟩ := largest_port S h
    obtain ⟨F,s,o,n,e⟩ := ih (S.erase a) (Finset.erase_ssubset m) (extendEnv r a.1)
      (addPort a names) (fun _ k => small _ (Finset.mem_erase.mp k).2)
    refine ⟨fun q => replaceVar (plug (Modal.bind a.1 (F a.2))) (F q),
      ?_,?_,modal_reduce B S a m hi r names (fun _ => (small a m).le.trans (base_le _)) F n e⟩
    · intro q
      apply base_replace _ _ (s q)
      rintro (_|v)
      · exact ⟨small a m,s a.2⟩
      · trivial
    · intro i q
      apply order_replace _ _ (o i q)
      rintro (_|v)
      · exact o i a.2
      · trivial

def SingleFormula (k : ℕ) (b : Bool) (L : Tree Bool → Prop) :=
  ∃ p : Modal (singleBand k) Bool Empty, OnlyBase p ∧ numbered Empty.elim p ∧
    (b = true → p.ordered (· ≤ ·)) ∧ ∀ t, meaning t p Empty.elim [] ↔ L t

theorem singleton_modal (k : ℕ) (b : Bool) (L : Tree Bool → Prop) :
    SingleFormula k b L ↔
    ∃ (Q : Type) (_ : Fintype Q) (D : Test (singleBand k) Bool Q) (q : Q),
      Supports D [base (singleBand k)] ∧ (b = true → OrderedTest (· ≤ ·) D) ∧
      ∀ t, Accept D q t ↔ L t := by
  constructor
  · rintro ⟨p,h,n,o,e⟩
    let a := compileModal p Empty.elim n
    exact ⟨_,a.finite,closeGame a.machine,a.start,base_support p n h,
      fun i q x y m P => compile_order _ p _ n (o i) q x y m Empty.elim P,
      fun t => (compiled_modal a t).trans (e t)⟩
  · rintro ⟨U,f,D,q,s,o,g⟩
    let names : Port (singleBand k) U → Option Empty := fun _ => none
    let S := Finset.univ.filter (fun z : Port (singleBand k) U => z.1 = base _)
    obtain ⟨F,y,w,n,e⟩ := base_build D b o S Empty.elim names (fun _ m => (Finset.mem_filter.mp m).2)
    refine ⟨F q,y q,n q,fun i => w i q,fun t => (e q t Empty.elim []).trans ?_⟩
    have eq : active D t S names Empty.elim = run D t := by
      unfold active run
      congr 1
      funext x P
      apply propext
      constructor <;> apply s <;> intro z h <;>
        simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_singleton.mp h,ite_true] <;>
        exact id
    rw [eq]
    exact g t

theorem increasing_singleton {k : ℕ} {L : Tree Bool → Prop}
    (inc : UpwardBits L) (r : Single k L) : SingleFormula k true L := by
  obtain ⟨U,f,D,q,s,m,h⟩ := width_one_positive k inc r
  refine (singleton_modal _ _ _).mpr ⟨U,f,D,q,s,?_,h⟩
  rintro _ z (_|_) (_|_) e
  · exact fun _ => id
  · exact m z
  · exact False.elim ((by decide : ¬ (true ≤ false)) e)
  · exact fun _ => id

end PrefixTopology
end Index
