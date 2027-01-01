module
public import Index.TermTables
@[expose] public section
namespace Index
namespace Compile
variable {J : Band} {Q G : Type} [Listable Q] [Listable G]

theorem separator_implies_halts (M : MachineRule Q G) (H : Headers J (Letter J))
    {L : Board J → Prop} (test : Recognizes J L)
    (h : Separates (forcedTerms M H true) (forcedTerms M H false) L) : Halts M := by
  obtain ⟨Y,fin,B,q,e⟩ := test
  apply (partition_iff J M).mp
  apply extract_partition H B q (valid_promise J M).1
  intro x b s
  rw [e]
  cases b
  · exact iff_of_false (h.2 _ ⟨x,s,rfl⟩) Bool.false_ne_true
  · exact iff_of_true (h.1 _ ⟨x,s,rfl⟩) rfl

theorem cover_implies_halts (M : MachineRule Q G) (H : Headers J (Letter J))
    {U : Board J → Prop} (h : Feasible J U (forcedTerms M H)) : Halts M := by
  obtain ⟨Y,tests,_,z⟩ := h
  exact separator_implies_halts M H (tests true)
    ⟨fun x m => (z true x m).1,fun x m => (z false x m).2⟩
theorem forced_disjoint (J : Band) (M : MachineRule Q G) (t : Board J) :
    forcedTerms M (tags J) false t → ¬ forcedTerms M (tags J) true t := by
  rintro ⟨x,h,rfl⟩ ⟨y,k,e⟩
  obtain rfl := decoded_term e
  obtain ⟨i,w⟩ := values_exist (valid_promise J M).2.1 y
  exact Bool.false_ne_true ((h i w).symm.trans (k i w))

theorem separation_iff (width : 3 ≤ J.width) (M : MachineRule Q G) :
    (∃ L, Recognizes J L ∧ Separates (forcedTerms M (tags J) true)
      (forcedTerms M (tags J) false) L) ↔ Halts M := by
  constructor
  · rintro ⟨_,h,e⟩
    exact separator_implies_halts M (tags J) h e
  · intro h
    obtain ⟨L,r,e⟩ := partition_evaluator width ((partition_iff J M).mpr h)
    refine ⟨L true,r true,?_,?_⟩
    · rintro _ ⟨x,s,rfl⟩
      obtain ⟨i,v,a⟩ := e x
      exact (a true).mpr (s i v).symm
    · rintro _ ⟨x,s,rfl⟩ p
      obtain ⟨i,v,a⟩ := e x
      exact Bool.false_ne_true ((s i v).symm.trans ((a true).mp p).symm)

theorem prescribed_test (width : 3 ≤ J.width) (M : MachineRule Q G) :
    Recognizes J (prescribed J M) := fixed_language (coverCode width M)

theorem forced_sub (J : Band) (M : MachineRule Q G) (i : Bool) (t : Board J) :
    forcedTerms M (tags J) i t → prescribed J M t := by
  rintro ⟨x,_,rfl⟩
  exact forms_inclusion (enlarged_sub J M) x

theorem prescribed_iff (width : 3 ≤ J.width) (M : MachineRule Q G) :
    Feasible J (prescribed J M) (forcedTerms M (tags J)) ↔ Halts M := by
  refine ⟨cover_implies_halts M (tags J),fun h => ?_⟩
  obtain ⟨L,r,cov,leaves⟩ := enlarged_bits J M h
  unfold Recognizes at r
  choose X fin B p e using r
  choose Y fy C q z using fun k : Bool × Bool => marked_tests width k.1 k.2
  let F := evalTest B p C q
  have bits : ∀ x : Term J (Domain J M), ∃ i, Values (Positives J M) (Negatives J M) x i ∧
      ∀ j, Accept F (.inl j) (render (tags J) x) ↔ j = i := by
    apply actual_bits B p C q _ z
    intro t v
    obtain ⟨i,s,a,w⟩ := leaves t v
    exact ⟨i,s,a,fun j => (e j t).trans (w j)⟩
  have yes : ∀ t, enlargedLeaf J M t → ∃ i, Accept (B i) (p i) t := by
    intro t l
    obtain ⟨i,u⟩ := cov t l
    exact ⟨i,(e i _).mpr u⟩
  let P := fun i t => prescribed J M t ∧ Accept F (.inl i) t
  refine ⟨P,fun i => inter (prescribed_test width M)
    ⟨_,inferInstance,F,.inl i,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,m⟩ := eval_coverage B p C q yes z x
      exact ⟨i,⟨x,rfl⟩,m⟩
    · exact fun ⟨_,w⟩ => w.1
  · rintro i _ ⟨x,s,rfl⟩
    obtain ⟨j,v,a⟩ := bits x
    have eq := s j v
    subst j
    refine ⟨⟨forms_inclusion (enlarged_sub J M) x,(a _).mpr rfl⟩,fun u => ?_⟩
    have imp := (a _).mp u.2
    cases i <;> contradiction

theorem separation_instance (width : 3 ≤ J.width) (M : MachineRule Q G) :
    let v := signedCode J M
    (∀ x, Accept (v false).test (v false).start x → ¬ Accept (v true).test (v true).start x) ∧
      ((∃ k, separateSearch (listing _) J (v true) (v false) k = true) ↔ Halts M) := by
  intro v
  rw [separation_search]
  simp only [(v _).spec]
  exact ⟨forced_disjoint J M,separation_iff width M⟩

theorem cover_instance (width : 3 ≤ J.width) (M : MachineRule Q G) :
    let v := signedCode J M
    let d := coverCode width M
    (∀ i x, Accept (v i).test (v i).start x → Accept d.test d.start x) ∧
    (∀ x, Accept (v false).test (v false).start x → ¬ Accept (v true).test (v true).start x) ∧
      ((∃ k l, coverSearch (listing _) J (forgetBand d) v k l = true) ↔ Halts M) := by
  intro v d
  rw [cover_search]
  simp only [(v _).spec,d.spec]
  exact ⟨forced_sub J M,forced_disjoint J M,prescribed_iff width M⟩

end Compile
end Index
