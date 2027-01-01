module
public import Index.Candidates
@[expose] public section
namespace Index

variable {A : Type} {D L N P : Tree A → Prop} {V : Bool → Tree A → Prop}

def separateSearch (al : Listing A) (J : Band) (p : Presentation P) (n : Presentation N) :=
  ordinarySearch al J (fun _ y => included al p y && included al n (negatePresentation y))

theorem separation_search (al : Listing A) (J : Band) (p : Presentation P) (n : Presentation N) :
    (∃ k, separateSearch al J p n k = true) ↔ ∃ H, Recognizes J H ∧ Separates P N H := by
  apply ordinary_search
  intro H y
  simp only [Bool.and_eq_true,included_exact,Separates]

abbrev PairJudge (A : Type) := ∀ L : Tree A → Prop, Presentation L → Judge A

def pairSearch (al : Listing A) (J : Band) (j : PairJudge A) (m n : ℕ) :=
  ordinarySearch al J (fun L x => ordinarySearch al J (j L x) n) m

theorem search_steps (al : Listing A) (J : Band) (j : ℕ → Judge A)
    (P : (Tree A → Prop) → Prop) (spec : ∀ L x, (∃ n, j n L x = true) ↔ P L) :
    (∃ m n, ordinarySearch al J (j n) m = true) ↔ ∃ L, Recognizes J L ∧ P L := by
  let _ := al.eq
  let rel := fun a b : A => decide (a = b)
  simp only [ordinarySearch,candidateSearch,List.any_eq_true]
  constructor
  · rintro ⟨m,n,d,_,q,_,h⟩
    exact ⟨_,⟨Fin m,inferInstance,matrixTest rel d,q,fun _ => Iff.rfl⟩,
      (spec _ (candidate al rel d q)).mp ⟨n,h⟩⟩
  · rintro ⟨L,⟨S,f,B,q,e⟩,h⟩
    have order : OrderedTest (fun a b => rel a b = true) B := by
      intro _ a b v
      obtain rfl := of_decide_eq_true v
      exact fun _ => id
    obtain ⟨d,s,specD⟩ := matrix_complete rel (by simp [rel]) B q order
    have eq : Accept (matrixTest rel d) s = L :=
      funext (fun t => propext ((specD t).trans (e t)))
    obtain ⟨n,r⟩ := (spec _ (candidate al rel d s)).mpr (eq.symm ▸ h)
    exact ⟨_,n,d,(matrices al J _).all d,s,List.mem_finRange _,r⟩

theorem pair_search (al : Listing A) (J : Band) (j : PairJudge A)
    (P : (Tree A → Prop) → (Tree A → Prop) → Prop)
    (spec : ∀ L x N y, j L x N y = true ↔ P L N) :
    (∃ m n, pairSearch al J j m n = true) ↔
      ∃ L, Recognizes J L ∧ ∃ N, Recognizes J N ∧ P L N :=
  search_steps al J (fun n L x => ordinarySearch al J (j L x) n) _
    (fun L x => ordinary_search al J (j L x) (P L) (spec L x))

def partitionSearch (al : Listing A) (J : Band) (d : Presentation D)
    (p : Presentation P) (n : Presentation N) :=
  pairSearch al J (fun _ x _ y =>
    included al p x && included al n y &&
    sameLanguage al (conjoin d x) (conjoin d (negatePresentation y)))

theorem partition_search (al : Listing A) (J : Band) (d : Presentation D)
    (p : Presentation P) (n : Presentation N) :
    (∃ i j, partitionSearch al J d p n i j = true) ↔ Partition J D P N := by
  let test := fun X Y : Tree A → Prop => (∀ t, P t → X t) ∧ (∀ t, N t → Y t) ∧
    ∀ t, D t → (X t ↔ ¬ Y t)
  unfold partitionSearch
  rw [pair_search al J _ test (by
    intro X x Y y
    simp only [Bool.and_eq_true,included_exact,same_language,test]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,fun t h => ⟨fun r => ((c t).mp ⟨h,r⟩).2,
      fun r => ((c t).mpr ⟨h,r⟩).2⟩⟩,fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,fun t =>
        and_congr_right (c t)⟩⟩)]
  constructor
  · rintro ⟨X,a,Y,b,c⟩
    exact ⟨fun i => if i then X else Y,by rintro (_|_); exact b; exact a,c⟩
  · rintro ⟨H,a,c⟩
    exact ⟨_,a true,_,a false,c⟩

def disjoin (x : Presentation L) (y : Presentation N) : Presentation (fun t => L t ∨ N t) :=
  rephrase (negatePresentation (conjoin (negatePresentation x) (negatePresentation y)))
    (by intro t; tauto)

def coverSearch (al : Listing A) (J : Band) (d : Presentation D) (v : ∀ i, Presentation (V i)) :=
  pairSearch al J (fun _ x _ y => sameLanguage al d (disjoin x y) &&
    included al (v false) (conjoin x (negatePresentation y)) &&
    included al (v true) (conjoin y (negatePresentation x)))

theorem cover_search (al : Listing A) (J : Band) (d : Presentation D) (v : ∀ i, Presentation (V i)) :
    (∃ i j, coverSearch al J d v i j = true) ↔ Feasible J D V := by
  let test := fun X Y : Tree A → Prop => Covers D V (fun i => if i then Y else X)
  unfold coverSearch
  rw [pair_search al J _ test (by
    intro X x Y y
    simp only [test,Covers,Bool.forall_bool,Bool.exists_bool,Bool.and_eq_true,included_exact,
      same_language,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false,and_assoc])]
  constructor
  · rintro ⟨X,a,Y,b,c⟩
    exact ⟨fun i => if i then Y else X,by rintro (_|_); exact a; exact b,c⟩
  · rintro ⟨H,a,c⟩
    refine ⟨_,a false,_,a true,?_⟩
    unfold test
    rw [show (fun i : Bool => if i then H true else H false) = H by funext i; cases i <;> rfl]
    exact c

end Index
