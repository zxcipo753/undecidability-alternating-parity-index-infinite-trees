module
public import Index.ColumnLists
@[expose] public section
namespace Index
namespace Effective
open Compile
variable {A : Type} {J : Band} {n : ℕ}

def Reflects (al : Listing A) (a : A) (r : ℕ → ℕ → Bool) (d : Raw)
    {L : Tree A → Prop} (x : Presentation L) :=
  shape d = sizeOfTest x ∧ ∀ g, evaluate (alphabet al) (letterId al a) r d g = true ↔
    L (unfoldGraph al a g)

def selected (al : Listing A) (m : Matrix J A n) :=
  ((columnsList al J n).states.filter m).map (column al)

theorem selected_mem (al : Listing A) (m : Matrix J A n) (c : Column) :
    c ∈ selected al m ↔ ∃ z, m z = true ∧ column al z = c := by
  simp [selected,(columnsList al J n).all]

theorem matrix_realizes (al : Listing A) {rel : A → A → Bool} {r : ℕ → ℕ → Bool}
    (h : ∀ x y, r (letterId al x) (letterId al y) = rel x y)
    (m : Matrix J A n) : Realizes al r (selected al m) (matrixTest rel m) := by
  intro q a P
  constructor
  · rintro ⟨b,v,t,y,w⟩
    exact ⟨_,(selected_mem al m _).mpr ⟨(q,b,v),y,rfl⟩,⟨rfl,(h b a).trans t⟩,
      fun z e => by
        obtain ⟨i,k,rfl⟩ := (support_iff v z).mp e
        exact w i k⟩
  · rintro ⟨c,e,⟨i,t⟩,w⟩
    obtain ⟨⟨p,b,v⟩,y,rfl⟩ := (selected_mem al m _).mp e
    obtain rfl : p = q := Fin.ext i
    exact ⟨b,v,(h b a).symm.trans t,y,fun z k => w _ ((support_iff v _).mpr ⟨z,k,rfl⟩)⟩

def trialData (al : Listing A) (m : Matrix J A n) (q : Fin n) : Raw :=
  (n,J.lo,J.width,q.val,selected al m)

theorem trial_reflects (al : Listing A) (a : A) {rel : A → A → Bool} {r : ℕ → ℕ → Bool}
    (h : ∀ x y, r (letterId al x) (letterId al y) = rel x y)
    (m : Matrix J A n) (q : Fin n) :
    Reflects al a r (trialData al m q) (candidate al rel m q) := by
  refine ⟨?_,evaluate_exact al a (matrix_realizes al h m) q⟩
  change (n,J.lo,J.width) = (count (listFin n),J.lo,J.width)
  rw [count_eq,Fintype.card_fin]

def trials (l : List ℕ) (J : Band) (n : ℕ) : List Raw :=
  (subsets (columnsOf l J.width n)).flatMap fun c =>
    (List.range n).map fun q => (n,J.lo,J.width,q,c)

theorem trials_rec (l : List ℕ) (J : Band) : Primrec (trials l J) := by
  change Primrec (fun n => trials l J n)
  unfold trials
  program
  exact (columns_rec l).comp (.const _) .id

theorem subsets_inside {X : Type} {s l : List X} (a : s ∈ subsets l) : s ⊆ l := by
  induction l generalizing s with
  | nil => simp [subsets] at a; rw [a]
  | cons x l ih =>
    rcases List.mem_append.mp a with p|p
    · exact List.Subset.trans (ih p) (List.subset_cons_of_subset _ (List.Subset.refl _))
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp p
      exact List.cons_subset_cons _ (ih h)

theorem selected_subset (al : Listing A) (m : Matrix J A n) :
    selected al m ∈ subsets (columnsOf (alphabet al) J.width n) := by
  classical
  rw [← columns_eq]
  let f := fun c => decide (∃ z, column al z = c ∧ m z = true)
  have eq : ∀ z, f (column al z) = m z := by
    intro z
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq,(column_inj al).eq_iff,exists_eq_left]
  have h := mem_subsets ((columnsList al J n).states.map (column al)) f
  simp only [List.filter_map,Function.comp_def,eq] at h
  exact h

theorem trial_in (al : Listing A) (m : Matrix J A n) (q : Fin n) :
    trialData al m q ∈ trials (alphabet al) J n :=
  List.mem_flatMap.mpr ⟨_,selected_subset al m,List.mem_map.mpr ⟨_,List.mem_range.mpr q.isLt,rfl⟩⟩

theorem trial_from (al : Listing A) (d : Raw) (h : d ∈ trials (alphabet al) J n) :
    ∃ (m : Matrix J A n) (q : Fin n), ∀ r a rel,
      (∀ x y, r (letterId al x) (letterId al y) = rel x y) →
        Reflects al a r d (candidate al rel m q) := by
  obtain ⟨c,hc,j⟩ := List.mem_flatMap.mp h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp j
  let m : Matrix J A n := fun z => c.contains (column al z)
  refine ⟨m,⟨q,List.mem_range.mp hq⟩,fun r a rel e => ?_⟩
  have eq : ∀ z, z ∈ c ↔ z ∈ selected al m := by
    intro z
    rw [selected_mem]
    constructor
    · intro i
      have h := subsets_inside hc i
      rw [← columns_eq] at h
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      exact ⟨_,List.contains_iff_mem.mpr i,rfl⟩
    · rintro ⟨w,t,rfl⟩
      exact List.contains_iff_mem.mp t
  refine ⟨(trial_reflects al a e m ⟨q,List.mem_range.mp hq⟩).1,?_⟩
  apply evaluate_exact al a _ (J := J) (B := matrixTest rel m) ⟨q,List.mem_range.mp hq⟩
  intro i b P
  simp only [eq]
  exact matrix_realizes al e m i b P

end Effective
end Index
