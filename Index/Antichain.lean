module
public import Index.Choice
public import Mathlib.Combinatorics.SetFamily.LYM
@[expose] public section
namespace Index
open scoped Classical

variable {J K : Band} {Q G R : Type} [Fintype G]

theorem common_prefix (C : Test K (Letter J) R) (l h : Board J)
    (x : List G) {y z : List G}
    (le : VectorLE C (word l h (tagWord false y)) (word l h (tagWord false z))) :
    VectorLE C (word l h (tagWord false (x ++ y))) (word l h (tagWord false (x ++ z))) := by
  induction x with
  | nil => exact le
  | cons a x ih =>
    intro q
    change Accept C q (joinAt _ _ _) → Accept C q (joinAt _ _ _)
    rw [join_exact,join_exact]
    apply C.mono
    intro r
    split
    · exact id
    · exact ih _

variable [Fintype R]

theorem cut_antichain (C : Test K (Letter J) R) (l h : Board J)
    (x y : List G) (a : G) (n : ℕ)
    (avoid : ∀ m < n,
      let t := fun i => word l h (tagWord false (field x a i y))
      ¬ VectorLE C (t m) (t n) ∧ ¬ VectorLE C (t n) (t m)) :
    n < (Fintype.card R).choose (Fintype.card R / 2) := by
  let rest := fun i : ℕ => List.replicate i a ++ y
  let tail := fun i => word l h (tagWord false (rest i))
  let vec := fun i : Fin (n+1) => Finset.univ.filter (fun r => Accept C r (tail i.val))
  have lift : ∀ i j : Fin (n+1), vec i ⊆ vec j → VectorLE C (tail i.val) (tail j.val) :=
    fun _ _ sub r hr => (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hr⟩))).2
  have strict : ∀ i j : Fin (n+1), i < j → ¬ vec i ⊆ vec j ∧ ¬ vec j ⊆ vec i := by
    intro i j lt
    let z := x ++ List.replicate (n-j.val) a
    have eq : ∀ k, z ++ rest k = field x a (n-j.val+k) y := by
      intro k
      simp only [z,rest,field,List.replicate_add,List.append_assoc]
    have large : n-j.val+j.val = n := by omega
    have bad := avoid (n-j.val+i.val) (by omega)
    constructor
    · intro sub
      have p := common_prefix C l h z (y := rest i.val) (z := rest j.val) (lift i j sub)
      rw [eq,eq,large] at p
      exact bad.1 p
    · intro sub
      have p := common_prefix C l h z (y := rest j.val) (z := rest i.val) (lift j i sub)
      rw [eq,eq,large] at p
      exact bad.2 p
  have sep : ∀ i j, vec i ⊆ vec j → i = j := by
    intro i j sub
    by_contra ne
    rcases lt_or_gt_of_ne ne with p|p
    · exact (strict i j p).1 sub
    · exact (strict j i p).2 sub
  have inj : Function.Injective vec := fun i j e => sep i j e.subset
  have anti : IsAntichain (· ⊆ ·) (↑(Finset.univ.image vec) : Set (Finset R)) := by
    intro s hs t ht ne sub
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact ne (congrArg vec (sep i j sub))
  have bound := anti.sperner
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  exact bound

variable [Fintype Q]

theorem live_bound (M : MachineRule Q G) (H : Headers J (Letter J))
    (C : Test K (Letter J) R) (c : R)
    (test : Recognizes J (Accept C c))
    (sep : Separates (forcedTerms M H true) (forcedTerms M H false) (Accept C c))
    {n : ℕ} (live : computation M n ≠ none) :
    n < (Fintype.card R).choose (Fintype.card R / 2) := by
  obtain ⟨Y,fin,B,q,eq⟩ := test
  have split : Splits H (Domain J M) (Positives J M) (Negatives J M) B q := by
    intro x b s
    rw [eq]
    cases b
    · exact iff_of_false (sep.2 _ ⟨x,s,rfl⟩) Bool.false_ne_true
    · exact iff_of_true (sep.1 _ ⟨x,s,rfl⟩) rfl
  obtain ⟨l,h,pred,inv,stable⟩ :=
    stable_invariant (edge_length M) (start_vertex M) error_vertex H B q C c eq split
  let P := fun x : Text Q G => pred (fun i => Accept C i (word l h (tagWord false x)))
  obtain ⟨x,y,a,start,s,reach,probe⟩ := finite_witness live
  have closed : ∀ u v, Link Vertex (Edge M) u v → P u → P v :=
    fun u v e => (inv.2.2 u v e.1 e.2.1 e.2.2).mp
  have run : ∀ v, Relation.ReflTransGen (Link Vertex (Edge M)) start v → Vertex v ∧ P v := by
    intro v r
    induction r with
    | refl => exact ⟨start_vertex M _ s,inv.1 _ s⟩
    | tail _ e ih => exact ⟨e.2.1,closed _ _ e ih.2⟩
  obtain ⟨ok,yes⟩ := run _ reach
  apply cut_antichain C l h x y a
  intro m lt
  obtain ⟨check,first,step,err⟩ := probe m lt
  have no : ¬ P (field x a m y) := by
    intro r
    have all : ∀ j ≤ m, P (check j) := by
      intro j
      induction j with
      | zero => exact fun _ => closed _ _ first r
      | succ j ih => exact fun u => closed _ _ (step j u) (ih (by omega))
    exact inv.2.1 _ err (all m le_rfl)
  exact ⟨fun le => no ((stable _ _ first.1 ok le).mpr yes),
    fun le => no ((stable _ _ ok first.1 le).mp yes)⟩

theorem section_sperner (M : MachineRule Q G)
    (B : Test K (Letter J) R) (q : R) (a : Letter J)
    (test : Recognizes J (Accept B q))
    (diag : ∀ x, prescribed J M x → Accept B q (joinAt a x x))
    (miss : ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
      ¬ Accept B q (joinAt a x y))
    {I : Band} {S : Type} [Fintype S] (C : Test I (Letter J) S) (c : S)
    (eq : ∀ x, Accept C c x ↔ ∃ y, forcedTerms M (tags J) true y ∧ Accept B q (joinAt a x y)) :
    computation M ((Fintype.card S).choose (Fintype.card S / 2)) = none := by
  obtain ⟨recog,sep,_⟩ := sections_prescribed M B q a test diag miss
  have same := funext (fun x => propext (eq x))
  rw [← same] at recog sep
  by_contra live
  exact Nat.lt_irrefl _ (live_bound M (tags J) C c recog sep live)

end Index
