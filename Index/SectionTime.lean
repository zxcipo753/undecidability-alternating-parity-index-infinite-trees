module
public import Index.Bound
@[expose] public section
namespace Index
open scoped Classical

variable {J K : Band} {Q G R : Type} [Fintype Q] [Fintype G] [Fintype R]

-- Only C has a known state count. The witness for recognition in J
-- can be arbitrarily large.
theorem separator_deadline (M : MachineRule Q G) (H : Headers J (Letter J))
    (C : Test K (Letter J) R) (c : R)
    (test : Recognizes J (Accept C c))
    (sep : Separates (forcedTerms M H true) (forcedTerms M H false) (Accept C c)) :
    computation M (2 ^ (2 ^ Fintype.card R)) = none := by
  obtain ⟨Y,fin,B,q,eq⟩ := test
  have split : Splits H (Domain J M) (Positives J M) (Negatives J M) B q := by
    intro x b s
    rw [eq]
    cases b
    · exact iff_of_false (sep.2 _ ⟨x,s,rfl⟩) Bool.false_ne_true
    · exact iff_of_true (sep.1 _ ⟨x,s,rfl⟩) rfl
  obtain ⟨F,inv⟩ := bounded_invariant (edge_length M) (start_vertex M) error_vertex H B q C c eq split
  by_contra live
  have lt := computation_bound F inv (finite_witness live)
  rw [truth_card,truth_card] at lt
  exact Nat.lt_irrefl _ lt

-- First obtain both presentations of exactly the same existential
-- section, then use the bound from the supplied unrestricted one.
theorem independent_deadline (M : MachineRule Q G) (H : Headers J (Letter J))
    (C : Test K (Letter J) R) (c : R) (a : Letter J)
    (test : Recognizes J (Accept C c))
    (diag : ∀ x, forcedTerms M H true x → Accept C c (joinAt a x x))
    (miss : ∀ x y, forcedTerms M H false x → forcedTerms M H true y →
      ¬ Accept C c (joinAt a x y)) :
    computation M (2 ^ (2 ^ (Fintype.card R + 1))) = none := by
  obtain ⟨Y,fin,B,q,eq⟩ := test
  obtain ⟨D,d⟩ := section_bound C c a (forcedTerms M H true)
  obtain ⟨E,e⟩ := section_bound B q a (forcedTerms M H true)
  have t : Recognizes J (Accept D none) := by
    refine ⟨_,inferInstance,E,none,fun x => ?_⟩
    simp only [d,e,eq]
  have sep : Separates (forcedTerms M H true) (forcedTerms M H false) (Accept D none) := by
    constructor
    · exact fun x p => (d x).mpr ⟨x,p,diag x p⟩
    · intro x n h
      obtain ⟨y,p,z⟩ := (d x).mp h
      exact miss x y n p z
  simpa only [Fintype.card_option] using separator_deadline M H D none t sep

-- A relation selected on all inputs only has to meet the specification
-- on halting inputs. Its state count alone gives this bounded test.
theorem choice_decides (M : MachineRule Q G) (H : Headers J (Letter J))
    (C : Test K (Letter J) R) (c : R) (a : Letter J)
    (good : Halts M → Recognizes J (Accept C c) ∧
      (∀ x, forcedTerms M H true x → Accept C c (joinAt a x x)) ∧
      ∀ x y, forcedTerms M H false x → forcedTerms M H true y →
        ¬ Accept C c (joinAt a x y)) :
    Halts M ↔ computation M (2 ^ (2 ^ (Fintype.card R + 1))) = none := by
  refine ⟨fun h => ?_,fun e => ⟨_,e⟩⟩
  obtain ⟨t,d,m⟩ := good h
  exact independent_deadline M H C c a t d m

end Index
