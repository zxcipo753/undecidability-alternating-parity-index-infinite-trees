module
public import Index.HardCover
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {J : Band} {X : Type} [Primcodable X]

theorem hard_undecidable {P : X → Prop}
    (h : ∀ p : ℕ → Prop, REPred p → p ≤₀ P) : ¬ ComputablePred P :=
  fun c => universal_undecidable
    (ComputablePred.computable_of_manyOneReducible (h _ universal_part.dom_re) c)

theorem no_promised_decider {P R : X → Prop}
    (h : ∀ p : ℕ → Prop, REPred p → ∃ f : ℕ → X, Computable f ∧
      ∀ n, R (f n) ∧ (p n ↔ P (f n))) :
    ¬ ∃ D : X → Prop, ComputablePred D ∧ ∀ x, R x → (D x ↔ P x) := by
  rintro ⟨D,c,e⟩
  apply hard_undecidable _ c
  intro p hp
  obtain ⟨f,r,u⟩ := h p hp
  exact ⟨f,r,fun n => (u n).2.trans (e _ (u n).1).symm⟩

theorem partition_complete (J : Band) :
    REPred (PartitionProblem (boards J) J) ∧
    (∀ p : ℕ → Prop, REPred p → p ≤₀ PartitionProblem (boards J) J) ∧
    ¬ ∃ D : Trio → Prop, ComputablePred D ∧
      ∀ x, ValidPartition J x → (D x ↔ PartitionProblem (boards J) J x) := by
  let _ : Nonempty (Letter J) := ⟨pad J⟩
  refine ⟨partition_re _ _,fun p hp => ?_,no_promised_decider (partition_hard J)⟩
  obtain ⟨f,h,u⟩ := partition_hard J p hp
  exact ⟨f,h,fun n => (u n).2⟩

theorem separation_complete (width : 3 ≤ J.width) :
    REPred (SeparationProblem (boards J) J) ∧
    (∀ p : ℕ → Prop, REPred p → p ≤₀ SeparationProblem (boards J) J) ∧
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧
      ∀ x, ValidPair J x → (D x ↔ SeparationProblem (boards J) J x) := by
  let _ : Nonempty (Letter J) := ⟨pad J⟩
  refine ⟨separation_re _ _,fun p hp => ?_,no_promised_decider (separation_hard width)⟩
  obtain ⟨f,h,u⟩ := separation_hard width p hp
  exact ⟨f,h,fun n => (u n).2⟩

theorem cover_complete (width : 3 ≤ J.width) :
    REPred (CoverProblem (boards J) J) ∧
    (∀ p : ℕ → Prop, REPred p → p ≤₀ CoverProblem (boards J) J) ∧
    ¬ ∃ D : Trio → Prop, ComputablePred D ∧
      ∀ x, ValidCover J x → (D x ↔ CoverProblem (boards J) J x) := by
  let _ : Nonempty (Letter J) := ⟨pad J⟩
  refine ⟨cover_re _ _,fun p hp => ?_,no_promised_decider (cover_hard width)⟩
  obtain ⟨f,h,u⟩ := cover_hard width p hp
  exact ⟨f,h,fun n => (u n).2⟩

end Effective
end Index
