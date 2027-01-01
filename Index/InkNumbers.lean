module
public import Index.InkPrograms
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective

theorem sign_codes [Fintype Q] [Fintype A] (J : Band)
    (al : Listing (Ink J (Glyph Q A))) (M : MachineRule Q A) (b : Bool) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n init bound,
      fixedLang al (larger J) n = loaded_startInk J init bound →
      (∃ u, readNumber al (f n) = some u) ∧
      meaningOf al (f n) = loaded_SignedInk J M init bound b := by
  have d : Regular (Readable J M) := by
    obtain ⟨S,f,B,e⟩ := legal_regular M
    refine ⟨J,iff_language (print_exact J J B) ?_⟩
    intro t
    simp only [e]
    rfl
  obtain ⟨dx⟩ := presentable.mpr (regular_layouts d)
  have r : Recognizes (larger J) (endInk J Q A) := by
    obtain ⟨S,f,B,e⟩ := tagged_regular (build_errors Q A)
    refine iff_language (print_exact (larger J) J B) ?_
    intro t
    apply exists_congr
    intro d
    simp only [e,Tagged]
    exact and_congr_left fun _ => ⟨fun ⟨_,⟨i,x,l,rfl⟩,p⟩ => ⟨i,x,l,p⟩,
      fun ⟨i,x,l,p⟩ => ⟨_,⟨i,x,l,rfl⟩,p⟩⟩
  obtain ⟨tx⟩ := fixed_available r
  let a : Ink J (Glyph Q A) := .inl (pad J)
  let x := fixedCode al a (larger J)
  let z := fun n => ink_leaves (x n) tx
  have h := ink_leaf_observed x (fun _ => tx) (fixed_observed al a (larger J) .id)
    (constant_table al a (forgetBand tx))
  obtain ⟨f,c,k⟩ := compile_family (observed_and (constant_table al a dx)
    (observed_neg (ink_evaluator_observed z h (!b))))
  refine ⟨f,c,fun n init bound w => ⟨(k n).1,(k n).2.trans ?_⟩⟩
  have dis : ∀ t, fixedLang al (larger J) n t → ¬ endInk J Q A t := by
    rw [w]
    exact loaded_ink_disjoint J M init bound
  have e := Cost.possible_exact (fun i => (z n i).test) (fun i => (z n i).start)
    (unitTest J) (D := Readable J M) dis (fun i => (z n i).spec) unit_exact
  unfold loaded_SignedInk
  rw [← w]
  funext t
  apply propext
  constructor
  · rintro ⟨⟨u,rfl⟩,l⟩
    refine ⟨u,fun i v => ?_,rfl⟩
    by_contra bad
    have s : i = !b := by cases i <;> cases b <;> first | rfl | contradiction
    exact l ((e u _).mpr (s ▸ v))
  · rintro ⟨u,s,rfl⟩
    refine ⟨⟨u,rfl⟩,fun r => ?_⟩
    have bad := s _ ((e u _).mp r)
    cases b <;> contradiction

end Cost
end Index
