module
public import Index.BinaryTables
public import Index.Source
@[expose] public section
namespace Index
namespace Compile
variable {Y R : Type} {J : Band}

def universalNumber [Listable Y] [Listable R] [Inhabited Y] (width : 3 ≤ J.width)
    (B : MachineRule R (Sheet Y)) (a b c : Y) (n : ℕ) : ℕ :=
  machineNumber width (loader B (a :: b :: List.replicate n c))

-- Only the fixed controller and alphabet are chosen. Both listings are
-- constant across the entire family of numerical inputs.
theorem universal_target (width : 3 ≤ J.width) :
    ∃ (Y R : Type) (_ : Listable Y) (_ : Listable R) (_ : Inhabited Y)
      (B : MachineRule R (Sheet Y)) (a b c : Y),
      let f := universalNumber width B a b c
      let T := fun n => NumericalIndex J (f n)
      (∀ n, T n ↔ (runUniversal n).Dom) ∧ REPred T ∧ ¬ ComputablePred T ∧
        (∀ p : ℕ → Prop, REPred p → p ≤₀ T) := by
  classical
  obtain ⟨Y,R,i,j,k,B,a,b,c,h⟩ := unary_compiler _ universal_part.dom_re
  let u : Listable Y := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  let v : Listable R := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  refine ⟨Y,R,u,v,j,B,a,b,c,?_⟩
  intro f T
  have e : ∀ n, T n ↔ (runUniversal n).Dom := fun n =>
    (machine_number width (loader B (a :: b :: List.replicate n c))).trans (h n)
  have eq : T = fun n => (runUniversal n).Dom := funext fun n => propext (e n)
  refine ⟨e,eq.symm ▸ universal_part.dom_re,?_,?_⟩
  · rw [eq]; exact universal_undecidable
  · rw [eq]; exact universal_hard

end Compile
end Index
