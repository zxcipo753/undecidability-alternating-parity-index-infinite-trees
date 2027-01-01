module
public import Index.InkGap
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

-- The cost program may diverge outside the promise. It need only report
-- an upper bound on the number of priorities supporting its output.
theorem unbounded_conversion (three : J.width = 3) (cost : ℕ →. ℕ) (alg : Partrec cost)
    (sound : ∀ k, IncreasingCode J k → ∃ m, cost k = Part.some m ∧
      PositiveCount (meaningOf listBool k) m) (b : ℕ) :
    ∃ k m, IncreasingCode J k ∧ Minimum (meaningOf listBool k) 3 ∧
      PositiveMinimum (meaningOf listBool k) 3 ∧ cost k = Part.some m ∧ b < m := by
  let G : Band := ⟨J.lo,b+4,by omega⟩
  obtain ⟨f,c,w⟩ := prescribed_gap three.ge (show J.width < G.width by unfold G; simp; omega)
    _ universal_part.dom_re
  choose m e good using fun i => sound (f i).1 (w i).1
  have r : Computable m := by
    change Partrec (fun i => Part.some (m i))
    exact (alg.comp (Computable.fst.comp c)).of_eq e
  by_contra bad
  apply universal_undecidable
  have d : Primrec (fun n : ℕ => decide (b < n)) := (Primrec.nat_lt.comp (.const b) .id).decide
  refine ComputablePred.computable_iff.mpr ⟨_,(notP d).to_comp.comp r,funext ?_⟩
  intro i
  have t := (w i).2.2.2.2.2.1
  have s := (w i).2.2.2.2.2.2
  apply propext
  rw [Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro h gt
    apply bad
    rw [← three]
    exact ⟨_,_,(w i).1,(w i).2.2.2.1,t.mp h,e i,gt⟩
  · intro h
    by_contra n
    exact (s.mp n).2 _ (show m i < G.width by unfold G; simp; omega) (good i)

end Cost
end Index
