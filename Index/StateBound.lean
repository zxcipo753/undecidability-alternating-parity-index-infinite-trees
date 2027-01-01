module
public import Index.MachineOutput
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 400000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

-- The numerical bound may depend on the whole input, and need only
-- bound the size of some witness when the answer is affirmative.
theorem hit {L : Tree Bool → Prop} (x : Presentation L)
    [Fintype Q] (B : Test J Bool Q) (q : Q)
    (h : ∀ t, Accept B q t ↔ L t) :
    indexSearch listBool J x (Fintype.card Q) = true := by
  let rel := same listBool
  have rise : OrderedTest (fun x y => rel x y = true) B := by
    intro i x y e
    obtain rfl := (same_iff _ _ _).mp e
    exact fun _ => id
  obtain ⟨m,s,e⟩ := matrix_complete rel (fun x => (same_iff _ _ _).mpr rfl) B q rise
  simp only [indexSearch,ordinarySearch,candidateSearch,
    List.any_eq_true,same_language]
  refine ⟨m,(matrices _ _ _).all m,s,List.mem_finRange _,?_⟩
  exact fun t => (e t).trans (h t)

theorem small_search (J : Band) (n : ℕ) (d : InputCode) (a : readInput n = some d)
    [Fintype Q] (B : Test J Bool Q) (q : Q)
    (h : ∀ t, Accept B q t ↔ inputLanguage d t) :
    numericSearch J n (Fintype.card Q) = true := by
  obtain ⟨f,_,e⟩ := input_search_known J
  have s := guard_search J f e n (Fintype.card Q)
  have l := read_valid n
  rw [a] at l
  have u : f (n,Fintype.card Q) = inputSearch J d (Fintype.card Q) :=
    e ⟨n,Fintype.card Q,d,a⟩
  exact s.symm.trans (by rw [l,Bool.and_eq_true]; exact ⟨rfl,u.trans (hit (inputPresentation d) B q h)⟩)

theorem no_state_bound (width : 3 ≤ J.width) (b : ℕ → ℕ) (hb : Computable b) :
    ¬ ∀ n d, readInput n = some d → Recognizes J (inputLanguage d) →
      ∃ (S : Type) (_ : Fintype S) (B : Test J Bool S) (q : S),
        Fintype.card S ≤ b n ∧ ∀ t, Accept B q t ↔ inputLanguage d t := by
  intro w
  let test := fun z : Duo => (List.range (z.2+1)).any (numericSearch J z.1)
  have r : Primrec test := anyP (rangeP (addP .snd (.const 1)))
    ((numericSearch_primrec J).comp (fstP .fst) .snd)
  apply (main_theorem width).2.2
  refine ComputablePred.computable_iff.mpr ⟨_,r.to_comp.comp (Computable.id.pair hb),funext ?_⟩
  intro n
  apply propext
  symm
  change (List.range (b n + 1)).any (numericSearch J n) = true ↔ NumericalIndex J n
  rw [List.any_eq_true]
  constructor
  · exact fun ⟨k,_,e⟩ => (numeric_search _ _).mp ⟨k,e⟩
  · rintro ⟨d,a,h⟩
    obtain ⟨S,f,B,q,l,e⟩ := w n d a h
    exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le l),small_search _ _ _ a B q e⟩

end Uniform
end Effective
end Index
