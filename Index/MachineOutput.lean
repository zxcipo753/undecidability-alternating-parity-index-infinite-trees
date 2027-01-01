module
public import Index.MachineTables
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

-- The same pair and NPTA are obtained from a single transition table.
-- The sizes of the alphabet and the controller are not fixed in advance.
theorem simultaneous_outputs (width : 3 ≤ J.width) :
    ∃ f : ℕ → Trio, Computable f ∧ ∀ (S T : Type) (s : Listing S) (t : Listing T)
      (M : MachineRule S T),
      let v := f (code (machine s t M))
      let L := meaningOf listBool v.2.1
      agreeND v.2.1 v.1 ∧ WidthPromise J v.2 ∧
      (Halts M ↔ NumericalIndex J v.1) ∧ (Halts M ↔ Recognizes J L) ∧
      (Halts M ↔ Minimum L J.width) ∧ (¬ Halts M ↔ Minimum L (J.width+1)) := by
  obtain ⟨g,h,e⟩ := width_hard width terminal terminal_re
  obtain ⟨k,r,w⟩ := to_nondeterministic
  refine ⟨_,(r.comp (Computable.fst.comp h)).pair h,fun S T s t M => ?_⟩
  let n := code (machine s t M)
  have u := (machine_halts s t M).symm
  have m := u.trans (e n).2.1
  have a := m.trans (two_widths (e n).1.1 (e n).1.2.2.2.1).1
  have b : Halts M ↔ NumericalIndex J (k (g n).1) := by
    obtain ⟨d,p,q⟩ := w (g n).1
    exact a.trans (by simp [NumericalIndex,AlternatingIndex,p,q])
  exact ⟨w _,(e n).1,b,a,m,(not_congr u).trans (e n).2.2⟩

theorem machine_gap_one (width : 3 ≤ J.width) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ (S T : Type) (s : Listing S) (t : Listing T)
      (M : MachineRule S T),
      let v := f (code (machine s t M))
      let L := meaningOf listBool v.1
      IncreasingCode J v.1 ∧ OrderedCode (larger J) v.2 ∧ L = meaningOf listBool v.2 ∧
      Minimum L J.width ∧ (Halts M ↔ PositiveLetter J L) ∧
      (Halts M ↔ PositiveMinimum L J.width) ∧ (¬ Halts M ↔ PositiveMinimum L (J.width+1)) := by
  obtain ⟨f,r,e⟩ := adjacent_gap width terminal terminal_re
  refine ⟨f,r,fun S T s t M => ?_⟩
  obtain ⟨a,b,c,d,u,v,w⟩ := e (code (machine s t M))
  have h := (machine_halts s t M).symm
  exact ⟨a,b,c,d,h.trans u,h.trans v,(not_congr h).trans w⟩

end Uniform
end Effective
end Index
