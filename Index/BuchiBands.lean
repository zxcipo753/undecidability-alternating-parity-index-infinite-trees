module
public import Index.SingletonDecision
@[expose] public section
namespace Index
namespace PrefixTopology
open scoped Classical
variable {J : Band} {A : Type} {L : Tree A → Prop}

def buchiBand : Band := ⟨1,2,by decide⟩
def coBand : Band := ⟨0,2,by decide⟩

def BuchiLanguage (L : Tree A → Prop) :=
  ∃ (S : Type) (_ : Fintype S) (D : NPTA buchiBand A S) (r : S), ∀ t, NRun D r t ↔ L t

theorem buchi_iff : Recognizes buchiBand L ↔ BuchiLanguage L := by
  constructor
  · rintro ⟨S,f,B,q,h⟩
    let l := base buchiBand
    let k : Color buchiBand := ⟨1,by decide⟩
    have m : RoundColors l k := ⟨by decide,.inr ⟨by decide,by decide⟩⟩
    have s : Supports B [l,k] := by
      intro x a P T w
      apply B.mono
      intro z
      apply w
      have e : z.2.2.val < 2 := z.2.2.isLt
      simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,k,l,base]
      omega
    exact ⟨_,inferInstance,breakpoint B l k,freshDebt q,fun t => (breakpoint_exact m s q t).trans (h t)⟩
  · rintro ⟨S,f,D,q,h⟩
    exact ⟨S,f,nondetTest D,q,fun t => (nondet_run _ _ _).trans (h t)⟩

theorem remove_double_shift (a : Recognizes (up (up J)) L) : Recognizes J L := by
  obtain ⟨S,f,B,q,h⟩ := a
  let m := fun i : Color (up (up J)) => (i : Color J)
  have r : Renames (J := up (up J)) (K := J) (List.finRange _) m := by
    constructor
    · intro i _
      have e : color (up (up J)) i = color J (m i) + 1 + 1 := by
        simp only [color,up,m]; omega
      rw [e,parity_succ,parity_succ,Bool.not_not]
    · intro i _ j _ g
      exact Nat.add_le_add_left (Nat.le_of_add_le_add_left g) _
  have s : Supports B (List.finRange _) :=
    fun _ _ _ _ k => B.mono _ _ _ _ (fun w => k w (List.mem_finRange _))
  exact ⟨S,f,widen B m,q,fun t => (rename_index s r t q).trans (h t)⟩

theorem co_iff : Recognizes coBand L ↔ BuchiLanguage (fun t => ¬ L t) := by
  rw [← buchi_iff]
  exact ⟨fun a => complement a,fun h =>
    remove_double_shift (iff_language (complement h) (fun _ => not_not))⟩

-- A decision procedure for nondeterministic Büchi feasibility is an external
-- input. Both reductions use the given algorithm once on an explicit table.
structure BuchiDecision (A : Type) where
  decideTable : {P : Tree A → Prop} → Presentation P → Bool
  correct : ∀ {P : Tree A → Prop} (x : Presentation P), decideTable x = true ↔ BuchiLanguage P

def twoTest (d : BuchiDecision A) (x : Presentation L) (odd : Bool) :=
  if odd then d.decideTable x else d.decideTable (negatePresentation x)

theorem two_test (d : BuchiDecision A) (x : Presentation L) (odd : Bool) :
    twoTest d x odd = true ↔ Recognizes (if odd then buchiBand else coBand) L := by
  cases odd
  · exact (d.correct (negatePresentation x)).trans co_iff.symm
  · exact (d.correct x).trans buchi_iff.symm

end PrefixTopology
end Index
