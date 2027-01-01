module
public import Index.BinaryTables
public import Index.FiniteFrames
@[expose] public section
namespace Index
namespace Compile
variable {J K : Band} {L : Tree Bool → Prop}

def sentence (x : FixedTable K L) : Mu K Unit Unit Empty :=
  letI := x.states.eq
  unlabel boolTags (onFrame (toFormula x.table listBool x.states x.start))

theorem sentence_exact (x : FixedTable K L) :
    (sentence x).ranked Empty.elim ∧ ∀ t, degreeTwo (unmarkedTree t) ∧
      (interp (unmarkedTree t) (sentence x) Empty.elim (original boolTags []) ↔ L t) := by
  let _ := x.states.eq
  let f := toFormula x.table listBool x.states x.start
  obtain ⟨n,e⟩ := formula_correct x.table listBool x.states x.start
  refine ⟨(unlabel_ranked _ _).mpr ((on_frame_rank _ _).mpr n),fun t => ⟨encoded_degree _ _ _,?_⟩⟩
  exact (binary_roundtrip boolTags (orderedTree t) () (onFrame f) []).trans
    ((Iff.of_eq (congrFun (on_frame_exact t f Empty.elim) [])).trans ((e t).trans (x.spec t)))

variable {Q G : Type} [Listable Q] [Listable G]

theorem generated_distinction (width : 3 ≤ J.width) (s : Span J K) (M : MachineRule Q G)
    (no : ¬ Halts M) (I : Band) (le : I.width ≤ J.width) (q : Mu I Unit Unit Empty)
    (n : q.ranked Empty.elim) :
    let p := sentence (alternating width s M)
    ∃ (Y : Type) (_ : Fintype Y) (N : Frame Unit Unit Y) (x : Y), degreeTwo N ∧
      ¬ (interp N q Empty.elim x ↔ interp N p Empty.elim x) := by
  classical
  intro p
  obtain ⟨np,e⟩ := sentence_exact (alternating width s M)
  by_contra fail
  have canonical : Canonical I (output J M) := by
    refine ⟨q,n,fun t => Iff.trans ?_ (e t).2⟩
    by_contra h
    obtain ⟨Y,f,N,x,d,b⟩ := finite_distinction listUnit n np true
      (unmarkedTree t) (original boolTags []) (fun _ => (e t).1) h
    exact fail ⟨Y,f,N,x,d rfl,b⟩
  have count := count_bound ((canonical_iff _).mp canonical)
  obtain ⟨iffJ,shift⟩ := output_exact width M
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at count
    exact no (iffJ.mp ((either_band count).resolve_right shift))
  · exact shift (fewer count lt)

end Compile
end Index
