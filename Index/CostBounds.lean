module
public import Index.OrderedPrediction
@[expose] public section
namespace Index
namespace Cost
variable {Q A : Type} {J G : Band} {P : Tree Bool → Prop}

theorem positive_fewer {n : ℕ} (h : PositiveCount P n) (lt : n < G.width) :
    PositiveLetter G P := by
  obtain ⟨K,S,fin,B,q,l,p,ord,le,sub,e⟩ := h
  obtain ⟨f,m⟩ : ∃ f : Color K → Color G, Renames l f := by
    rcases start_parity K l G.lo with v|v
    · exact fit_rename l ord _ v le_rfl (by omega)
    · exact fit_rename l ord _ v (by omega) (by omega)
  exact ⟨_,fin,widen B f,q,fun r _ => p r _,fun t => (rename_index sub m t q).trans (e t)⟩

-- The selected game forces the ordinary minimum independently of
-- the larger prediction game. The latter excludes all shorter
-- positive priority lists, including those of the other parity.
theorem selector_bounds (M : MachineRule Q A) (lt : J.width < G.width)
    (ordinary : Recognizes J P) (high : PositiveLetter G P)
    (yes : Halts M → PositiveLetter J P)
    (no : ¬ Halts M → ¬ PositiveLetter (up G) P) :
    let L := selectRoots P (positiveGame J)
    UpwardBits L ∧ Recognizes J L ∧ Minimum L J.width ∧ PositiveLetter G L ∧
      (PositiveLetter J L ↔ Halts M) ∧ (PositiveMinimum L J.width ↔ Halts M) ∧
      (PositiveMinimum L G.width ↔ ¬ Halts M) := by
  intro L
  have a : Recognizes J L := select_ordinary.mpr
    ⟨ordinary,ordered_forget (letter_order.mpr (game_positive J))⟩
  have b : PositiveLetter G L :=
    select_positive.mpr ⟨high,positive_fewer (positive_count (game_positive J)) lt⟩
  have low : ∀ i < J.width, ¬ AtMost L i := fun _ l h =>
    game_strict J (select_ordinary.mp (fewer (J := up J) h l)).2
  have small : Halts M → PositiveLetter J L :=
    fun h => select_positive.mpr ⟨yes h,game_positive J⟩
  have bound : ∀ i < G.width, PositiveCount L i → Halts M := by
    intro i l h
    by_contra z
    exact no z (select_positive.mp (positive_fewer (G := up G) h l)).1
  refine ⟨positive_increases b,a,⟨count_bound a,low⟩,b,
    ⟨fun h => bound _ lt (positive_count h),small⟩,
    ⟨fun h => bound _ lt h.1,fun h => ⟨positive_count (small h),
      fun i l t => low i l (ordinary_count t)⟩⟩,
    ⟨fun h u => h.2 _ lt (positive_count (small u)),
      fun h => ⟨positive_count b,fun i l t => h (bound i l t)⟩⟩⟩

end Cost
end Index
