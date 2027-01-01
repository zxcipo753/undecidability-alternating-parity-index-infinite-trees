module
public import Index.VisibleDevices
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

theorem shown_bounds (width : 3 ≤ J.width) (z : Instance J) :
    Recognizes J (codedBit (viewLang z)) ∧ PositiveLetter (larger J) (codedBit (viewLang z)) ∧
    (PositiveLetter J (codedBit (viewLang z)) ↔ yes z) := by
  let v := views (boards J) z.v
  let _ := enumerated (evidenceList (boards J) v)
  let C := cert z
  have ok : ∀ i, Recognizes J (C.correct i) := fun i => fixed_language (evidenceTests width v i)
  let u := sized (asPresentation (boards J) z.u) z.band
  have b := fixed_language u
  refine ⟨coded_ordinary (Addressed.exposed_ordinary (location z) width b ok
    (negative_evidence width v) z.dis),
    coded_positive (Addressed.exposed_upper (location z) width b ok z.dis),?_,?_⟩
  · intro p
    have r := substitute_positive (positive_pullback p) (game_test J)
    exact (combined_iff width u v z.sub z.dis).mp (iff_language r (shown_exact z))
  · intro p
    exact coded_positive (Addressed.positive_lift (location z) C
      ((total_iff width b ok z.sub z.dis).mpr p))

theorem bit_minima (width : 3 ≤ J.width) (z : Instance J) :
    let L := hardBit z
    UpwardBits L ∧ Recognizes J L ∧ Minimum L J.width ∧ PositiveLetter (larger J) L ∧
      (PositiveLetter J L ↔ yes z) ∧ (PositiveMinimum L J.width ↔ yes z) ∧
      (PositiveMinimum L (J.width+1) ↔ ¬ yes z) := by
  obtain ⟨a,b,c⟩ := shown_bounds width z
  have ord : Recognizes J (selectRoots (codedBit (viewLang z)) (positiveGame J)) :=
    select_ordinary.mpr ⟨a,ordered_forget (letter_order.mpr (game_positive J))⟩
  have high := select_positive.mpr ⟨b,letter_order.mp
    (ordered_widen (letter_order.mpr (game_positive J)))⟩
  have eq := select_positive.trans ((and_iff_left (game_positive J)).trans c)
  intro L
  have no : ¬ Recognizes (up J) L := fun t => game_strict J (select_ordinary.mp t).2
  have low : ∀ m < J.width, ¬ AtMost L m := fun _ lt t => no (fewer t lt)
  have fit : PositiveCount L J.width ↔ yes z :=
    ⟨fun h => eq.mp (positive_fit h no),fun h => positive_count (eq.mpr h)⟩
  refine ⟨positive_increases high,ord,⟨count_bound ord,low⟩,high,eq,
    ⟨fun m => fit.mp m.1,fun h => ⟨fit.mpr h,fun i lt t => low i lt (ordinary_count t)⟩⟩,
    ⟨fun m h => m.2 _ (Nat.lt_succ_self _) (fit.mpr h),fun n => ⟨positive_count high,?_⟩⟩⟩
  intro i lt p
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact n (fit.mp p)
  · exact low _ l (ordinary_count p)


def IncreasingCode (J : Band) (n : ℕ) :=
  AtBand J n ∧ UpwardBits (meaningOf listBool n)

def PositiveCode (J : Band) (n : ℕ) :=
  IncreasingCode J n ∧ PositiveLetter J (meaningOf listBool n)

theorem positive_codes_re (J : Band) : REPred (PositiveCode J) := by
  have valid : PrimrecPred (AtBand J) :=
    (Primrec.eq.comp (Primrec.and.comp validTable_rec (hasBand_rec listBool J))
      (.const true)).of_eq (at_band J)
  have e : PositiveCode J =
      fun n => AtBand J n ∧ PositiveLetter J (meaningOf listBool n) := by
    funext n
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,positive_increases h.2⟩,h.2⟩⟩
  rw [e]
  exact restrict_search valid (positiveStage_primrec J) (positive_stage J)

theorem positive_hard (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      let L := meaningOf listBool (f n)
      IncreasingCode J (f n) ∧ Minimum L J.width ∧ PositiveLetter (larger J) L ∧
      (p n ↔ PositiveLetter J L) ∧ (p n ↔ PositiveMinimum L J.width) ∧
      (¬ p n ↔ PositiveMinimum L (J.width+1)) := by
  obtain ⟨g,h,e⟩ := cover_hard width p hp
  obtain ⟨k,r,s⟩ := compile (visible_ready width)
  have same (n : ℕ) := (s _ (e n).1).2
  have ok (n : ℕ) : AlternatingIndex J (k (g n)) := by
    obtain ⟨z,b,_⟩ := same n
    rw [AlternatingIndex,b]
    exact (bit_minima width z).2.1
  obtain ⟨f,u,w⟩ := synthesize_band (r.to_comp.comp h) ok
  refine ⟨f,u,fun n => ?_⟩
  obtain ⟨z,b,l⟩ := same n
  obtain ⟨v,eq⟩ := w n
  have d := (e n).2.trans l
  obtain ⟨a,_,m,t,y,o,j⟩ := bit_minima width z
  dsimp only [IncreasingCode]
  rw [← eq,b]
  exact ⟨⟨v,a⟩,m,t,d.trans y.symm,d.trans o.symm,(not_congr d).trans j.symm⟩

theorem positive_complete (width : 3 ≤ J.width) :
    Complete (PositiveCode J) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
      ∀ n, IncreasingCode J n → (D n ↔ PositiveLetter J (meaningOf listBool n)) := by
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ PositiveCode J := by
    intro p hp
    obtain ⟨f,r,h⟩ := positive_hard width p hp
    exact ⟨f,r,fun n => (h n).2.2.2.1.trans (and_iff_right (h n).1).symm⟩
  refine ⟨⟨positive_codes_re J,hard,hard_undecidable hard⟩,?_⟩
  apply no_promised_decider
  intro p hp
  obtain ⟨f,r,h⟩ := positive_hard width p hp
  exact ⟨f,r,fun n => ⟨(h n).1,(h n).2.2.2.1⟩⟩

end Uniform
end Effective
end Index
